import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.Hall.Basic

/-!
# GallaiEdmonds: Tutte–Berge Formula and Factor-Critical Hall Barrier from Mathlib's `SimpleGraph.tutte`

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

Starting solely from Mathlib's `SimpleGraph.tutte` and `Finset.all_card_le_biUnion_card_iff_exists_injective`,
this module establishes the full Tutte–Berge / Gallai–Edmonds barrier structure for every finite graph `H`:
1. `hasPerfectMatching_joinComplete_iff`: `H` has a matching missing `≤ d` vertices iff `H ⊕ K_d`
   has a perfect matching (when `|V| + d` is even).
2. `oddComponents_le_of_matching`: For every vertex cut `A` and matching `M`,
   `odd(H - A) ≤ |A| + unmatched(M)`.
3. `exists_tutte_berge_barrier`: If the minimum unmatched count `d` of `H` satisfies `2 ≤ d`,
   there exists `A : Finset V` with `odd(H - A) = |A| + d`.
4. `factor_critical_of_max_barrier`: Every odd component of a maximum-cardinality Tutte–Berge
   barrier `A₀` is factor-critical (`H[c \ {u}]` has a perfect matching for all `u ∈ c`).
5. `exists_gallai_barrier`: Trimming the maximal tight Hall subset `S ⊆ A₀` yields `(A*, D*)`
   with `|D*| = |A*| + d ≥ 2`, every `c ∈ D*` odd and factor-critical, Hall injection `A* → D*`,
   and for every `c ∈ D*` and `u ∈ c.supp`, an optimal matching `M_u` missing `u` and matching
   `c \ {u}` internally!

All proofs are clean-room Lean v4.31.0 + Mathlib v4.31.0 with zero `sorry` and strictly
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace GallaiEdmonds

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

/-- Graph isomorphism between `((⊤ : G.Subgraph).deleteVerts S).coe` and `G.induce Sᶜ`. -/
def deleteVertsIso (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).deleteVerts S).coe ≃g G.induce Sᶜ where
  toFun x := ⟨x.1, x.2.2⟩
  invFun x := ⟨x.1, ⟨Set.mem_univ x.1, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    constructor
    · intro h; exact ⟨x.2, y.2, h⟩
    · intro h; exact h.2.2

/-- Helper: cardinality of a `Finset` coerced to a `Set` subtype. -/
private lemma card_coe_set' {α : Type*} (S : Finset α) : Fintype.card ↥(S : Set α) = S.card := by
  simp

/-- Graph isomorphisms preserve the number of odd connected components. -/
lemma ncard_oddComponents_eq_of_iso {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (iso : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  let eC : G₁.ConnectedComponent ≃ G₂.ConnectedComponent :=
    ⟨ConnectedComponent.map iso.toHom, ConnectedComponent.map iso.symm.toHom,
     fun c => by
       induction c using ConnectedComponent.ind with
       | h x => simp [ConnectedComponent.map_mk],
     fun c => by
       induction c using ConnectedComponent.ind with
       | h x => simp [ConnectedComponent.map_mk]⟩
  have hsupp_card : ∀ c, (eC c).supp.ncard = c.supp.ncard := by
    intro c
    have hbij : (eC c).supp = iso '' c.supp := by
      ext y
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_image]
      constructor
      · intro hy
        refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
        have : eC (G₁.connectedComponentMk (iso.symm y)) = eC c := by
          simpa [eC, ConnectedComponent.map_mk] using hy
        exact eC.injective this
      · rintro ⟨x, hx, rfl⟩
        rw [← hx]
        simp [eC, ConnectedComponent.map_mk]
    rw [hbij, Set.ncard_image_of_injective _ iso.injective]
  have himg : G₂.oddComponents = eC '' G₁.oddComponents := by
    ext c'
    simp only [Set.mem_image, oddComponents, Set.mem_setOf_eq]
    constructor
    · intro hc'
      refine ⟨eC.symm c', ?_, eC.apply_symm_apply c'⟩
      have := hsupp_card (eC.symm c')
      rw [eC.apply_symm_apply] at this
      rwa [← this]
    · rintro ⟨c, hc, rfl⟩
      rwa [hsupp_card c]
  rw [himg, Set.ncard_image_of_injective _ eC.injective]

lemma oddComponents_deleteVerts_eq [Finite V] (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard = (G.induce Sᶜ).oddComponents.ncard :=
  ncard_oddComponents_eq_of_iso (deleteVertsIso G S)

section MatchingBarrier

variable [Fintype V] [DecidableEq V]

/-- The induced graph obtained by deleting a `Finset` `A` of vertices from `H`. -/
abbrev delGraph (H : SimpleGraph V) (A : Finset V) : SimpleGraph ↥((A : Set V)ᶜ) :=
  H.induce (A : Set V)ᶜ

/-- Number of vertices of `V` missed by a matching `M`. -/
noncomputable def numUnmatched {H : SimpleGraph V} (M : H.Subgraph) : ℕ :=
  (Finset.univ.filter (fun v : V => v ∉ M.verts)).card

/-- `H` admits a matching leaving at most `d` vertices unmatched. -/
def HasMatchingMissingAtMost (H : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ M : H.Subgraph, M.IsMatching ∧ numUnmatched M ≤ d

omit [DecidableEq V] in
lemma exists_matching_missing_all (H : SimpleGraph V) :
    ∃ d : ℕ, HasMatchingMissingAtMost H d := by
  refine ⟨Fintype.card V, ⊥, ?_, ?_⟩
  · intro v hv; exact False.elim hv
  · unfold numUnmatched
    exact (Finset.card_le_univ _).trans (by simp)

/-- Minimum number of unmatched vertices over all matchings of `H`. -/
noncomputable def minUnmatched (H : SimpleGraph V) : ℕ :=
  Nat.find (exists_matching_missing_all H)

omit [DecidableEq V] in
lemma minUnmatched_spec (H : SimpleGraph V) :
    HasMatchingMissingAtMost H (minUnmatched H) :=
  Nat.find_spec (exists_matching_missing_all H)

omit [DecidableEq V] in
lemma minUnmatched_le {H : SimpleGraph V} {M : H.Subgraph} (hM : M.IsMatching) :
    minUnmatched H ≤ numUnmatched M :=
  Nat.find_min' (exists_matching_missing_all H) ⟨M, hM, le_rfl⟩

lemma numUnmatched_parity {H : SimpleGraph V} {M : H.Subgraph} (hM : M.IsMatching) :
    Even (Fintype.card V + numUnmatched M) := by
  have hev : Even M.verts.toFinset.card := hM.even_card
  have hpart : M.verts.toFinset.card + numUnmatched M = Fintype.card V := by
    unfold numUnmatched
    have hdisj : Disjoint M.verts.toFinset (Finset.univ.filter (fun v : V => v ∉ M.verts)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_filter.mp hv2).2 (Set.mem_toFinset.mp hv1)
    have hunion : M.verts.toFinset ∪ Finset.univ.filter (fun v : V => v ∉ M.verts) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em (v ∈ M.verts)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rcases hev with ⟨m, hm⟩
  refine ⟨m + numUnmatched M, ?_⟩
  omega

lemma even_card_add_minUnmatched (H : SimpleGraph V) :
    Even (Fintype.card V + minUnmatched H) := by
  rcases minUnmatched_spec H with ⟨M, hM, hle⟩
  have hge := minUnmatched_le hM
  have heq : numUnmatched M = minUnmatched H := by omega
  rw [← heq]
  exact numUnmatched_parity hM

/-- Join of `H` with a complete graph `K_d` on `V ⊕ Fin d`. -/
def joinComplete (H : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => H.Adj u v
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    intro a b hab
    cases a <;> cases b <;> simp only at hab ⊢
    · exact H.symm.symm _ _ hab
    · exact hab.symm⟩
  loopless := ⟨by
    intro a ha
    cases a <;> simp only at ha
    · exact H.loopless.irrefl _ ha
    · exact ha rfl⟩

/-- **Lemma 1 (Tutte–Berge Reduction):** When `|V| + d` is even, `joinComplete H d` has a
perfect matching iff `H` has a matching leaving at most `d` vertices unmatched. -/
theorem hasPerfectMatching_joinComplete_iff (H : SimpleGraph V) (d : ℕ)
    (heven : Even (Fintype.card V + d)) :
    (∃ M : (joinComplete H d).Subgraph, M.IsPerfectMatching) ↔ HasMatchingMissingAtMost H d := by
  constructor
  · rintro ⟨M, hM_match, hM_span⟩
    let M' : H.Subgraph := {
      verts := {v : V | ∃ w : V, M.Adj (Sum.inl v) (Sum.inl w)}
      Adj := fun u v => M.Adj (Sum.inl u) (Sum.inl v)
      adj_sub := fun {u v} huv => M.adj_sub huv
      edge_vert := fun {u v} huv => ⟨v, huv⟩
      symm := ⟨fun _ _ huv => M.symm.symm _ _ huv⟩
    }
    have hM'_match : M'.IsMatching := by
      intro v ⟨w, hvw⟩
      refine ⟨w, hvw, fun w' hvw' => ?_⟩
      exact Sum.inl.inj (hM_match.eq_of_adj_left hvw' hvw)
    refine ⟨M', hM'_match, ?_⟩
    let U := Finset.univ.filter (fun v : V => v ∉ M'.verts)
    have hpartner : ∀ v ∈ U, ∃ i : Fin d, M.Adj (Sum.inl v) (Sum.inr i) := by
      intro v hv
      have hv_not : v ∉ M'.verts := (Finset.mem_filter.mp hv).2
      rcases hM_match (hM_span (Sum.inl v)) with ⟨y, hvy, _⟩
      cases y with
      | inl w => exact absurd ⟨w, hvy⟩ hv_not
      | inr i => exact ⟨i, hvy⟩
    let f : ↥(U : Set V) → Fin d := fun v => Classical.choose (hpartner v.1 v.2)
    have hf_inj : Function.Injective f := by
      intro v₁ v₂ heq
      have h1 : M.Adj (Sum.inl v₁.1) (Sum.inr (f v₁)) := Classical.choose_spec (hpartner v₁.1 v₁.2)
      have h2 : M.Adj (Sum.inl v₂.1) (Sum.inr (f v₂)) := Classical.choose_spec (hpartner v₂.1 v₂.2)
      rw [heq] at h1
      exact Subtype.ext (Sum.inl.inj (hM_match.eq_of_adj_right h1 h2))
    have hcard_le : Fintype.card ↥(U : Set V) ≤ Fintype.card (Fin d) :=
      Fintype.card_le_of_injective f hf_inj
    have hU_eq : numUnmatched M' = U.card := by unfold numUnmatched; convert rfl
    rw [hU_eq]
    simpa [Fintype.card_coe, Fintype.card_fin] using hcard_le
  · rintro ⟨M, hM, hle⟩
    let U := Finset.univ.filter (fun v : V => v ∉ M.verts)
    set m := U.card
    have hm_eq : m = numUnmatched M := by unfold numUnmatched; convert rfl
    have hm_le : m ≤ d := hm_eq.symm ▸ hle
    have hdm_even : Even (d - m) := by
      have h1 := numUnmatched_parity hM
      rw [← hm_eq] at h1
      rcases heven with ⟨a, ha⟩
      rcases h1 with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    let e : ↥(U : Set V) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
    let adjFull : (V ⊕ Fin d) → (V ⊕ Fin d) → Prop := fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => M.Adj u v
      | Sum.inl u, Sum.inr i => ∃ hu : u ∈ U, (e ⟨u, hu⟩).val = i.val
      | Sum.inr i, Sum.inl u => ∃ hu : u ∈ U, (e ⟨u, hu⟩).val = i.val
      | Sum.inr i, Sum.inr j =>
          m ≤ i.val ∧ m ≤ j.val ∧
          ((Even (i.val - m) ∧ j.val = i.val + 1) ∨ (Even (j.val - m) ∧ i.val = j.val + 1))
    let Mfull : (joinComplete H d).Subgraph := {
      verts := Set.univ
      Adj := adjFull
      adj_sub := by
        intro a b hab
        cases a with
        | inl u =>
          cases b with
          | inl v => exact M.adj_sub hab
          | inr i => trivial
        | inr i =>
          cases b with
          | inl u => trivial
          | inr j =>
            rcases hab with ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> intro heq <;> rw [heq] at h <;> omega
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro a b hab
        cases a <;> cases b
        · exact M.symm.symm _ _ hab
        · exact hab
        · exact hab
        · rcases hab with ⟨h1, h2, h3 | h3⟩
          · exact ⟨h2, h1, Or.inr h3⟩
          · exact ⟨h2, h1, Or.inl h3⟩⟩
    }
    refine ⟨Mfull, ?_, fun _ => Set.mem_univ _⟩
    intro a _
    cases a with
    | inl u =>
      by_cases hu : u ∈ M.verts
      · rcases hM hu with ⟨w, huw, hw_uniq⟩
        refine ⟨Sum.inl w, huw, fun b hb => ?_⟩
        cases b with
        | inl w' => exact congrArg Sum.inl (hw_uniq w' hb)
        | inr i => rcases hb with ⟨huU, _⟩; exact absurd hu (Finset.mem_filter.mp huU).2
      · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        let i₀ : Fin d := ⟨(e ⟨u, huU⟩).val, lt_of_lt_of_le (e ⟨u, huU⟩).isLt hm_le⟩
        refine ⟨Sum.inr i₀, ⟨huU, rfl⟩, fun b hb => ?_⟩
        cases b with
        | inl w => exact absurd (M.edge_vert hb) hu
        | inr j => rcases hb with ⟨_, hj⟩; exact congrArg Sum.inr (Fin.ext hj.symm)
    | inr i =>
      by_cases hilt : i.val < m
      · let u₀ := e.symm ⟨i.val, hilt⟩
        refine ⟨Sum.inl u₀.1, ⟨u₀.2, by simp [u₀]⟩, fun b hb => ?_⟩
        cases b with
        | inl v =>
          rcases hb with ⟨hvU, hve⟩
          have : (⟨v, hvU⟩ : ↥(U : Set V)) = u₀ := by
            apply e.injective; apply Fin.ext; simp [u₀, hve]
          exact congrArg Sum.inl (congrArg Subtype.val this)
        | inr j => rcases hb with ⟨hge, _⟩; omega
      · have hge : m ≤ i.val := by omega
        by_cases hev : Even (i.val - m)
        · have hlt_d : i.val + 1 < d := by
            rcases hdm_even with ⟨k, hk⟩; rcases hev with ⟨r, hr⟩
            have hi_lt := i.isLt; omega
          let j₀ : Fin d := ⟨i.val + 1, hlt_d⟩
          refine ⟨Sum.inr j₀, ⟨hge, by simp [j₀]; omega, Or.inl ⟨hev, rfl⟩⟩, fun b hb => ?_⟩
          cases b with
          | inl v => rcases hb with ⟨hvU, hve⟩; have := (e ⟨v, hvU⟩).isLt; omega
          | inr j =>
            rcases hb with ⟨_, _, ⟨_, hjeq⟩ | ⟨hevj, hieq⟩⟩
            · exact congrArg Sum.inr (Fin.ext hjeq)
            · rcases hev with ⟨r1, hr1⟩; rcases hevj with ⟨r2, hr2⟩; omega
        · have hpos : m < i.val := by
            by_contra hle'
            have h0 : i.val - m = 0 := by omega
            exact hev (h0 ▸ ⟨0, rfl⟩)
          let j₀ : Fin d := ⟨i.val - 1, by omega⟩
          have hevj0 : Even (j₀.val - m) := by
            rcases Nat.not_even_iff_odd.mp hev with ⟨r, hr⟩
            refine ⟨r, ?_⟩; simp only [j₀]; omega
          refine ⟨Sum.inr j₀, ⟨hge, by simp [j₀]; omega, Or.inr ⟨hevj0, by simp [j₀]; omega⟩⟩,
            fun b hb => ?_⟩
          cases b with
          | inl v => rcases hb with ⟨hvU, hve⟩; have := (e ⟨v, hvU⟩).isLt; omega
          | inr j =>
            rcases hb with ⟨_, _, ⟨hev', _⟩ | ⟨_, hieq⟩⟩
            · exact absurd hev' hev
            · exact congrArg Sum.inr (Fin.ext (by simp [j₀]; omega))

/-- Definition of an "exit" of a component `c` of `H - A` under a matching `M`:
either an unmatched vertex inside `c` or a vertex in `A` matched by `M` into `c`. -/
def IsCompExit {H : SimpleGraph V} {A : Finset V} (M : H.Subgraph)
    (c : (delGraph H A).ConnectedComponent) (x : V) : Prop :=
  (x ∉ M.verts ∧ ∃ hx : x ∉ (A : Set V), (⟨x, hx⟩ : ↥((A : Set V)ᶜ)) ∈ c.supp) ∨
  (x ∈ A ∧ ∃ y : ↥((A : Set V)ᶜ), y ∈ c.supp ∧ M.Adj x y.1)

/-- Helper: every odd component of `H - A` must have at least one exit under any matching `M`. -/
lemma exists_compExit_of_odd {H : SimpleGraph V} {A : Finset V} {M : H.Subgraph} (hM : M.IsMatching)
    {c : (delGraph H A).ConnectedComponent} (hc : Odd c.supp.ncard) :
    ∃ x : V, (x ∈ A ∨ x ∉ M.verts) ∧ IsCompExit M c x := by
  by_contra hno
  push Not at hno
  let Mc : (H.induce (Subtype.val '' c.supp)).Subgraph := {
    verts := Set.univ
    Adj := fun x y => M.Adj x.1 y.1
    adj_sub := fun huv => M.adj_sub huv
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ h => M.symm.symm _ _ h⟩
  }
  have hMc_perf : Mc.IsPerfectMatching := by
    refine ⟨?_, fun _ => Set.mem_univ _⟩
    intro ⟨v, hv_img⟩ _
    rcases hv_img with ⟨⟨v', hv'notA⟩, hv'c, hv'eq⟩
    subst hv'eq
    have hv_M : v' ∈ M.verts := by
      by_contra hv_notM
      exact hno v' (Or.inr hv_notM) (Or.inl ⟨hv_notM, hv'notA, hv'c⟩)
    rcases hM hv_M with ⟨w, hvw, hw_uniq⟩
    have hw_notA : w ∉ (A : Set V) := fun hwA =>
      hno w (Or.inl hwA) (Or.inr ⟨hwA, ⟨v', hv'notA⟩, hv'c, M.symm.symm _ _ hvw⟩)
    have hvw_del : (delGraph H A).Adj ⟨v', hv'notA⟩ ⟨w, hw_notA⟩ := M.adj_sub hvw
    have hw_c : (⟨w, hw_notA⟩ : ↥((A : Set V)ᶜ)) ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hv'c ⊢
      exact (ConnectedComponent.eq.mpr hvw_del.reachable).symm.trans hv'c
    exact ⟨⟨w, ⟨⟨w, hw_notA⟩, hw_c, rfl⟩⟩, hvw, fun y hy => Subtype.ext (hw_uniq y.1 hy)⟩
  have hev_img : Even (Nat.card (Subtype.val '' c.supp : Set V)) := by
    simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using hMc_perf.even_card
  have hcard_eq : c.supp.ncard = Nat.card (Subtype.val '' c.supp : Set V) := by
    rw [← Set.ncard_image_of_injective c.supp Subtype.val_injective,
        Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Set.toFinset_card]
  rw [hcard_eq] at hc
  exact (Nat.not_even_iff_odd.mpr hc) hev_img

omit [Fintype V] [DecidableEq V] in
/-- Helper: two distinct components of `H - A` cannot share the same exit `x`. -/
lemma eq_of_compExit {H : SimpleGraph V} {A : Finset V} {M : H.Subgraph} (hM : M.IsMatching)
    {c₁ c₂ : (delGraph H A).ConnectedComponent} {x : V}
    (h1 : IsCompExit M c₁ x) (h2 : IsCompExit M c₂ x) : c₁ = c₂ := by
  rcases h1 with ⟨hxU, hxnotA, hxc1⟩ | ⟨_, y₁, hy1c1, hM1⟩
  · rcases h2 with ⟨_, _, hxc2⟩ | ⟨_, _, _, hM2⟩
    · rw [ConnectedComponent.mem_supp_iff] at hxc1 hxc2
      exact hxc1.symm.trans hxc2
    · exact absurd (M.edge_vert hM2) hxU
  · rcases h2 with ⟨hxU, _, _⟩ | ⟨_, y₂, hy2c2, hM2⟩
    · exact absurd (M.edge_vert hM1) hxU
    · have hy_sub : y₁ = y₂ := Subtype.ext (hM.eq_of_adj_left hM1 hM2)
      rw [hy_sub] at hy1c1
      rw [ConnectedComponent.mem_supp_iff] at hy1c1 hy2c2
      exact hy1c1.symm.trans hy2c2

/-- **Lemma 2 (Tutte–Berge Upper Bound):** For any vertex set `A` and any matching `M` of `H`,
the number of odd components of `H - A` is at most `|A| + numUnmatched M`. -/
theorem oddComponents_le_of_matching {H : SimpleGraph V} (A : Finset V)
    {M : H.Subgraph} (hM : M.IsMatching) :
    (delGraph H A).oddComponents.ncard ≤ A.card + numUnmatched M := by
  let U : Finset V := Finset.univ.filter (fun v : V => v ∉ M.verts)
  let f : (delGraph H A).oddComponents → ↥((A ∪ U : Finset V) : Set V) := fun c =>
    let x := Classical.choose (exists_compExit_of_odd hM c.2)
    have hx := (Classical.choose_spec (exists_compExit_of_odd hM c.2)).1
    ⟨x, by
      rcases hx with hA | hnotM
      · exact Finset.mem_union_left U hA
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotM⟩)⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have hval : (f c₁).1 = (f c₂).1 := congrArg Subtype.val heq
    have h1 : IsCompExit M c₁.1 (f c₁).1 := (Classical.choose_spec (exists_compExit_of_odd hM c₁.2)).2
    have h2 : IsCompExit M c₂.1 (f c₂).1 := (Classical.choose_spec (exists_compExit_of_odd hM c₂.2)).2
    exact Subtype.ext (eq_of_compExit hM h1 (hval ▸ h2))
  have hle := Fintype.card_le_of_injective f hf_inj
  have hncard : (delGraph H A).oddComponents.ncard = Fintype.card (delGraph H A).oddComponents := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hAU : Fintype.card ↥((A ∪ U : Finset V) : Set V) ≤ A.card + numUnmatched M := by
    rw [card_coe_set']
    have hU_eq : U.card = numUnmatched M := by unfold numUnmatched; convert rfl
    rw [← hU_eq]
    exact Finset.card_union_le A U
  omega

/-- Parity of `oddComponents` of `H - A` equals parity of `|V| - |A|`. -/
lemma odd_oddComponents_delGraph_iff (H : SimpleGraph V) (A : Finset V) :
    Odd (delGraph H A).oddComponents.ncard ↔ Odd (Fintype.card V - A.card) := by
  rw [SimpleGraph.odd_ncard_oddComponents]
  have hcard : Nat.card ↥((A : Set V)ᶜ) = Fintype.card V - A.card := by
    rw [Nat.card_eq_fintype_card]
    have hbij : Fintype.card ↥((A : Set V)ᶜ) = (Finset.univ \ A).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun v => ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.1, v.2⟩⟩,
         fun v => ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  rw [hcard]

/-- **Lemma 3 (Tutte–Berge Barrier Existence):** If `2 ≤ minUnmatched H`, there exists
`A : Finset V` with `odd(H - A) = |A| + minUnmatched H`. -/
theorem exists_tutte_berge_barrier (H : SimpleGraph V) (hd2 : 2 ≤ minUnmatched H) :
    ∃ A : Finset V, (delGraph H A).oddComponents.ncard = A.card + minUnmatched H := by
  set d := minUnmatched H
  have hev_d : Even (Fintype.card V + d) := even_card_add_minUnmatched H
  have hev_d2 : Even (Fintype.card V + (d - 2)) := by
    rcases hev_d with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hno_match : ¬ HasMatchingMissingAtMost H (d - 2) :=
    Nat.find_min (exists_matching_missing_all H) (show d - 2 < minUnmatched H by omega)
  have hno_perf : ¬ ∃ M : (joinComplete H (d - 2)).Subgraph, M.IsPerfectMatching := by
    rw [hasPerfectMatching_joinComplete_iff H (d - 2) hev_d2]; exact hno_match
  have hviol : ∃ S : Set (V ⊕ Fin (d - 2)), (joinComplete H (d - 2)).IsTutteViolator S := by
    by_contra hno; push Not at hno; exact hno_perf (SimpleGraph.tutte.mpr hno)
  rcases hviol with ⟨S, hS⟩
  unfold IsTutteViolator at hS
  rw [oddComponents_deleteVerts_eq] at hS
  -- Every dummy vertex Sum.inr i MUST belong to S!
  have hinr_in_S : ∀ i : Fin (d - 2), Sum.inr i ∈ S := by
    intro i
    by_contra hi_notS
    set G' := (joinComplete H (d - 2)).induce Sᶜ
    have hconn : ∀ x y : ↥Sᶜ, G'.Reachable x y := by
      intro x y
      let r : ↥Sᶜ := ⟨Sum.inr i, hi_notS⟩
      have hxr : G'.Reachable x r := by
        by_cases h : x = r
        · rw [h]
        · have hadj : G'.Adj x r := by
            cases hx : x.1 with
            | inl u => simp only [G', SimpleGraph.induce_adj, joinComplete, hx, r]
            | inr j =>
              simp only [G', SimpleGraph.induce_adj, joinComplete, hx, r]
              intro heq; apply h; apply Subtype.ext; rw [hx, heq]
          exact hadj.reachable
      have hry : G'.Reachable r y := by
        by_cases h : y = r
        · rw [h]
        · have hadj : G'.Adj r y := by
            cases hy : y.1 with
            | inl u => simp only [G', SimpleGraph.induce_adj, joinComplete, hy, r]
            | inr j =>
              simp only [G', SimpleGraph.induce_adj, joinComplete, hy, r]
              intro heq; apply h; apply Subtype.ext; rw [hy, ← heq]
          exact hadj.reachable
      exact hxr.trans hry
    have hle1 : G'.oddComponents.ncard ≤ 1 := by
      have hsub : Subsingleton G'.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using ConnectedComponent.ind with
        | h x =>
          induction c₂ using ConnectedComponent.ind with
          | h y => exact ConnectedComponent.eq.mpr (hconn x y)
      calc G'.oddComponents.ncard ≤ (Set.univ : Set G'.ConnectedComponent).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ ≤ 1 := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card]
            exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    by_cases hSemp : S = ∅
    · subst hSemp
      have hS0 : (∅ : Set (V ⊕ Fin (d - 2))).ncard = 0 := Set.ncard_empty _
      have hodd1 : Odd G'.oddComponents.ncard := by
        have hpos : G'.oddComponents.ncard = 1 := by omega
        rw [hpos]; exact odd_one
      rw [SimpleGraph.odd_ncard_oddComponents] at hodd1
      have hcard_eq : Nat.card ↥(∅ : Set (V ⊕ Fin (d - 2)))ᶜ = Fintype.card V + (d - 2) := by
        rw [Nat.card_eq_fintype_card]
        have : Fintype.card ↥(∅ : Set (V ⊕ Fin (d - 2)))ᶜ = Fintype.card (V ⊕ Fin (d - 2)) :=
          Fintype.card_congr ⟨fun x => x.1, fun x => ⟨x, Set.notMem_empty x⟩, fun _ => rfl, fun _ => rfl⟩
        rw [this, Fintype.card_sum, Fintype.card_fin]
      rw [hcard_eq] at hodd1
      exact (Nat.not_even_iff_odd.mpr hodd1) hev_d2
    · have hSpos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr (Set.nonempty_iff_ne_empty.mpr hSemp)
      omega
  let A : Finset V := Finset.univ.filter (fun v : V => Sum.inl v ∈ S)
  have hS_card : S.ncard = A.card + (d - 2) := by
    rw [Set.ncard_eq_toFinset_card']
    have heq : S.toFinset = A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (d - 2))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z
      cases z with
      | inl v => simp [A]
      | inr i => simp [hinr_in_S i]
    rw [heq, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_map.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨i, _, hi⟩
    dsimp at hi
    cases hi
  let iso : (joinComplete H (d - 2)).induce Sᶜ ≃g delGraph H A := {
    toFun := fun x =>
      match hx : x.1 with
      | Sum.inl v => ⟨v, fun hvA => x.2 (hx ▸ (Finset.mem_filter.mp hvA).2)⟩
      | Sum.inr i => False.elim (x.2 (hx ▸ hinr_in_S i))
    invFun := fun v => ⟨Sum.inl v.1, fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, h⟩)⟩
    left_inv := by
      intro ⟨z, hz⟩
      cases z with
      | inl v => rfl
      | inr i => exact False.elim (hz (hinr_in_S i))
    right_inv := fun _ => rfl
    map_rel_iff' := by
      intro ⟨zx, hzx⟩ ⟨zy, hzy⟩
      cases zx with
      | inr i => exact False.elim (hzx (hinr_in_S i))
      | inl u =>
        cases zy with
        | inr j => exact False.elim (hzy (hinr_in_S j))
        | inl v => rfl
  }
  have hodd_eq := ncard_oddComponents_eq_of_iso iso
  rw [hS_card, hodd_eq] at hS
  have hpar : Odd (delGraph H A).oddComponents.ncard ↔ Odd (A.card + d) := by
    rw [odd_oddComponents_delGraph_iff]
    have hAle : A.card ≤ Fintype.card V := Finset.card_le_univ A
    rcases hev_d with ⟨k, hk⟩
    constructor <;> rintro ⟨m, hm⟩
    · refine ⟨k - m - 1, ?_⟩; omega
    · refine ⟨k - m - 1, ?_⟩; omega
  have hge : A.card + d ≤ (delGraph H A).oddComponents.ncard := by
    by_contra hlt
    have heq1 : (delGraph H A).oddComponents.ncard = A.card + d - 1 := by omega
    by_cases ho : Odd (A.card + d)
    · have ho' := hpar.mpr ho; rw [heq1] at ho'
      rcases ho with ⟨m1, hm1⟩; rcases ho' with ⟨m2, hm2⟩; omega
    · have hev1 := Nat.not_odd_iff_even.mp ho
      have ho' : Odd (delGraph H A).oddComponents.ncard := by
        rw [heq1]; rcases hev1 with ⟨m1, hm1⟩; exact ⟨m1 - 1, by omega⟩
      exact ho (hpar.mp ho')
  rcases minUnmatched_spec H with ⟨M, hM, hMle⟩
  have hle : (delGraph H A).oddComponents.ncard ≤ A.card + d :=
    (oddComponents_le_of_matching A hM).trans (by omega)
  exact ⟨A, by omega⟩

/-- Helper: membership in the image of `T.toFinset` under `Subtype.val`, without unfolding `S` or `T`. -/
private lemma mem_image_val_toFinset {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set α} {T : Set ↥S} {v : α} :
    v ∈ (T.toFinset.image (fun x : ↥S => x.1)) ↔ ∃ (hS : v ∈ S), (⟨v, hS⟩ : ↥S) ∈ T := by
  simp only [Finset.mem_image, Set.mem_toFinset]
  constructor
  · rintro ⟨⟨x, hxS⟩, hxT, rfl⟩; exact ⟨hxS, hxT⟩
  · rintro ⟨hvS, hvT⟩; exact ⟨⟨v, hvS⟩, hvT, rfl⟩

/-- Helper: splitting an odd component `c` of `H - A₀` at `{u} ∪ T` produces at least
`(|oddComponents(H - A₀)| - 1) + |oddComponents(H[c \ {u}] - T)|` odd components in `H - A'`.
Keeping `A'` opaque avoids `whnf` unfolding in the Lean kernel. -/
private lemma oddComponents_add_of_factor_cut {H : SimpleGraph V} {A₀ A' : Finset V}
    {c : (delGraph H A₀).ConnectedComponent} (hc : c ∈ (delGraph H A₀).oddComponents)
    {u : ↥((A₀ : Set V)ᶜ)} (hu : u ∈ c.supp)
    {S_cu : Set V} (hScu : S_cu = (Subtype.val '' c.supp) \ {u.1})
    {T : Set ↥S_cu}
    (hA'_mem : ∀ v : V, v ∈ A' ↔ v = u.1 ∨ v ∈ A₀ ∨
      ∃ hS : v ∈ S_cu, (⟨v, hS⟩ : ↥S_cu) ∈ T) :
    ((delGraph H A₀).oddComponents.ncard - 1) +
      ((H.induce S_cu).induce Tᶜ).oddComponents.ncard ≤
      (delGraph H A').oddComponents.ncard := by
  let G_T := (H.induce S_cu).induce Tᶜ
  have hA0_sub_A' : ∀ v : V, v ∈ A₀ → v ∈ A' := fun v hv => (hA'_mem v).mpr (Or.inr (Or.inl hv))
  have hmap_other : ∀ c' ∈ (delGraph H A₀).oddComponents \ {c},
      ∃ c'' ∈ (delGraph H A').oddComponents, Subtype.val '' c''.supp = Subtype.val '' c'.supp := by
    intro c' hc'
    have hc'_odd : Odd c'.supp.ncard := hc'.1
    have hc'_ne : c' ≠ c := hc'.2
    rcases c'.nonempty_supp with ⟨w₀, hw₀⟩
    have hdisj_c' : ∀ w ∈ c'.supp, w.1 ∉ (A' : Set V) := by
      intro w hw hwA'
      rcases (hA'_mem w.1).mp hwA' with h1 | h2 | ⟨hS, _⟩
      · have : w = u := Subtype.ext h1
        rw [this] at hw; rw [ConnectedComponent.mem_supp_iff] at hw hu
        exact hc'_ne (hw.symm.trans hu)
      · exact w.2 h2
      · rcases (hScu ▸ hS : w.1 ∈ (Subtype.val '' c.supp) \ {u.1}).1 with ⟨z, hzc, hzx⟩
        have : w = z := Subtype.ext hzx.symm
        rw [this] at hw; rw [ConnectedComponent.mem_supp_iff] at hw hzc
        exact hc'_ne (hw.symm.trans hzc)
    let c'' : (delGraph H A').ConnectedComponent :=
      (delGraph H A').connectedComponentMk ⟨w₀.1, hdisj_c' w₀ hw₀⟩
    have hsupp_eq : Subtype.val '' c''.supp = Subtype.val '' c'.supp := by
      ext v
      simp only [Set.mem_image, ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨⟨v', hvA'⟩, hvc'', rfl⟩
        have hvA0 : v' ∉ (A₀ : Set V) := fun h => hvA' (hA0_sub_A' v' h)
        refine ⟨⟨v', hvA0⟩, ?_, rfl⟩
        rcases ConnectedComponent.eq.mp hvc'' with ⟨p⟩
        have hlift : ∀ {a b : ↥((A' : Set V)ᶜ)} (q : (delGraph H A').Walk a b),
            (delGraph H A₀).Reachable
              ⟨a.1, fun h => a.2 (hA0_sub_A' a.1 h)⟩
              ⟨b.1, fun h => b.2 (hA0_sub_A' b.1 h)⟩ := by
          intro a b q; induction q with
          | nil => exact Reachable.refl _
          | @cons a b e hab _ ih =>
            exact ((show (delGraph H A₀).Adj
              ⟨a.1, fun h => a.2 (hA0_sub_A' a.1 h)⟩
              ⟨b.1, fun h => b.2 (hA0_sub_A' b.1 h)⟩ from hab).reachable).trans ih
        rw [ConnectedComponent.mem_supp_iff] at hw₀
        exact (ConnectedComponent.eq.mpr (hlift p)).trans hw₀
      · rintro ⟨w, hwc', rfl⟩
        refine ⟨⟨w.1, hdisj_c' w hwc'⟩, ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff] at hw₀
        rcases ConnectedComponent.eq.mp (hwc'.trans hw₀.symm) with ⟨p⟩
        have hlift : ∀ {a b : ↥((A₀ : Set V)ᶜ)} (q : (delGraph H A₀).Walk a b), a ∈ c'.supp →
            ∃ (ha : a.1 ∉ (A' : Set V)) (hb : b.1 ∉ (A' : Set V)),
              (delGraph H A').Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q; induction q with
          | @nil a => intro ha; exact ⟨hdisj_c' a ha, hdisj_c' a ha, Reachable.refl _⟩
          | @cons a b e hab _ ih =>
            intro ha
            have hb : b ∈ c'.supp := by
              rw [ConnectedComponent.mem_supp_iff] at ha ⊢
              exact (ConnectedComponent.eq.mpr (Adj.reachable hab)).symm.trans ha
            rcases ih hb with ⟨hbA', heA', hreach'⟩
            exact ⟨hdisj_c' a ha, heA', ((show (delGraph H A').Adj ⟨a.1, hdisj_c' a ha⟩ ⟨b.1, hbA'⟩ from hab).reachable).trans hreach'⟩
        rcases hlift p hwc' with ⟨_, _, hreach'⟩
        exact ConnectedComponent.eq.mpr hreach'
    refine ⟨c'', ?_, hsupp_eq⟩
    show Odd c''.supp.ncard
    have h1 : c''.supp.ncard = (Subtype.val '' c''.supp).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    have h2 : c'.supp.ncard = (Subtype.val '' c'.supp).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    rw [h1, hsupp_eq, ← h2]; exact hc'_odd
  have hmap_GT : ∀ d' ∈ G_T.oddComponents,
      ∃ c'' ∈ (delGraph H A').oddComponents,
        Subtype.val '' c''.supp = (fun x : ↥Tᶜ => x.1.1) '' d'.supp := by
    intro d' hd'
    rcases d'.nonempty_supp with ⟨x₀, hx₀⟩
    have hnotA' : ∀ x : ↥Tᶜ, x.1.1 ∉ (A' : Set V) := by
      intro x hxA'
      have hx_mem : x.1.1 ∈ (Subtype.val '' c.supp) \ {u.1} := hScu ▸ x.1.2
      rcases (hA'_mem x.1.1).mp hxA' with h1 | h2 | ⟨_, hxT⟩
      · exact hx_mem.2 (h1 ▸ Set.mem_singleton u.1)
      · rcases hx_mem.1 with ⟨w, _, hwx⟩; exact w.2 (hwx.symm ▸ h2)
      · exact x.2 hxT
    let c'' : (delGraph H A').ConnectedComponent :=
      (delGraph H A').connectedComponentMk ⟨x₀.1.1, hnotA' x₀⟩
    have hsupp_eq : Subtype.val '' c''.supp = (fun x : ↥Tᶜ => x.1.1) '' d'.supp := by
      ext v
      constructor
      · rintro ⟨⟨v', hvA'⟩, hvc'', rfl⟩
        rw [ConnectedComponent.mem_supp_iff] at hvc''
        rcases ConnectedComponent.eq.mp hvc'' with ⟨p⟩
        have hlift : ∀ {a b : ↥((A' : Set V)ᶜ)} (q : (delGraph H A').Walk a b),
            (∃ hb : b.1 ∈ S_cu, ∃ hbT : (⟨b.1, hb⟩ : ↥S_cu) ∉ T,
              G_T.connectedComponentMk ⟨⟨b.1, hb⟩, hbT⟩ = d') →
            ∃ ha : a.1 ∈ S_cu, ∃ haT : (⟨a.1, ha⟩ : ↥S_cu) ∉ T,
              G_T.connectedComponentMk ⟨⟨a.1, ha⟩, haT⟩ = d' := by
          intro a b q; induction q with
          | nil => exact id
          | @cons a b e hab _ ih =>
            intro he
            rcases ih he with ⟨hbS, hbT, hbd'⟩
            have haA0 : a.1 ∉ (A₀ : Set V) := fun h => a.2 (hA0_sub_A' a.1 h)
            have hbA0 : b.1 ∉ (A₀ : Set V) := fun h => b.2 (hA0_sub_A' b.1 h)
            have hbc : (⟨b.1, hbA0⟩ : ↥((A₀ : Set V)ᶜ)) ∈ c.supp := by
              rcases (hScu ▸ hbS : b.1 ∈ (Subtype.val '' c.supp) \ {u.1}).1 with ⟨w, hwc, hwb⟩
              exact (Subtype.ext hwb.symm : (⟨b.1, hbA0⟩ : ↥((A₀ : Set V)ᶜ)) = w) ▸ hwc
            have hac : (⟨a.1, haA0⟩ : ↥((A₀ : Set V)ᶜ)) ∈ c.supp := by
              rw [ConnectedComponent.mem_supp_iff] at hbc ⊢
              exact (ConnectedComponent.eq.mpr (show (delGraph H A₀).Adj ⟨a.1, haA0⟩ ⟨b.1, hbA0⟩ from hab).reachable).trans hbc
            have ha_neu : a.1 ≠ u.1 := fun h => a.2 ((hA'_mem a.1).mpr (Or.inl h))
            have haS : a.1 ∈ S_cu := hScu.symm ▸ ⟨⟨⟨a.1, haA0⟩, hac, rfl⟩, ha_neu⟩
            have haT : (⟨a.1, haS⟩ : ↥S_cu) ∉ T := fun hT' =>
              a.2 ((hA'_mem a.1).mpr (Or.inr (Or.inr ⟨haS, hT'⟩)))
            exact ⟨haS, haT, (ConnectedComponent.eq.mpr
              (show G_T.Adj ⟨⟨a.1, haS⟩, haT⟩ ⟨⟨b.1, hbS⟩, hbT⟩ from hab).reachable).trans hbd'⟩
        have hx0' : G_T.connectedComponentMk x₀ = d' := by
          rw [ConnectedComponent.mem_supp_iff] at hx₀; exact hx₀
        rcases hlift p ⟨x₀.1.2, x₀.2, hx0'⟩ with ⟨hvS, hvT, hvd'⟩
        exact ⟨⟨⟨v', hvS⟩, hvT⟩, by rw [ConnectedComponent.mem_supp_iff]; exact hvd', rfl⟩
      · rintro ⟨x, hxd', rfl⟩
        refine ⟨⟨x.1.1, hnotA' x⟩, ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff] at hx₀ hxd' ⊢
        rcases ConnectedComponent.eq.mp (hxd'.trans hx₀.symm) with ⟨p⟩
        have hlift : ∀ {a b : ↥Tᶜ} (q : G_T.Walk a b),
            (delGraph H A').Reachable ⟨a.1.1, hnotA' a⟩ ⟨b.1.1, hnotA' b⟩ := by
          intro a b q; induction q with
          | nil => exact Reachable.refl _
          | @cons a b e hab _ ih =>
            exact ((show (delGraph H A').Adj ⟨a.1.1, hnotA' a⟩ ⟨b.1.1, hnotA' b⟩ from hab).reachable).trans ih
        exact ConnectedComponent.eq.mpr (hlift p)
    refine ⟨c'', ?_, hsupp_eq⟩
    show Odd c''.supp.ncard
    have hinj_GT : Function.Injective (fun x : ↥Tᶜ => x.1.1) := fun a b hab => Subtype.ext (Subtype.ext hab)
    have h1 : c''.supp.ncard = (Subtype.val '' c''.supp).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    have h2 : d'.supp.ncard = ((fun x : ↥Tᶜ => x.1.1) '' d'.supp).ncard :=
      (Set.ncard_image_of_injective _ hinj_GT).symm
    rw [h1, hsupp_eq, ← h2]; exact hd'
  let f1 : ↥((delGraph H A₀).oddComponents \ {c}) → ↥(delGraph H A').oddComponents :=
    fun c' => ⟨Classical.choose (hmap_other c'.1 c'.2), (Classical.choose_spec (hmap_other c'.1 c'.2)).1⟩
  let f2 : ↥G_T.oddComponents → ↥(delGraph H A').oddComponents :=
    fun d' => ⟨Classical.choose (hmap_GT d'.1 d'.2), (Classical.choose_spec (hmap_GT d'.1 d'.2)).1⟩
  have hfSum_inj : Function.Injective (Sum.elim f1 f2) := by
    intro a b hab
    cases a with
    | inl c₁ =>
      cases b with
      | inl c₂ =>
        have h1 := (Classical.choose_spec (hmap_other c₁.1 c₁.2)).2
        have h2 := (Classical.choose_spec (hmap_other c₂.1 c₂.2)).2
        have hval : (f1 c₁).1 = (f1 c₂).1 := congrArg Subtype.val hab
        have heq_img := h1.symm.trans ((congrArg (fun x : (delGraph H A').ConnectedComponent => Subtype.val '' x.supp) hval).trans h2)
        rcases c₁.1.nonempty_supp with ⟨w, hw1⟩
        rcases (heq_img ▸ ⟨w, hw1, rfl⟩ : w.1 ∈ Subtype.val '' c₂.1.supp) with ⟨w', hw2, hww'⟩
        have : w = w' := Subtype.ext hww'.symm
        rw [← this] at hw2; rw [ConnectedComponent.mem_supp_iff] at hw1 hw2
        exact congrArg Sum.inl (Subtype.ext (hw1.symm.trans hw2))
      | inr d₂ =>
        have h1 := (Classical.choose_spec (hmap_other c₁.1 c₁.2)).2
        have h2 := (Classical.choose_spec (hmap_GT d₂.1 d₂.2)).2
        have hval : (f1 c₁).1 = (f2 d₂).1 := congrArg Subtype.val hab
        have heq_img := h1.symm.trans ((congrArg (fun x : (delGraph H A').ConnectedComponent => Subtype.val '' x.supp) hval).trans h2)
        rcases d₂.1.nonempty_supp with ⟨x, hxd2⟩
        rcases (heq_img.symm ▸ ⟨x, hxd2, rfl⟩ : x.1.1 ∈ Subtype.val '' c₁.1.supp) with ⟨w, hwc1, hwx⟩
        rcases (hScu ▸ x.1.2 : x.1.1 ∈ (Subtype.val '' c.supp) \ {u.1}).1 with ⟨z, hzc, hzx⟩
        have : w = z := Subtype.ext (hwx.trans hzx.symm)
        rw [this] at hwc1; rw [ConnectedComponent.mem_supp_iff] at hwc1 hzc
        exact absurd (hwc1.symm.trans hzc) c₁.2.2
    | inr d₁ =>
      cases b with
      | inl c₂ =>
        have h1 := (Classical.choose_spec (hmap_GT d₁.1 d₁.2)).2
        have h2 := (Classical.choose_spec (hmap_other c₂.1 c₂.2)).2
        have hval : (f2 d₁).1 = (f1 c₂).1 := congrArg Subtype.val hab
        have heq_img := h1.symm.trans ((congrArg (fun x : (delGraph H A').ConnectedComponent => Subtype.val '' x.supp) hval).trans h2)
        rcases d₁.1.nonempty_supp with ⟨x, hxd1⟩
        rcases (heq_img ▸ ⟨x, hxd1, rfl⟩ : x.1.1 ∈ Subtype.val '' c₂.1.supp) with ⟨w, hwc2, hwx⟩
        rcases (hScu ▸ x.1.2 : x.1.1 ∈ (Subtype.val '' c.supp) \ {u.1}).1 with ⟨z, hzc, hzx⟩
        have : w = z := Subtype.ext (hwx.trans hzx.symm)
        rw [this] at hwc2; rw [ConnectedComponent.mem_supp_iff] at hwc2 hzc
        exact absurd (hwc2.symm.trans hzc) c₂.2.2
      | inr d₂ =>
        have h1 := (Classical.choose_spec (hmap_GT d₁.1 d₁.2)).2
        have h2 := (Classical.choose_spec (hmap_GT d₂.1 d₂.2)).2
        have hval : (f2 d₁).1 = (f2 d₂).1 := congrArg Subtype.val hab
        have heq_img := h1.symm.trans ((congrArg (fun x : (delGraph H A').ConnectedComponent => Subtype.val '' x.supp) hval).trans h2)
        rcases d₁.1.nonempty_supp with ⟨x, hxd1⟩
        rcases (heq_img ▸ ⟨x, hxd1, rfl⟩ : x.1.1 ∈ (fun y : ↥Tᶜ => y.1.1) '' d₂.1.supp) with ⟨y, hyd2, hyx⟩
        have : x = y := Subtype.ext (Subtype.ext hyx.symm)
        rw [← this] at hyd2; rw [ConnectedComponent.mem_supp_iff] at hxd1 hyd2
        exact congrArg Sum.inr (Subtype.ext (hxd1.symm.trans hyd2))
  have hle := Fintype.card_le_of_injective (Sum.elim f1 f2) hfSum_inj
  rw [Fintype.card_sum] at hle
  have h1 : Fintype.card ↥((delGraph H A₀).oddComponents \ {c}) = (delGraph H A₀).oddComponents.ncard - 1 := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    have hadd := Set.ncard_sdiff_singleton_add_one hc (Set.toFinite _)
    omega
  have h2 : Fintype.card ↥G_T.oddComponents = G_T.oddComponents.ncard := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  have h3 : Fintype.card ↥(delGraph H A').oddComponents = (delGraph H A').oddComponents.ncard := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  change ((delGraph H A₀).oddComponents.ncard - 1) + G_T.oddComponents.ncard ≤
    (delGraph H A').oddComponents.ncard
  omega

/-- **Lemma 4 (Factor-Criticality of Maximum Tutte–Berge Barriers):**
If `A₀` has maximum cardinality among all Tutte–Berge barriers (`odd(H - A₀) = |A₀| + d`),
then every odd component `c` of `H - A₀` is factor-critical (`H[c \ {u}]` has a perfect matching). -/
lemma factor_critical_of_max_barrier {H : SimpleGraph V} {A₀ : Finset V}
    (hA₀_bar : (delGraph H A₀).oddComponents.ncard = A₀.card + minUnmatched H)
    (hA₀_max : ∀ A' : Finset V, (delGraph H A').oddComponents.ncard = A'.card + minUnmatched H →
      A'.card ≤ A₀.card)
    {c : (delGraph H A₀).ConnectedComponent} (hc : c ∈ (delGraph H A₀).oddComponents)
    {u : ↥((A₀ : Set V)ᶜ)} (hu : u ∈ c.supp) :
    ∃ Mc : (H.induce ((Subtype.val '' c.supp) \ {u.1})).Subgraph, Mc.IsPerfectMatching := by
  by_contra hno_pm
  obtain ⟨S_cu, hScu⟩ : ∃ S_cu : Set V, S_cu = (Subtype.val '' c.supp) \ {u.1} := ⟨_, rfl⟩
  have hno_pm' : ¬ ∃ Mc : (H.induce S_cu).Subgraph, Mc.IsPerfectMatching := hScu ▸ hno_pm
  have hviol : ∃ T : Set ↥S_cu, (H.induce S_cu).IsTutteViolator T := by
    by_contra hno; push Not at hno; exact hno_pm' (SimpleGraph.tutte.mpr hno)
  rcases hviol with ⟨T, hT⟩
  unfold IsTutteViolator at hT
  rw [oddComponents_deleteVerts_eq] at hT
  have hScu_even : Even (Nat.card ↥S_cu) := by
    have hc_odd : Odd c.supp.ncard := hc
    have hu_in : u.1 ∈ Subtype.val '' c.supp := ⟨u, hu, rfl⟩
    have h1 : S_cu.ncard + 1 = (Subtype.val '' c.supp).ncard := by
      rw [hScu]; exact Set.ncard_sdiff_singleton_add_one hu_in (Set.toFinite _)
    have h2 : (Subtype.val '' c.supp).ncard = c.supp.ncard :=
      Set.ncard_image_of_injective c.supp Subtype.val_injective
    have h3 : Nat.card ↥S_cu = S_cu.ncard := by
      rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Set.toFinset_card]
    rcases hc_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hGT_ge2 : T.ncard + 2 ≤ ((H.induce S_cu).induce Tᶜ).oddComponents.ncard := by
    have hpar_T : Odd ((H.induce S_cu).induce Tᶜ).oddComponents.ncard ↔ Odd T.ncard := by
      rw [SimpleGraph.odd_ncard_oddComponents]
      have hcard_GT : Nat.card ↥Tᶜ + T.ncard = Nat.card ↥S_cu := by
        have h1 : Nat.card ↥Tᶜ = (Tᶜ : Set ↥S_cu).ncard := by
          rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Set.toFinset_card]
        have h2 : Nat.card ↥S_cu = (Set.univ : Set ↥S_cu).ncard := by
          rw [Set.ncard_univ]
        rw [h1, h2, ← Set.ncard_union_eq disjoint_compl_left (Set.toFinite _) (Set.toFinite _),
            Set.compl_union_self]
      rcases hScu_even with ⟨m, hm⟩
      constructor <;> rintro ⟨r, hr⟩
      · exact ⟨m - r - 1, by omega⟩
      · exact ⟨m - r - 1, by omega⟩
    by_contra hlt
    have heq1 : ((H.induce S_cu).induce Tᶜ).oddComponents.ncard = T.ncard + 1 := by omega
    by_cases ho : Odd T.ncard
    · have ho' := hpar_T.mpr ho; rw [heq1] at ho'
      rcases ho with ⟨r1, hr1⟩; rcases ho' with ⟨r2, hr2⟩; omega
    · have hev := Nat.not_odd_iff_even.mp ho
      have ho' : Odd ((H.induce S_cu).induce Tᶜ).oddComponents.ncard := by
        rw [heq1]; rcases hev with ⟨r, hr⟩; exact ⟨r, by omega⟩
      exact ho (hpar_T.mp ho')
  obtain ⟨A', hA'_card, hA'_mem⟩ :
      ∃ A' : Finset V, A'.card = A₀.card + T.ncard + 1 ∧
        ∀ v : V, v ∈ A' ↔ v = u.1 ∨ v ∈ A₀ ∨ ∃ hS : v ∈ S_cu, (⟨v, hS⟩ : ↥S_cu) ∈ T := by
    let T_V : Finset V := T.toFinset.image (fun x => x.1)
    have hu_notA0 : u.1 ∉ A₀ := u.2
    have hu_notTV : u.1 ∉ T_V := fun h =>
      (hScu ▸ (mem_image_val_toFinset.mp h).1 : u.1 ∈ (Subtype.val '' c.supp) \ {u.1}).2 (Set.mem_singleton u.1)
    have hA0_TV_disj : Disjoint A₀ T_V := by
      rw [Finset.disjoint_left]
      intro v hvA hvT
      rcases (hScu ▸ (mem_image_val_toFinset.mp hvT).1 : v ∈ (Subtype.val '' c.supp) \ {u.1}).1 with ⟨w, _, hwx⟩
      exact w.2 (hwx.symm ▸ hvA)
    have hTV_card : T_V.card = T.ncard := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
    refine ⟨insert u.1 (A₀ ∪ T_V), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hu_notA0, hu_notTV]),
          Finset.card_union_of_disjoint hA0_TV_disj, hTV_card]
    · intro v
      simp only [Finset.mem_insert, Finset.mem_union, T_V, mem_image_val_toFinset]
  have hlower := oddComponents_add_of_factor_cut hc hu hScu hA'_mem
  rcases minUnmatched_spec H with ⟨M₀, hM₀, hM₀_le⟩
  have hupper : (delGraph H A').oddComponents.ncard ≤ A'.card + minUnmatched H :=
    (oddComponents_le_of_matching A' hM₀).trans (by omega)
  have hA'_eq : (delGraph H A').oddComponents.ncard = A'.card + minUnmatched H := by omega
  have := hA₀_max A' hA'_eq
  omega

/-- **Lemma 5 (Unique Exit and Tightness of Optimal Matchings on a Tutte–Berge Barrier):**
If `odd(H - A₀) = |A₀| + numUnmatched M₀`, then:
1. Every `a ∈ A₀` is matched by `M₀` into an odd component of `H - A₀`.
2. Every vertex in an even component of `H - A₀` is matched internally within that component.
3. Every odd component of `H - A₀` has a UNIQUE exit in `M₀`. -/
lemma tight_matching_properties {H : SimpleGraph V} {A₀ : Finset V} {M₀ : H.Subgraph}
    (hM₀ : M₀.IsMatching)
    (hA₀_bar : (delGraph H A₀).oddComponents.ncard = A₀.card + numUnmatched M₀) :
    (∀ a ∈ A₀, ∃ w : ↥((A₀ : Set V)ᶜ), M₀.Adj a w.1 ∧
      (delGraph H A₀).connectedComponentMk w ∈ (delGraph H A₀).oddComponents) ∧
    (∀ c : (delGraph H A₀).ConnectedComponent, c ∉ (delGraph H A₀).oddComponents →
      ∀ w : ↥((A₀ : Set V)ᶜ), w ∈ c.supp →
        ∃ w' : ↥((A₀ : Set V)ᶜ), w' ∈ c.supp ∧ M₀.Adj w.1 w'.1) ∧
    (∀ c ∈ (delGraph H A₀).oddComponents, ∀ x₁ x₂ : V,
      IsCompExit M₀ c x₁ → IsCompExit M₀ c x₂ → x₁ = x₂) := by
  let U₀ : Finset V := Finset.univ.filter (fun v : V => v ∉ M₀.verts)
  have hU₀_card : U₀.card = numUnmatched M₀ := by unfold numUnmatched; convert rfl
  let f : (delGraph H A₀).oddComponents → ↥((A₀ ∪ U₀ : Finset V) : Set V) := fun c =>
    let x := Classical.choose (exists_compExit_of_odd hM₀ c.2)
    have hx := (Classical.choose_spec (exists_compExit_of_odd hM₀ c.2)).1
    ⟨x, by
      rcases hx with hA | hnotM
      · exact Finset.mem_union_left U₀ hA
      · exact Finset.mem_union_right A₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotM⟩)⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have hval : (f c₁).1 = (f c₂).1 := congrArg Subtype.val heq
    have h1 : IsCompExit M₀ c₁.1 (f c₁).1 := (Classical.choose_spec (exists_compExit_of_odd hM₀ c₁.2)).2
    have h2 : IsCompExit M₀ c₂.1 (f c₂).1 := (Classical.choose_spec (exists_compExit_of_odd hM₀ c₂.2)).2
    exact Subtype.ext (eq_of_compExit hM₀ h1 (hval ▸ h2))
  have hle_AU : (delGraph H A₀).oddComponents.ncard ≤ (A₀ ∪ U₀).card := by
    have := Fintype.card_le_of_injective f hf_inj
    rw [card_coe_set', ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at this
    exact this
  have hdisj_A0_U0 : Disjoint A₀ U₀ := by
    have h1 := Finset.card_union_add_card_inter A₀ U₀
    have h0 : (A₀ ∩ U₀).card = 0 := by omega
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
  have hcard_eq : Fintype.card (delGraph H A₀).oddComponents =
                  Fintype.card ↥((A₀ ∪ U₀ : Finset V) : Set V) := by
    rw [card_coe_set', Finset.card_union_of_disjoint hdisj_A0_U0, hU₀_card,
        ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hA₀_bar
  have hf_surj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hf_inj
  -- Part 1: Every a ∈ A₀ is matched into an odd component!
  have hpart1 : ∀ a ∈ A₀, ∃ w : ↥((A₀ : Set V)ᶜ), M₀.Adj a w.1 ∧
      (delGraph H A₀).connectedComponentMk w ∈ (delGraph H A₀).oddComponents := by
    intro a haA0
    rcases hf_surj ⟨a, Finset.mem_union_left U₀ haA0⟩ with ⟨c, hc_eq⟩
    have hfa : (f c).1 = a := congrArg Subtype.val hc_eq
    have hspec : IsCompExit M₀ c.1 a := hfa ▸ (Classical.choose_spec (exists_compExit_of_odd hM₀ c.2)).2
    rcases hspec with ⟨ha_notM, _⟩ | ⟨_, w, hwc, hMaw⟩
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_notM⟩)
        (Finset.disjoint_left.mp hdisj_A0_U0 haA0)
    · rw [ConnectedComponent.mem_supp_iff] at hwc
      exact ⟨w, hMaw, hwc.symm ▸ c.2⟩
  -- Part 2: Every even component is matched internally!
  have hpart2 : ∀ c : (delGraph H A₀).ConnectedComponent, c ∉ (delGraph H A₀).oddComponents →
      ∀ w : ↥((A₀ : Set V)ᶜ), w ∈ c.supp →
        ∃ w' : ↥((A₀ : Set V)ᶜ), w' ∈ c.supp ∧ M₀.Adj w.1 w'.1 := by
    intro c hc_even w hwc
    have hw_M : w.1 ∈ M₀.verts := by
      by_contra hw_notM
      have hwU : w.1 ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ w.1, hw_notM⟩
      rcases hf_surj ⟨w.1, Finset.mem_union_right A₀ hwU⟩ with ⟨c', hc'_eq⟩
      have hfc' : (f c').1 = w.1 := congrArg Subtype.val hc'_eq
      have hspec : IsCompExit M₀ c'.1 w.1 := hfc' ▸ (Classical.choose_spec (exists_compExit_of_odd hM₀ c'.2)).2
      rcases hspec with ⟨_, _, hwc'⟩ | ⟨hwA, _⟩
      · rw [ConnectedComponent.mem_supp_iff] at hwc hwc'
        exact hc_even ((hwc.symm.trans hwc') ▸ c'.2)
      · exact w.2 hwA
    rcases hM₀ hw_M with ⟨z, hwz, _⟩
    have hz_notA0 : z ∉ (A₀ : Set V) := by
      intro hzA0
      rcases hpart1 z hzA0 with ⟨w', hMzw', hw'odd⟩
      have : w' = w := Subtype.ext (hM₀.eq_of_adj_left hMzw' (M₀.symm.symm _ _ hwz))
      rw [this] at hw'odd
      rw [ConnectedComponent.mem_supp_iff] at hwc
      exact hc_even (hwc ▸ hw'odd)
    have hzc : (⟨z, hz_notA0⟩ : ↥((A₀ : Set V)ᶜ)) ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hwc ⊢
      exact (ConnectedComponent.eq.mpr (show (delGraph H A₀).Adj w ⟨z, hz_notA0⟩ from M₀.adj_sub hwz).reachable).symm.trans hwc
    exact ⟨⟨z, hz_notA0⟩, hzc, hwz⟩
  -- Part 3: Every odd component c₀ has a UNIQUE exit!
  refine ⟨hpart1, hpart2, ?_⟩
  intro c₀ hc₀ x₁ x₂ hx1 hx2
  by_contra hx12
  have hx1AU : x₁ ∈ A₀ ∪ U₀ := by
    rcases hx1 with ⟨hnotM, _⟩ | ⟨hA, _⟩
    · exact Finset.mem_union_right A₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotM⟩)
    · exact Finset.mem_union_left U₀ hA
  have hx2AU : x₂ ∈ A₀ ∪ U₀ := by
    rcases hx2 with ⟨hnotM, _⟩ | ⟨hA, _⟩
    · exact Finset.mem_union_right A₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotM⟩)
    · exact Finset.mem_union_left U₀ hA
  have hexw : ∀ {x : V}, IsCompExit M₀ c₀ x →
      ∃ w : ↥((A₀ : Set V)ᶜ), w ∈ c₀.supp ∧
        ((x = w.1 ∧ x ∉ M₀.verts) ∨ (x ∈ A₀ ∧ M₀.Adj x w.1)) := by
    intro x hx
    rcases hx with ⟨hnotM, hxnotA, hxc⟩ | ⟨hA, y, hyc, hM⟩
    · exact ⟨⟨x, hxnotA⟩, hxc, Or.inl ⟨rfl, hnotM⟩⟩
    · exact ⟨y, hyc, Or.inr ⟨hA, hM⟩⟩
  rcases hexw hx1 with ⟨w₁, hw1c, hw1p⟩
  rcases hexw hx2 with ⟨w₂, hw2c, hw2p⟩
  have hw12_ne : w₁ ≠ w₂ := by
    intro heq; rw [← heq] at hw2p
    rcases hw1p with ⟨rfl, h1U⟩ | ⟨_, h1M⟩ <;> rcases hw2p with ⟨rfl, h2U⟩ | ⟨_, h2M⟩
    · exact hx12 rfl
    · exact absurd (M₀.edge_vert (M₀.symm.symm _ _ h2M)) h1U
    · exact absurd (M₀.edge_vert (M₀.symm.symm _ _ h1M)) h2U
    · exact hx12 (hM₀.eq_of_adj_right h1M h2M)
  have h3rd : ∃ x₃ ∈ A₀ ∪ U₀, x₃ ≠ x₁ ∧ x₃ ≠ x₂ ∧ IsCompExit M₀ c₀ x₃ := by
    by_contra hno3; push Not at hno3
    set Srem : Set V := (Subtype.val '' c₀.supp) \ {w₁.1, w₂.1}
    let Mrem : (H.induce Srem).Subgraph := {
      verts := Set.univ
      Adj := fun x y => M₀.Adj x.1 y.1
      adj_sub := fun huv => M₀.adj_sub huv
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => M₀.symm.symm _ _ h⟩
    }
    have hMrem_perf : Mrem.IsPerfectMatching := by
      refine ⟨?_, fun _ => Set.mem_univ _⟩
      intro ⟨v, hv_img, hv'_ne⟩ _
      rcases hv_img with ⟨⟨v', hv'notA⟩, hv'c0, hv'eq⟩
      subst hv'eq
      have hv'ne1 : v' ≠ w₁.1 := fun h => hv'_ne (Or.inl h)
      have hv'ne2 : v' ≠ w₂.1 := fun h => hv'_ne (Or.inr h)
      have hv_M : v' ∈ M₀.verts := by
        by_contra hn
        have hvU : v' ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hnx1 : v' ≠ x₁ := by
          intro h; rw [← h] at hw1p
          rcases hw1p with ⟨heq, _⟩ | ⟨hA, _⟩; exact hv'ne1 heq; exact hv'notA hA
        have hnx2 : v' ≠ x₂ := by
          intro h; rw [← h] at hw2p
          rcases hw2p with ⟨heq, _⟩ | ⟨hA, _⟩; exact hv'ne2 heq; exact hv'notA hA
        exact hno3 v' (Finset.mem_union_right A₀ hvU) hnx1 hnx2 (Or.inl ⟨hn, hv'notA, hv'c0⟩)
      rcases hM₀ hv_M with ⟨z, hvz, hz_uniq⟩
      have hz_notA : z ∉ (A₀ : Set V) := by
        intro hzA
        have hnx1 : z ≠ x₁ := by
          intro h; rw [← h] at hw1p
          rcases hw1p with ⟨_, hU⟩ | ⟨_, hM1⟩
          · exact absurd (M₀.edge_vert (M₀.symm.symm _ _ hvz)) hU
          · exact hv'ne1 (hM₀.eq_of_adj_left (M₀.symm.symm _ _ hvz) hM1)
        have hnx2 : z ≠ x₂ := by
          intro h; rw [← h] at hw2p
          rcases hw2p with ⟨_, hU⟩ | ⟨_, hM2⟩
          · exact absurd (M₀.edge_vert (M₀.symm.symm _ _ hvz)) hU
          · exact hv'ne2 (hM₀.eq_of_adj_left (M₀.symm.symm _ _ hvz) hM2)
        exact hno3 z (Finset.mem_union_left U₀ hzA) hnx1 hnx2 (Or.inr ⟨hzA, ⟨v', hv'notA⟩, hv'c0, M₀.symm.symm _ _ hvz⟩)
      have hzc0 : (⟨z, hz_notA⟩ : ↥((A₀ : Set V)ᶜ)) ∈ c₀.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hv'c0 ⊢
        exact (ConnectedComponent.eq.mpr (show (delGraph H A₀).Adj ⟨v', hv'notA⟩ ⟨z, hz_notA⟩ from M₀.adj_sub hvz).reachable).symm.trans hv'c0
      have hzne1 : z ≠ w₁.1 := by
        intro h; rw [h] at hvz
        rcases hw1p with ⟨rfl, hU⟩ | ⟨hA, hM1⟩
        · exact absurd (M₀.edge_vert (M₀.symm.symm _ _ hvz)) hU
        · exact hv'notA ((hM₀.eq_of_adj_right hvz hM1) ▸ hA)
      have hzne2 : z ≠ w₂.1 := by
        intro h; rw [h] at hvz
        rcases hw2p with ⟨rfl, hU⟩ | ⟨hA, hM2⟩
        · exact absurd (M₀.edge_vert (M₀.symm.symm _ _ hvz)) hU
        · exact hv'notA ((hM₀.eq_of_adj_right hvz hM2) ▸ hA)
      exact ⟨⟨z, ⟨⟨⟨z, hz_notA⟩, hzc0, rfl⟩, fun h => by rcases h with h | h; exact hzne1 h; exact hzne2 h⟩⟩,
        hvz, fun y hy => Subtype.ext (hz_uniq y.1 hy)⟩
    have hev_rem : Even (Nat.card ↥Srem) := by
      simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using hMrem_perf.even_card
    have hSrem_card : Nat.card ↥Srem + 2 = c₀.supp.ncard := by
      have h1 : Nat.card ↥Srem = Srem.ncard := by
        rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Set.toFinset_card]
      have h2 : Srem.ncard + ({w₁.1, w₂.1} : Set V).ncard = (Subtype.val '' c₀.supp).ncard := by
        rw [Set.ncard_sdiff_add_ncard_of_subset _ (Set.toFinite _)]
        intro v hv; rcases hv with rfl | rfl; exact ⟨w₁, hw1c, rfl⟩; exact ⟨w₂, hw2c, rfl⟩
      have h3 : ({w₁.1, w₂.1} : Set V).ncard = 2 := Set.ncard_pair (fun h => hw12_ne (Subtype.ext h))
      have h4 : (Subtype.val '' c₀.supp).ncard = c₀.supp.ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      omega
    have hc₀_odd : Odd c₀.supp.ncard := hc₀
    rcases hev_rem with ⟨k, hk⟩; rcases hc₀_odd with ⟨m, hm⟩; omega
  rcases h3rd with ⟨x₃, hx3AU, hx3x1, hx3x2, hx3_ex⟩
  let fOther : ↥((delGraph H A₀).oddComponents \ {c₀}) → ↥((A₀ ∪ U₀ : Finset V) : Set V) :=
    fun c => f ⟨c.1, c.2.1⟩
  let f3 : Fin 3 → ↥((A₀ ∪ U₀ : Finset V) : Set V) := fun i =>
    if i = 0 then ⟨x₁, hx1AU⟩ else if i = 1 then ⟨x₂, hx2AU⟩ else ⟨x₃, hx3AU⟩
  have hf3_ex : ∀ i : Fin 3, IsCompExit M₀ c₀ (f3 i).1 := by
    intro i; fin_cases i; exact hx1; exact hx2; exact hx3_ex
  have hf3_inj : Function.Injective f3 := by
    intro i j hij
    have hv : (f3 i).1 = (f3 j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [f3] at hv ⊢
    · exact absurd hv hx12
    · exact absurd hv.symm hx3x1
    · exact absurd hv.symm hx12
    · exact absurd hv.symm hx3x2
    · exact absurd hv hx3x1
    · exact absurd hv hx3x2
  have hfAll_inj : Function.Injective (Sum.elim fOther f3) := by
    intro a b hab
    cases a with
    | inl c₁ =>
      cases b with
      | inl c₂ => exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj (hf_inj hab)))
      | inr i =>
        have hv : (fOther c₁).1 = (f3 i).1 := congrArg Subtype.val hab
        have h1 : IsCompExit M₀ c₁.1 (fOther c₁).1 :=
          (Classical.choose_spec (exists_compExit_of_odd hM₀ c₁.2.1)).2
        exact absurd (eq_of_compExit hM₀ h1 (hv ▸ hf3_ex i)) c₁.2.2
    | inr i =>
      cases b with
      | inl c₂ =>
        have hv : (f3 i).1 = (fOther c₂).1 := congrArg Subtype.val hab
        have h2 : IsCompExit M₀ c₂.1 (fOther c₂).1 :=
          (Classical.choose_spec (exists_compExit_of_odd hM₀ c₂.2.1)).2
        exact absurd (eq_of_compExit hM₀ (hv ▸ hf3_ex i) h2).symm c₂.2.2
      | inr j => exact congrArg Sum.inr (hf3_inj hab)
  have hle_all := Fintype.card_le_of_injective (Sum.elim fOther f3) hfAll_inj
  rw [Fintype.card_sum, Fintype.card_fin, card_coe_set'] at hle_all
  have h1 : Fintype.card ↥((delGraph H A₀).oddComponents \ {c₀}) = (delGraph H A₀).oddComponents.ncard - 1 := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    have hadd := Set.ncard_sdiff_singleton_add_one hc₀ (Set.toFinite _)
    omega
  have h2 : (A₀ ∪ U₀).card ≤ A₀.card + numUnmatched M₀ := (Finset.card_union_le A₀ U₀).trans (by omega)
  omega

omit [DecidableEq V] in
/-- **Theorem 6 (Gallai–Edmonds Factor-Critical Hall Barrier):**
For every finite graph `H` with `d = minUnmatched H ≥ 2`, there exist a vertex subset
`A* : Finset V` and a collection `D* : Finset (delGraph H A*).ConnectedComponent` such that:
1. `D*.card = A*.card + d` (hence `2 ≤ D*.card`);
2. Every `c ∈ D*` has odd cardinality and is factor-critical;
3. For every `c₀ ∈ D*` and every `u ∈ c₀.supp`, there exists an optimal matching `M_u` of `H`
   (`numUnmatched M_u = d`) missing `u.1` and matching `c₀.supp \ {u}` strictly internally;
4. No edge of `H` leaves any `c ∈ D*` to any other vertex outside `A*`;
5. `A*` injects into `D*` along edges of `H` (Hall's Marriage Theorem). -/
theorem exists_gallai_barrier (H : SimpleGraph V) (hd2 : 2 ≤ minUnmatched H) :
    ∃ (A : Finset V) (D : Finset (delGraph H A).ConnectedComponent),
      D.card = A.card + minUnmatched H ∧
      (∀ c ∈ D, Odd c.supp.ncard) ∧
      (∀ c ∈ D, ∀ u : ↥((A : Set V)ᶜ), u ∈ c.supp →
        ∃ M : H.Subgraph, M.IsMatching ∧ numUnmatched M = minUnmatched H ∧
          u.1 ∉ M.verts ∧
          (∀ x y : V, M.Adj x y → ((∃ hx : x ∉ (A : Set V), (⟨x, hx⟩ : ↥((A : Set V)ᶜ)) ∈ c.supp) ↔
                                    (∃ hy : y ∉ (A : Set V), (⟨y, hy⟩ : ↥((A : Set V)ᶜ)) ∈ c.supp))) ∧
          (∀ x : ↥((A : Set V)ᶜ), x ∈ c.supp → x ≠ u → x.1 ∈ M.verts)) ∧
      (∀ c ∈ D, ∀ x : ↥((A : Set V)ᶜ), x ∈ c.supp →
        ∀ y : ↥((A : Set V)ᶜ), H.Adj x.1 y.1 → y ∈ c.supp) ∧
      (∃ f : ↥(A : Set V) → ↥(D : Set (delGraph H A).ConnectedComponent),
        Function.Injective f ∧
        ∀ a : ↥(A : Set V), ∃ w : ↥((A : Set V)ᶜ), w ∈ (f a).1.supp ∧ H.Adj a.1 w.1) ∧
      (∀ c ∈ D, ∀ u : ↥((A : Set V)ᶜ), u ∈ c.supp →
        ∃ Mc : (H.induce ((Subtype.val '' c.supp) \ {u.1})).Subgraph, Mc.IsPerfectMatching) := by
  set d := minUnmatched H
  -- Step 1: Maximum-cardinality Tutte–Berge barrier A₀
  have hbar_ex : ∃ n : ℕ, ∃ A₀ : Finset V,
      A₀.card = Fintype.card V - n ∧ (delGraph H A₀).oddComponents.ncard = A₀.card + d := by
    rcases exists_tutte_berge_barrier H hd2 with ⟨A₀, hA₀⟩
    have hle : A₀.card ≤ Fintype.card V := Finset.card_le_univ A₀
    exact ⟨Fintype.card V - A₀.card, A₀, by omega, hA₀⟩
  let n₀ := Nat.find hbar_ex
  rcases Nat.find_spec hbar_ex with ⟨A₀, hA₀_card, hA₀_bar⟩
  have hA₀_max : ∀ A' : Finset V, (delGraph H A').oddComponents.ncard = A'.card + d →
      A'.card ≤ A₀.card := by
    intro A' hA'
    by_contra hgt; push Not at hgt
    have hleV : A'.card ≤ Fintype.card V := Finset.card_le_univ A'
    exact Nat.find_min hbar_ex (by omega : Fintype.card V - A'.card < n₀) ⟨A', by omega, hA'⟩
  have hfc : ∀ c ∈ (delGraph H A₀).oddComponents, ∀ u : ↥((A₀ : Set V)ᶜ), u ∈ c.supp →
      ∃ Mc : (H.induce ((Subtype.val '' c.supp) \ {u.1})).Subgraph, Mc.IsPerfectMatching :=
    fun _ hc _ hu => factor_critical_of_max_barrier hA₀_bar hA₀_max hc hu
  -- Step 2: Optimal matching M₀ & tightness properties
  rcases minUnmatched_spec H with ⟨M₀, hM₀, hM₀_le⟩
  have hM₀_eq : numUnmatched M₀ = d := by have := minUnmatched_le hM₀; omega
  rcases tight_matching_properties hM₀ (hM₀_eq.symm ▸ hA₀_bar) with ⟨hM₀_A, hM₀_even, hunique_exit⟩
  set D_all : Finset (delGraph H A₀).ConnectedComponent := (delGraph H A₀).oddComponents.toFinset
  have hDall_card : D_all.card = A₀.card + d := by
    rw [← Set.ncard_eq_toFinset_card']; exact hA₀_bar
  let adjComp : V → Finset (delGraph H A₀).ConnectedComponent := fun a =>
    D_all.filter (fun c => ∃ w : ↥((A₀ : Set V)ᶜ), w ∈ c.supp ∧ H.Adj a w.1)
  -- Step 3: Maximal tight Hall subset S ⊆ A₀
  have hS_ex : ∃ n : ℕ, ∃ S : Finset V,
      S ⊆ A₀ ∧ S.card = A₀.card - n ∧ (S.biUnion adjComp).card ≤ S.card :=
    ⟨A₀.card, ∅, Finset.empty_subset A₀, by simp, by simp⟩
  let m₀ := Nat.find hS_ex
  rcases Nat.find_spec hS_ex with ⟨S, hS_sub, hS_card, hS_le⟩
  have hS_max : ∀ S' : Finset V, S' ⊆ A₀ → (S'.biUnion adjComp).card ≤ S'.card → S'.card ≤ S.card := by
    intro S' hS'sub hS'le
    by_contra hgt; push Not at hgt
    have hleA0 := Finset.card_le_card hS'sub
    exact Nat.find_min hS_ex (by omega : A₀.card - S'.card < m₀) ⟨S', hS'sub, by omega, hS'le⟩
  set D_S : Finset (delGraph H A₀).ConnectedComponent := S.biUnion adjComp
  let gS : ↥(S : Set V) → ↥(D_S : Set (delGraph H A₀).ConnectedComponent) := fun s =>
    let w := Classical.choose (hM₀_A s.1 (hS_sub s.2))
    let hw := Classical.choose_spec (hM₀_A s.1 (hS_sub s.2))
    ⟨(delGraph H A₀).connectedComponentMk w, Finset.mem_biUnion.mpr ⟨s.1, s.2,
      Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hw.2, w, by rw [ConnectedComponent.mem_supp_iff], M₀.adj_sub hw.1⟩⟩⟩
  have hgS_inj : Function.Injective gS := by
    intro s₁ s₂ heq
    have hval : (gS s₁).1 = (gS s₂).1 := congrArg Subtype.val heq
    have hw1 := Classical.choose_spec (hM₀_A s₁.1 (hS_sub s₁.2))
    have hw2 := Classical.choose_spec (hM₀_A s₂.1 (hS_sub s₂.2))
    have hex1 : IsCompExit M₀ (gS s₁).1 s₁.1 :=
      Or.inr ⟨hS_sub s₁.2, Classical.choose (hM₀_A s₁.1 (hS_sub s₁.2)),
              by rw [ConnectedComponent.mem_supp_iff], hw1.1⟩
    have hex2 : IsCompExit M₀ (gS s₁).1 s₂.1 :=
      Or.inr ⟨hS_sub s₂.2, Classical.choose (hM₀_A s₂.1 (hS_sub s₂.2)),
              by rw [ConnectedComponent.mem_supp_iff]; exact hval.symm, hw2.1⟩
    exact Subtype.ext (hunique_exit _ hw1.2 _ _ hex1 hex2)
  have hS_eq_DS : D_S.card = S.card := by
    have hge := Fintype.card_le_of_injective gS hgS_inj
    rw [card_coe_set', card_coe_set'] at hge; omega
  have hgS_surj : Function.Surjective gS :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hS_eq_DS]))).mp hgS_inj
  -- Step 4: A* = A₀ \ S, Dstar0 = D_all \ D_S
  set Astar : Finset V := A₀ \ S
  set Dstar0 : Finset (delGraph H A₀).ConnectedComponent := D_all \ D_S
  have hDstar0_card : Dstar0.card = Astar.card + d := by
    have hDS_sub : D_S ⊆ D_all := fun c hc => by
      rcases Finset.mem_biUnion.mp hc with ⟨_, _, hcf⟩; exact (Finset.mem_filter.mp hcf).1
    rw [Finset.card_sdiff_of_subset hDS_sub, Finset.card_sdiff_of_subset hS_sub, hDall_card, hS_eq_DS]
    have := Finset.card_le_card hS_sub; omega
  have hno_S_edge : ∀ c ∈ Dstar0, ∀ w : ↥((A₀ : Set V)ᶜ), w ∈ c.supp →
      ∀ s ∈ S, ¬ H.Adj s w.1 := by
    intro c hc w hwc s hs hadj
    exact (Finset.mem_sdiff.mp hc).2
      (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1, w, hwc, hadj⟩⟩)
  have hHall_strict : ∀ S' : Finset V, S' ⊆ Astar → S'.Nonempty →
      S'.card + 1 ≤ ((S'.biUnion adjComp) ∩ Dstar0).card := by
    intro S' hS'sub hS'ne
    by_contra hlt; push Not at hlt
    have hdisj_SS' : Disjoint S S' := Finset.disjoint_sdiff.mono_right hS'sub
    have hsub_A0 : S ∪ S' ⊆ A₀ := Finset.union_subset hS_sub (hS'sub.trans Finset.sdiff_subset)
    have hbi_eq : (S ∪ S').biUnion adjComp = D_S ∪ ((S'.biUnion adjComp) ∩ Dstar0) := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_inter, Dstar0, Finset.mem_sdiff]
      constructor
      · rintro ⟨a, haS | haS', hca⟩
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨a, haS, hca⟩)
        · by_cases hDS : c ∈ D_S
          · exact Or.inl hDS
          · exact Or.inr ⟨⟨a, haS', hca⟩, (Finset.mem_filter.mp hca).1, hDS⟩
      · rintro (hDS | ⟨⟨a, haS', hca⟩, _, _⟩)
        · rcases Finset.mem_biUnion.mp hDS with ⟨a, haS, hca⟩; exact ⟨a, Or.inl haS, hca⟩
        · exact ⟨a, Or.inr haS', hca⟩
    have hle_SS' : ((S ∪ S').biUnion adjComp).card ≤ (S ∪ S').card := by
      rw [hbi_eq, Finset.card_union_of_disjoint hdisj_SS']
      have h1 := Finset.card_union_le D_S ((S'.biUnion adjComp) ∩ Dstar0)
      omega
    have hmax := hS_max (S ∪ S') hsub_A0 hle_SS'
    rw [Finset.card_union_of_disjoint hdisj_SS'] at hmax
    have hpos := Finset.card_pos.mpr hS'ne; omega
  -- Lift each c ∈ Dstar0 to a component embFun c of delGraph H Astar with identical vertex set!
  have hcomp_lift : ∀ c ∈ Dstar0, ∃ c' : (delGraph H Astar).ConnectedComponent,
      Subtype.val '' c'.supp = Subtype.val '' c.supp := by
    intro c hc
    rcases c.nonempty_supp with ⟨w₀, hw₀⟩
    have hw₀_notAstar : w₀.1 ∉ (Astar : Set V) := fun h => w₀.2 (Finset.sdiff_subset h)
    let c' : (delGraph H Astar).ConnectedComponent := (delGraph H Astar).connectedComponentMk ⟨w₀.1, hw₀_notAstar⟩
    refine ⟨c', ?_⟩
    ext v; simp only [Set.mem_image, ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨⟨v, hvAstar⟩, hvc', rfl⟩
      rcases ConnectedComponent.eq.mp hvc' with ⟨p⟩
      have hlift : ∀ {a b : ↥((Astar : Set V)ᶜ)} (q : (delGraph H Astar).Walk a b),
          (∃ hbA0 : b.1 ∉ (A₀ : Set V), (⟨b.1, hbA0⟩ : ↥((A₀ : Set V)ᶜ)) ∈ c.supp) →
          ∃ haA0 : a.1 ∉ (A₀ : Set V), (⟨a.1, haA0⟩ : ↥((A₀ : Set V)ᶜ)) ∈ c.supp := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a b e hab _ ih =>
          intro he
          rcases ih he with ⟨hbA0, hbc⟩
          have haA0 : a.1 ∉ (A₀ : Set V) := by
            intro haA0
            have haS : a.1 ∈ S := by by_contra hn; exact a.2 (Finset.mem_sdiff.mpr ⟨haA0, hn⟩)
            exact hno_S_edge c hc ⟨b.1, hbA0⟩ hbc a.1 haS hab
          refine ⟨haA0, ?_⟩
          rw [ConnectedComponent.mem_supp_iff] at hbc ⊢
          exact (ConnectedComponent.eq.mpr (show (delGraph H A₀).Adj ⟨a.1, haA0⟩ ⟨b.1, hbA0⟩ from hab).reachable).trans hbc
      rcases hlift p ⟨w₀.2, hw₀⟩ with ⟨hvA0, hvc⟩
      exact ⟨⟨v, hvA0⟩, hvc, rfl⟩
    · rintro ⟨w, hwc, rfl⟩
      refine ⟨⟨w.1, fun h => w.2 (Finset.sdiff_subset h)⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at hw₀
      rcases ConnectedComponent.eq.mp (hwc.trans hw₀.symm) with ⟨p⟩
      have hlift : ∀ {a b : ↥((A₀ : Set V)ᶜ)} (q : (delGraph H A₀).Walk a b),
          (delGraph H Astar).Reachable
            ⟨a.1, fun h => a.2 (Finset.sdiff_subset h)⟩
            ⟨b.1, fun h => b.2 (Finset.sdiff_subset h)⟩ := by
        intro a b q; induction q with
        | nil => exact Reachable.refl _
        | @cons a b e hab _ ih =>
          exact ((show (delGraph H Astar).Adj
            ⟨a.1, fun h => a.2 (Finset.sdiff_subset h)⟩
            ⟨b.1, fun h => b.2 (Finset.sdiff_subset h)⟩ from hab).reachable).trans ih
      exact ConnectedComponent.eq.mpr (hlift p)
  let embFun : ↥(Dstar0 : Set (delGraph H A₀).ConnectedComponent) → (delGraph H Astar).ConnectedComponent :=
    fun c => Classical.choose (hcomp_lift c.1 c.2)
  have hemb_supp : ∀ c : ↥(Dstar0 : Set (delGraph H A₀).ConnectedComponent),
      Subtype.val '' (embFun c).supp = Subtype.val '' c.1.supp :=
    fun c => Classical.choose_spec (hcomp_lift c.1 c.2)
  have hemb_inj : Function.Injective embFun := by
    intro c₁ c₂ heq
    have h3 : Subtype.val '' c₁.1.supp = Subtype.val '' c₂.1.supp :=
      (hemb_supp c₁).symm.trans ((congrArg (fun x : (delGraph H Astar).ConnectedComponent => Subtype.val '' x.supp) heq).trans (hemb_supp c₂))
    rcases c₁.1.nonempty_supp with ⟨w, hw1⟩
    rcases (h3 ▸ ⟨w, hw1, rfl⟩ : w.1 ∈ Subtype.val '' c₂.1.supp) with ⟨w', hw2, hww'⟩
    have : w = w' := Subtype.ext hww'.symm
    rw [← this] at hw2; rw [ConnectedComponent.mem_supp_iff] at hw1 hw2
    exact Subtype.ext (hw1.symm.trans hw2)
  let Dstar : Finset (delGraph H Astar).ConnectedComponent := Finset.univ.image embFun
  have hDstar_card : Dstar.card = Astar.card + d := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, card_coe_set', hDstar0_card]
  have hHall_miss : ∀ c₀ ∈ Dstar0,
      ∃ f : ↥(Astar : Set V) → (delGraph H A₀).ConnectedComponent,
        Function.Injective f ∧
        ∀ a : ↥(Astar : Set V), f a ∈ Dstar0.erase c₀ ∧ f a ∈ adjComp a.1 := by
    intro c₀ _
    let t : ↥(Astar : Set V) → Finset (delGraph H A₀).ConnectedComponent :=
      fun a => (adjComp a.1) ∩ (Dstar0.erase c₀)
    have hcond : ∀ s : Finset ↥(Astar : Set V), s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs : s.Nonempty
      · set sV : Finset V := s.image Subtype.val
        have hsV_sub : sV ⊆ Astar := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩; exact a.2
        have hsV_card : sV.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
        have hstrict := hHall_strict sV hsV_sub (hs.image Subtype.val)
        have hsub : ((sV.biUnion adjComp) ∩ Dstar0).erase c₀ ⊆ s.biUnion t := by
          intro c hc
          have hc_ne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          rcases Finset.mem_inter.mp (Finset.mem_erase.mp hc).2 with ⟨hbi, hcD⟩
          rcases Finset.mem_biUnion.mp hbi with ⟨v, hv, hcv⟩
          rcases Finset.mem_image.mp hv with ⟨a, has, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨a, has, Finset.mem_inter.mpr ⟨hcv, Finset.mem_erase.mpr ⟨hc_ne, hcD⟩⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 : ((sV.biUnion adjComp) ∩ Dstar0).card - 1 ≤ (((sV.biUnion adjComp) ∩ Dstar0).erase c₀).card :=
          Finset.pred_card_le_card_erase
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp
    rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond with ⟨f, hf_inj, hf_mem⟩
    exact ⟨f, hf_inj, fun a => ⟨(Finset.mem_inter.mp (hf_mem a)).2, (Finset.mem_inter.mp (hf_mem a)).1⟩⟩
  -- Assemble all 6 clauses!
  refine ⟨Astar, Dstar, hDstar_card, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' hc'
    rcases Finset.mem_image.mp hc' with ⟨c, _, rfl⟩
    have h1 : (embFun c).supp.ncard = (Subtype.val '' (embFun c).supp).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    have h2 : c.1.supp.ncard = (Subtype.val '' c.1.supp).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    rw [h1, hemb_supp c, ← h2]
    show c.1 ∈ (delGraph H A₀).oddComponents
    exact Set.mem_toFinset.mp (Finset.mem_sdiff.mp c.2).1
  · intro c' hc' u hu
    rcases Finset.mem_image.mp hc' with ⟨c₀, _, rfl⟩
    rcases hHall_miss c₀.1 c₀.2 with ⟨fHall, hfHall_inj, hfHall_mem⟩
    rcases ((hemb_supp c₀) ▸ ⟨u, hu, rfl⟩ : u.1 ∈ Subtype.val '' c₀.1.supp) with ⟨u₀, hu₀_c0, hu₀_eq⟩
    have hwa_ex : ∀ a : ↥(Astar : Set V),
        ∃ w : ↥((A₀ : Set V)ᶜ), w ∈ (fHall a).supp ∧ H.Adj a.1 w.1 :=
      fun a => (Finset.mem_filter.mp (hfHall_mem a).2).2
    let wa : ↥(Astar : Set V) → ↥((A₀ : Set V)ᶜ) := fun a => Classical.choose (hwa_ex a)
    have hwa_spec : ∀ a : ↥(Astar : Set V), wa a ∈ (fHall a).supp ∧ H.Adj a.1 (wa a).1 :=
      fun a => Classical.choose_spec (hwa_ex a)
    have hpivot_ex : ∀ c : (delGraph H A₀).ConnectedComponent, c ∈ Dstar0 →
        ∃ w : ↥((A₀ : Set V)ᶜ), w ∈ c.supp ∧
          (c = c₀.1 → w = u₀) ∧
          (∀ a : ↥(Astar : Set V), fHall a = c → w = wa a) := by
      intro c _
      by_cases hc0 : c = c₀.1
      · subst hc0
        exact ⟨u₀, hu₀_c0, fun _ => rfl, fun a ha => absurd ha (Finset.mem_erase.mp (hfHall_mem a).1).1⟩
      · by_cases hhit : ∃ a : ↥(Astar : Set V), fHall a = c
        · rcases hhit with ⟨a, rfl⟩
          exact ⟨wa a, (hwa_spec a).1, fun h => absurd h hc0, fun a' ha' => by rw [hfHall_inj ha']⟩
        · push Not at hhit
          rcases c.nonempty_supp with ⟨w, hw⟩
          exact ⟨w, hw, fun h => absurd h hc0, fun a ha => absurd ha (hhit a)⟩
    let piv : ∀ c ∈ Dstar0, ↥((A₀ : Set V)ᶜ) := fun c hc => Classical.choose (hpivot_ex c hc)
    have hpiv_spec : ∀ c (hc : c ∈ Dstar0), piv c hc ∈ c.supp ∧
        (c = c₀.1 → piv c hc = u₀) ∧ (∀ a : ↥(Astar : Set V), fHall a = c → piv c hc = wa a) :=
      fun c hc => Classical.choose_spec (hpivot_ex c hc)
    let PM : ∀ c (hc : c ∈ Dstar0),
        (H.induce ((Subtype.val '' c.supp) \ {(piv c hc).1})).Subgraph :=
      fun c hc => Classical.choose (hfc c (Set.mem_toFinset.mp (Finset.mem_sdiff.mp hc).1) (piv c hc) (hpiv_spec c hc).1)
    have hPM_perf : ∀ c (hc : c ∈ Dstar0), (PM c hc).IsPerfectMatching :=
      fun c hc => Classical.choose_spec (hfc c (Set.mem_toFinset.mp (Finset.mem_sdiff.mp hc).1) (piv c hc) (hpiv_spec c hc).1)
    let inDstar : V → Prop := fun v => ∃ hv : v ∉ (A₀ : Set V), (delGraph H A₀).connectedComponentMk ⟨v, hv⟩ ∈ Dstar0
    let inRest : V → Prop := fun v => v ∉ Astar ∧ ¬ inDstar v
    have hM0_rest : ∀ v : V, inRest v → ∃ w : V, inRest w ∧ M₀.Adj v w := by
      intro v ⟨hvAstar, hvnotD⟩
      by_cases hvA0 : v ∈ A₀
      · have hvS : v ∈ S := by by_contra h; exact hvAstar (Finset.mem_sdiff.mpr ⟨hvA0, h⟩)
        rcases hM₀_A v hvA0 with ⟨w, hMvw, hwodd⟩
        have hwDS : (delGraph H A₀).connectedComponentMk w ∈ D_S :=
          Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr
            ⟨Set.mem_toFinset.mpr hwodd, w, by rw [ConnectedComponent.mem_supp_iff], M₀.adj_sub hMvw⟩⟩
        refine ⟨w.1, ⟨fun h => w.2 (Finset.sdiff_subset h), ?_⟩, hMvw⟩
        rintro ⟨_, hwDstar⟩; exact (Finset.mem_sdiff.mp hwDstar).2 hwDS
      · set cv := (delGraph H A₀).connectedComponentMk (⟨v, hvA0⟩ : ↥((A₀ : Set V)ᶜ))
        by_cases hcvDall : cv ∈ D_all
        · have hcvDS : cv ∈ D_S := by
            by_contra hnotDS; exact hvnotD ⟨hvA0, Finset.mem_sdiff.mpr ⟨hcvDall, hnotDS⟩⟩
          rcases hgS_surj ⟨cv, hcvDS⟩ with ⟨s₀, hs₀_eq⟩
          have hs0_spec := Classical.choose_spec (hM₀_A s₀.1 (hS_sub s₀.2))
          have hcv_eq : (delGraph H A₀).connectedComponentMk (Classical.choose (hM₀_A s₀.1 (hS_sub s₀.2))) = cv :=
            congrArg Subtype.val hs₀_eq
          have hs0_ex : IsCompExit M₀ cv s₀.1 :=
            Or.inr ⟨hS_sub s₀.2, Classical.choose (hM₀_A s₀.1 (hS_sub s₀.2)),
              by rw [ConnectedComponent.mem_supp_iff]; exact hcv_eq, hs0_spec.1⟩
          have hv_M : v ∈ M₀.verts := by
            by_contra hv_notM
            have hv_ex : IsCompExit M₀ cv v := Or.inl ⟨hv_notM, hvA0, by rw [ConnectedComponent.mem_supp_iff]⟩
            have : v = s₀.1 := hunique_exit cv (Set.mem_toFinset.mp hcvDall) v s₀.1 hv_ex hs0_ex
            exact hvA0 (this ▸ hS_sub s₀.2)
          rcases hM₀ hv_M with ⟨z, hvz, _⟩
          by_cases hzA0 : z ∈ A₀
          · have hz_ex : IsCompExit M₀ cv z :=
              Or.inr ⟨hzA0, ⟨v, hvA0⟩, by rw [ConnectedComponent.mem_supp_iff], M₀.symm.symm _ _ hvz⟩
            have hzs0 : z = s₀.1 := hunique_exit cv (Set.mem_toFinset.mp hcvDall) z s₀.1 hz_ex hs0_ex
            refine ⟨z, ⟨fun h => (Finset.mem_sdiff.mp h).2 (hzs0 ▸ s₀.2), fun ⟨hznotA0, _⟩ => hznotA0 hzA0⟩, hvz⟩
          · have hz_cv : (delGraph H A₀).connectedComponentMk (⟨z, hzA0⟩ : ↥((A₀ : Set V)ᶜ)) = cv :=
              ConnectedComponent.eq.mpr (show (delGraph H A₀).Adj ⟨z, hzA0⟩ ⟨v, hvA0⟩ from M₀.adj_sub (M₀.symm.symm _ _ hvz)).reachable
            refine ⟨z, ⟨fun h => hzA0 (Finset.sdiff_subset h), ?_⟩, hvz⟩
            rintro ⟨_, hzDstar⟩; exact (Finset.mem_sdiff.mp hzDstar).2 (hz_cv ▸ hcvDS)
        · have hcv_even : cv ∉ (delGraph H A₀).oddComponents := fun h => hcvDall (Set.mem_toFinset.mpr h)
          rcases hM₀_even cv hcv_even ⟨v, hvA0⟩ (by rw [ConnectedComponent.mem_supp_iff]) with ⟨w', hw'cv, hMvw'⟩
          refine ⟨w'.1, ⟨fun h => w'.2 (Finset.sdiff_subset h), ?_⟩, hMvw'⟩
          rintro ⟨_, hw'Dstar⟩
          rw [ConnectedComponent.mem_supp_iff] at hw'cv
          exact hcvDall (hw'cv ▸ (Finset.mem_sdiff.mp hw'Dstar).1)
    let isMatchedVert : V → Prop := fun v =>
      inRest v ∨ v ∈ Astar ∨
      ∃ (c : (delGraph H A₀).ConnectedComponent) (hc : c ∈ Dstar0),
        (v ∈ (Subtype.val '' c.supp) \ {(piv c hc).1}) ∨
        (∃ a : ↥(Astar : Set V), fHall a = c ∧ v = (wa a).1)
    let adjMu : V → V → Prop := fun x y =>
      (inRest x ∧ inRest y ∧ M₀.Adj x y) ∨
      (∃ a : ↥(Astar : Set V), (x = a.1 ∧ y = (wa a).1) ∨ (y = a.1 ∧ x = (wa a).1)) ∨
      (∃ (c : (delGraph H A₀).ConnectedComponent) (hc : c ∈ Dstar0),
        ∃ (hx : x ∈ (Subtype.val '' c.supp) \ {(piv c hc).1})
          (hy : y ∈ (Subtype.val '' c.supp) \ {(piv c hc).1}),
          (PM c hc).Adj ⟨x, hx⟩ ⟨y, hy⟩)
    have hwa_inD : ∀ a : ↥(Astar : Set V), inDstar (wa a).1 := fun a =>
      ⟨(wa a).2, by
        have hmk : (delGraph H A₀).connectedComponentMk (wa a) = fHall a := by
          have := (hwa_spec a).1; rwa [ConnectedComponent.mem_supp_iff] at this
        rw [hmk]; exact (Finset.mem_erase.mp (hfHall_mem a).1).2⟩
    have hwa_notRest : ∀ a : ↥(Astar : Set V), ¬ inRest (wa a).1 := fun a h => h.2 (hwa_inD a)
    have ha_notRest : ∀ a : ↥(Astar : Set V), ¬ inRest a.1 := fun a h => h.1 a.2
    have hD_notRest : ∀ {c : (delGraph H A₀).ConnectedComponent}, c ∈ Dstar0 →
        ∀ {x : V}, x ∈ Subtype.val '' c.supp → ¬ inRest x := by
      intro c hc x hx hR
      rcases hx with ⟨w, hwc, hwx⟩; subst hwx
      rw [ConnectedComponent.mem_supp_iff] at hwc
      exact hR.2 ⟨w.2, hwc ▸ hc⟩
    have hD_notAstar : ∀ {c : (delGraph H A₀).ConnectedComponent},
        ∀ {x : V}, x ∈ Subtype.val '' c.supp → x ∉ Astar := by
      intro c x hx hxA
      rcases hx with ⟨w, _, hwx⟩; subst hwx
      exact w.2 (Finset.sdiff_subset hxA)
    have hD_unique_c : ∀ {c₁ c₂ : (delGraph H A₀).ConnectedComponent} {x : V},
        x ∈ Subtype.val '' c₁.supp → x ∈ Subtype.val '' c₂.supp → c₁ = c₂ := by
      intro c₁ c₂ x ⟨w₁, hw1, h1⟩ ⟨w₂, hw2, h2⟩
      have : w₁ = w₂ := Subtype.ext (h1.trans h2.symm)
      rw [this] at hw1; rw [ConnectedComponent.mem_supp_iff] at hw1 hw2
      exact hw1.symm.trans hw2
    have hwa_inj : Function.Injective (fun a : ↥(Astar : Set V) => (wa a).1) := fun a₁ a₂ heq =>
      hfHall_inj (hD_unique_c ⟨wa a₁, (hwa_spec a₁).1, rfl⟩ ⟨wa a₂, (hwa_spec a₂).1, heq.symm⟩)
    let Mu : H.Subgraph := {
      verts := {v : V | isMatchedVert v}
      Adj := adjMu
      adj_sub := by
        intro x y hxy
        rcases hxy with ⟨_, _, hM⟩ | ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c, hc, _, _, hPM⟩
        · exact M₀.adj_sub hM
        · exact (hwa_spec a).2
        · exact H.symm.symm _ _ (hwa_spec a).2
        · exact (PM c hc).adj_sub hPM
      edge_vert := by
        intro x y hxy
        rcases hxy with ⟨hx, _, _⟩ | ⟨a, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨c, hc, hx, _, _⟩
        · exact Or.inl hx
        · exact Or.inr (Or.inl a.2)
        · exact Or.inr (Or.inr ⟨fHall a, (Finset.mem_erase.mp (hfHall_mem a).1).2, Or.inr ⟨a, rfl, rfl⟩⟩)
        · exact Or.inr (Or.inr ⟨c, hc, Or.inl hx⟩)
      symm := ⟨by
        intro x y hxy
        rcases hxy with ⟨hx, hy, hM⟩ | ⟨a, h | h⟩ | ⟨c, hc, hx, hy, hPM⟩
        · exact Or.inl ⟨hy, hx, M₀.symm.symm _ _ hM⟩
        · exact Or.inr (Or.inl ⟨a, Or.inr h⟩)
        · exact Or.inr (Or.inl ⟨a, Or.inl h⟩)
        · exact Or.inr (Or.inr ⟨c, hc, hy, hx, (PM c hc).symm.symm _ _ hPM⟩)⟩
    }
    have hMu_match : Mu.IsMatching := by
      intro v hv
      rcases hv with hvRest | hvAstar | ⟨c, hcD, hv_pm | ⟨a, rfl, rfl⟩⟩
      · rcases hM0_rest v hvRest with ⟨w, hwRest, hMvw⟩
        refine ⟨w, Or.inl ⟨hvRest, hwRest, hMvw⟩, fun y hy => ?_⟩
        rcases hy with ⟨_, _, hMvy⟩ | ⟨a, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨c, hc, hx, _, _⟩
        · exact hM₀.eq_of_adj_left hMvy hMvw
        · exact absurd hvRest (ha_notRest a)
        · exact absurd hvRest (hwa_notRest a)
        · exact absurd hvRest (hD_notRest hc hx.1)
      · let a : ↥(Astar : Set V) := ⟨v, hvAstar⟩
        refine ⟨(wa a).1, Or.inr (Or.inl ⟨a, Or.inl ⟨rfl, rfl⟩⟩), fun y hy => ?_⟩
        rcases hy with ⟨hR, _, _⟩ | ⟨a', ⟨h1, rfl⟩ | ⟨_, h2⟩⟩ | ⟨c, _, hx, _, _⟩
        · exact absurd hR (ha_notRest a)
        · have : a' = a := Subtype.ext h1.symm; rw [this]
        · exact absurd a.2 (hD_notAstar ⟨wa a', (hwa_spec a').1, h2.symm⟩)
        · exact absurd a.2 (hD_notAstar hx.1)
      · rcases (hPM_perf c hcD).1 ((hPM_perf c hcD).2 ⟨v, hv_pm⟩) with ⟨y, hvy, hy_uniq⟩
        refine ⟨y.1, Or.inr (Or.inr ⟨c, hcD, hv_pm, y.2, hvy⟩), fun z hz => ?_⟩
        rcases hz with ⟨hR, _, _⟩ | ⟨a, ⟨rfl, _⟩ | ⟨_, hwa_eq⟩⟩ | ⟨c', hc', hx', hz', hPM'⟩
        · exact absurd hR (hD_notRest hcD hv_pm.1)
        · exact absurd a.2 (hD_notAstar hv_pm.1)
        · have hcf : fHall a = c := hD_unique_c ⟨wa a, (hwa_spec a).1, hwa_eq.symm⟩ hv_pm.1
          have hpiv_eq : piv c hcD = wa a := (hpiv_spec c hcD).2.2 a hcf
          exact absurd (hwa_eq.trans (congrArg Subtype.val hpiv_eq).symm) hv_pm.2
        · have hcc' : c' = c := hD_unique_c hx'.1 hv_pm.1
          subst hcc'; exact congrArg Subtype.val (hy_uniq ⟨z, hz'⟩ hPM')
      · refine ⟨a.1, Or.inr (Or.inl ⟨a, Or.inr ⟨rfl, rfl⟩⟩), fun y hy => ?_⟩
        rcases hy with ⟨hR, _, _⟩ | ⟨a', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩ | ⟨c', hc', hx', _, _⟩
        · exact absurd hR (hwa_notRest a)
        · exact absurd a'.2 (hD_notAstar ⟨wa a, (hwa_spec a).1, h1⟩)
        · have : a' = a := hwa_inj h2.symm; rw [this]
        · have hcf : fHall a = c' := hD_unique_c ⟨wa a, (hwa_spec a).1, rfl⟩ hx'.1
          have hpiv_eq : piv c' hc' = wa a := (hpiv_spec c' hc').2.2 a hcf
          exact absurd (congrArg Subtype.val hpiv_eq).symm hx'.2
    let FreeComp : Finset (delGraph H A₀).ConnectedComponent := Dstar0 \ Finset.univ.image fHall
    have hFree_card : FreeComp.card = d := by
      have himg_sub : Finset.univ.image fHall ⊆ Dstar0 := fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩; exact (Finset.mem_erase.mp (hfHall_mem a).1).2
      rw [Finset.card_sdiff_of_subset himg_sub, Finset.card_image_of_injective _ hfHall_inj,
          Finset.card_univ, card_coe_set', hDstar0_card]; omega
    have hUnm_eq : numUnmatched Mu = d := by
      unfold numUnmatched
      have hbij : (Finset.univ.filter (fun v : V => v ∉ Mu.verts)).card = FreeComp.card := by
        refine Finset.card_bij
          (fun v hv =>
            let hvA0 : v ∉ (A₀ : Set V) := by
              intro hA0
              have hvnotM : v ∉ Mu.verts := (Finset.mem_filter.mp hv).2
              by_cases hAs : v ∈ Astar
              · exact hvnotM (Or.inr (Or.inl hAs))
              · exact hvnotM (Or.inl ⟨hAs, fun ⟨hn, _⟩ => hn hA0⟩)
            (delGraph H A₀).connectedComponentMk ⟨v, hvA0⟩) ?_ ?_ ?_
        · intro v hv
          have hvnotM : v ∉ Mu.verts := (Finset.mem_filter.mp hv).2
          have hvAstar : v ∉ Astar := fun h => hvnotM (Or.inr (Or.inl h))
          have hvD : inDstar v := by by_contra h; exact hvnotM (Or.inl ⟨hvAstar, h⟩)
          rcases hvD with ⟨hvA0, hcvD⟩
          refine Finset.mem_sdiff.mpr ⟨hcvD, ?_⟩
          intro himg; rcases Finset.mem_image.mp himg with ⟨a, _, hfa⟩
          by_cases hveq : v = (wa a).1
          · exact hvnotM (Or.inr (Or.inr ⟨(delGraph H A₀).connectedComponentMk ⟨v, hvA0⟩, hcvD, Or.inr ⟨a, hfa, hveq⟩⟩))
          · have hpiv_eq : piv _ hcvD = wa a := (hpiv_spec _ hcvD).2.2 a hfa
            exact hvnotM (Or.inr (Or.inr ⟨(delGraph H A₀).connectedComponentMk ⟨v, hvA0⟩, hcvD,
              Or.inl ⟨⟨⟨v, hvA0⟩, by rw [ConnectedComponent.mem_supp_iff], rfl⟩,
                      fun h => hveq (h.trans (congrArg Subtype.val hpiv_eq))⟩⟩))
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv1notM : v₁ ∉ Mu.verts := (Finset.mem_filter.mp hv₁).2
          have hv2notM : v₂ ∉ Mu.verts := (Finset.mem_filter.mp hv₂).2
          have hv1D : inDstar v₁ := by by_contra h; exact hv1notM (Or.inl ⟨fun hA => hv1notM (Or.inr (Or.inl hA)), h⟩)
          have hv2D : inDstar v₂ := by by_contra h; exact hv2notM (Or.inl ⟨fun hA => hv2notM (Or.inr (Or.inl hA)), h⟩)
          rcases hv1D with ⟨hv1A0, hcv1D⟩
          rcases hv2D with ⟨hv2A0, hcv2D⟩
          have hv1_piv : v₁ = (piv _ hcv1D).1 := by
            by_contra hne
            exact hv1notM (Or.inr (Or.inr ⟨_, hcv1D, Or.inl ⟨⟨⟨v₁, hv1A0⟩, by rw [ConnectedComponent.mem_supp_iff], rfl⟩, hne⟩⟩))
          have hv2_piv : v₂ = (piv _ hcv2D).1 := by
            by_contra hne
            exact hv2notM (Or.inr (Or.inr ⟨_, hcv2D, Or.inl ⟨⟨⟨v₂, hv2A0⟩, by rw [ConnectedComponent.mem_supp_iff], rfl⟩, hne⟩⟩))
          have hceq : (delGraph H A₀).connectedComponentMk (⟨v₁, hv1A0⟩ : ↥((A₀ : Set V)ᶜ)) =
                      (delGraph H A₀).connectedComponentMk (⟨v₂, hv2A0⟩ : ↥((A₀ : Set V)ᶜ)) := heq
          rw [hv1_piv, hv2_piv]
          congr 1; congr 1
        · intro c hcFree
          have hcD : c ∈ Dstar0 := (Finset.mem_sdiff.mp hcFree).1
          have hcnotImg : c ∉ Finset.univ.image fHall := (Finset.mem_sdiff.mp hcFree).2
          let w := piv c hcD
          have hw_notM : w.1 ∉ Mu.verts := by
            rintro (hR | hAs | ⟨c', hc', hpm | ⟨a, hfa, hweq⟩⟩)
            · exact hD_notRest hcD ⟨w, (hpiv_spec c hcD).1, rfl⟩ hR
            · exact hD_notAstar ⟨w, (hpiv_spec c hcD).1, rfl⟩ hAs
            · have hcc' : c' = c := hD_unique_c hpm.1 ⟨w, (hpiv_spec c hcD).1, rfl⟩
              subst hcc'; exact hpm.2 rfl
            · have hfc : fHall a = c := hD_unique_c ⟨wa a, (hwa_spec a).1, hweq.symm⟩ ⟨w, (hpiv_spec c hcD).1, rfl⟩
              exact hcnotImg (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hfc⟩)
          refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ w.1, hw_notM⟩, ?_⟩
          have hw_supp := (hpiv_spec c hcD).1
          rwa [ConnectedComponent.mem_supp_iff] at hw_supp
      exact (congrArg Finset.card (by ext v; simp)).trans (hbij.trans hFree_card)
    have hu_notM : u.1 ∉ Mu.verts := by
      have hpiv0 : (piv c₀.1 c₀.2).1 = u.1 := by rw [(hpiv_spec c₀.1 c₀.2).2.1 rfl, hu₀_eq]
      rw [← hpiv0]
      rintro (hR | hAs | ⟨c', hc', hpm | ⟨a, hfa, hweq⟩⟩)
      · exact hD_notRest c₀.2 ⟨piv c₀.1 c₀.2, (hpiv_spec c₀.1 c₀.2).1, rfl⟩ hR
      · exact hD_notAstar ⟨piv c₀.1 c₀.2, (hpiv_spec c₀.1 c₀.2).1, rfl⟩ hAs
      · have hcc' : c' = c₀.1 := hD_unique_c hpm.1 ⟨piv c₀.1 c₀.2, (hpiv_spec c₀.1 c₀.2).1, rfl⟩
        subst hcc'; exact hpm.2 rfl
      · have hfc : fHall a = c₀.1 := hD_unique_c ⟨wa a, (hwa_spec a).1, hweq.symm⟩ ⟨piv c₀.1 c₀.2, (hpiv_spec c₀.1 c₀.2).1, rfl⟩
        exact (Finset.mem_erase.mp (hfHall_mem a).1).1 hfc
    refine ⟨Mu, hMu_match, hUnm_eq, hu_notM, ?_, ?_⟩
    · intro x y hxy
      have hmem_iff : ∀ z : V,
          (∃ hz : z ∉ (Astar : Set V), (⟨z, hz⟩ : ↥((Astar : Set V)ᶜ)) ∈ (embFun c₀).supp) ↔
          z ∈ Subtype.val '' c₀.1.supp := by
        intro z; rw [← hemb_supp c₀]
        exact ⟨fun ⟨hz, hzm⟩ => ⟨⟨z, hz⟩, hzm, rfl⟩, fun ⟨w, hwm, hwz⟩ => ⟨hwz ▸ w.2, hwz ▸ hwm⟩⟩
      rw [hmem_iff x, hmem_iff y]
      rcases hxy with ⟨hxR, hyR, _⟩ | ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c', hc', hx', hy', _⟩
      · exact ⟨fun h => absurd hxR (hD_notRest c₀.2 h), fun h => absurd hyR (hD_notRest c₀.2 h)⟩
      · exact ⟨fun h => absurd a.2 (hD_notAstar h),
               fun h => absurd (hD_unique_c ⟨wa a, (hwa_spec a).1, rfl⟩ h) (Finset.mem_erase.mp (hfHall_mem a).1).1⟩
      · exact ⟨fun h => absurd (hD_unique_c ⟨wa a, (hwa_spec a).1, rfl⟩ h) (Finset.mem_erase.mp (hfHall_mem a).1).1,
               fun h => absurd a.2 (hD_notAstar h)⟩
      · exact ⟨fun hx0 => (hD_unique_c hx'.1 hx0) ▸ hy'.1, fun hy0 => (hD_unique_c hy'.1 hy0) ▸ hx'.1⟩
    · intro x hx hxu
      have hx_in : x.1 ∈ Subtype.val '' c₀.1.supp := (hemb_supp c₀) ▸ ⟨x, hx, rfl⟩
      have hx_ne_piv : x.1 ≠ (piv c₀.1 c₀.2).1 := by
        rw [(hpiv_spec c₀.1 c₀.2).2.1 rfl, hu₀_eq]
        exact fun h => hxu (Subtype.ext h)
      exact Or.inr (Or.inr ⟨c₀.1, c₀.2, Or.inl ⟨hx_in, hx_ne_piv⟩⟩)
  · intro c' _ x hx y hxy
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    exact (ConnectedComponent.eq.mpr (show (delGraph H Astar).Adj x y from hxy).reachable).symm.trans hx
  · have hDstar0_ne : Dstar0.Nonempty := by rw [← Finset.card_pos, hDstar0_card]; omega
    rcases hDstar0_ne with ⟨c₀, hc₀⟩
    rcases hHall_miss c₀ hc₀ with ⟨f, hf_inj, hf_mem⟩
    refine ⟨fun a => ⟨embFun ⟨f a, (Finset.mem_erase.mp (hf_mem a).1).2⟩,
              Finset.mem_image.mpr ⟨⟨f a, (Finset.mem_erase.mp (hf_mem a).1).2⟩, Finset.mem_univ _, rfl⟩⟩, ?_, ?_⟩
    · intro a₁ a₂ heq
      have h1 : embFun ⟨f a₁, (Finset.mem_erase.mp (hf_mem a₁).1).2⟩ =
                embFun ⟨f a₂, (Finset.mem_erase.mp (hf_mem a₂).1).2⟩ := Subtype.mk.inj heq
      exact hf_inj (Subtype.mk.inj (hemb_inj h1))
    · intro a
      rcases (Finset.mem_filter.mp (hf_mem a).2).2 with ⟨w, hwf, hadj⟩
      rcases ((hemb_supp ⟨f a, (Finset.mem_erase.mp (hf_mem a).1).2⟩).symm ▸ ⟨w, hwf, rfl⟩ :
        w.1 ∈ Subtype.val '' (embFun ⟨f a, (Finset.mem_erase.mp (hf_mem a).1).2⟩).supp) with ⟨w', hw', hw'eq⟩
      exact ⟨w', hw', hw'eq.symm ▸ hadj⟩
  · intro c' hc' u hu
    rcases Finset.mem_image.mp hc' with ⟨c, _, rfl⟩
    rcases ((hemb_supp c) ▸ ⟨u, hu, rfl⟩ : u.1 ∈ Subtype.val '' c.1.supp) with ⟨u₀, hu₀, hu₀eq⟩
    have hset_eq : (Subtype.val '' (embFun c).supp) \ {u.1} = (Subtype.val '' c.1.supp) \ {u₀.1} := by
      rw [hemb_supp c, hu₀eq]
    rw [hset_eq]
    exact hfc c.1 (Set.mem_toFinset.mp (Finset.mem_sdiff.mp c.2).1) u₀ hu₀

end MatchingBarrier

end GallaiEdmonds

#print axioms GallaiEdmonds.hasPerfectMatching_joinComplete_iff
#print axioms GallaiEdmonds.oddComponents_le_of_matching
#print axioms GallaiEdmonds.exists_tutte_berge_barrier
#print axioms GallaiEdmonds.exists_gallai_barrier

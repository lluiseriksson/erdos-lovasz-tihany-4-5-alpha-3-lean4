import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TihanyRamsey
import TihanyBookColoring

/-!
# TihanyJoinSplit: Universal Tihany (2, 2), Tihany (2, 3), and Join-Splitting Theorems

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

This module proves universal (no independence-number restriction!) foundational theorems
for the Erdős–Lovász Tihany Conjecture (`JSP-000509` / Erdős #628):
1. `exists_split_of_not_colorable_add`: Every finite graph with `χ(G) ≥ a + b` admits a
   partition `V = S ⊔ (V \ S)` with `χ(G[S]) ≥ a` and `χ(G[V \ S]) ≥ b`.
2. `not_colorable_join` & `isSplittable_join`: For any join `G = G[A] + G[V \ A]`,
   chromatic numbers add (`χ(G) ≥ χ(G[A]) + χ(G[B])`) and splittings lift across joins.
3. `tihany_2_2`: Every triangle-free graph with `χ(G) ≥ 3` is `(2, 2)`-splittable.
4. `tihany_2_3`: Every `K₄`-free graph with `χ(G) ≥ 4` is `(2, 3)`-splittable
   (clean shortest-odd-walk Book proof, zero brute-force search).
5. `tihany_4_4_of_join_3_4` & `tihany_4_4_of_join_4_3`: Universal `(4, 4)`-splittability
   for joins with a triangle-free 3-chromatic side (and complementary `χ ≥ 4`) or a
   `K₄`-free 4-chromatic side (and complementary `χ ≥ 3`).

All proofs compile in Lean v4.31.0 + Mathlib v4.31.0 with zero `sorry`, zero
`native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TihanyJoinSplit

open SimpleGraph Finset TihanyRamsey TihanyBookColoring

variable {V : Type*}

section Basics

variable [Fintype V] [DecidableEq V]

/-- A subset `A ⊆ V` defines a graph join `G = G[A] + G[V \ A]` if every vertex in `A`
is adjacent to every vertex outside `A`. -/
def IsJoinCut (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∉ A, G.Adj u v

/-- Subadditivity of colorability under partition `V = S ⊔ (V \ S)`. -/
lemma colorable_add_of_partition {G : SimpleGraph V} (S : Finset V) {a b : ℕ}
    (hA : Nonempty ((G.induce (S : Set V)).Coloring (Fin a)))
    (hB : Nonempty ((G.induce ((Finset.univ \ S : Finset V) : Set V)).Coloring (Fin b))) :
    Nonempty (G.Coloring (Fin (a + b))) := by
  classical
  rcases hA with ⟨cA⟩
  rcases hB with ⟨cB⟩
  refine ⟨mkColoring (fun v =>
    if hv : v ∈ S then ⟨(cA ⟨v, hv⟩).val, by omega⟩
    else ⟨a + (cB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).val, by omega⟩) ?_⟩
  intro u v huv hcol
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [hu, hv, ↓reduceDIte] at hcol
    have hceq : cA ⟨u, hu⟩ = cA ⟨v, hv⟩ := Fin.ext (Fin.mk.inj hcol)
    have huvS : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    exact cA.valid huvS hceq
  · simp only [hu, hv, ↓reduceDIte] at hcol
    have hlt := (cA ⟨u, hu⟩).isLt
    have heq := Fin.mk.inj hcol
    omega
  · simp only [hu, hv, ↓reduceDIte] at hcol
    have hlt := (cA ⟨v, hv⟩).isLt
    have heq := Fin.mk.inj hcol
    omega
  · simp only [hu, hv, ↓reduceDIte] at hcol
    have heq : (cB ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).val =
               (cB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).val := by
      have := Fin.mk.inj hcol; omega
    have hceq : cB ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩ =
                cB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := Fin.ext heq
    have huvT : (G.induce ((Finset.univ \ S : Finset V) : Set V)).Adj
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := huv
    exact cB.valid huvT hceq

omit [Fintype V] in
/-- Deleting a vertex of degree `< k` from a subset `S` preserves `k`-colorability. -/
lemma colorable_insert_of_deg_lt {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} {k : ℕ}
    (_ : v ∈ S)
    (hdeg : ((S.erase v).filter (fun u => G.Adj v u)).card < k)
    (hcol : Nonempty ((G.induce ((S.erase v : Finset V) : Set V)).Coloring (Fin k))) :
    Nonempty ((G.induce (S : Set V)).Coloring (Fin k)) := by
  classical
  rcases hcol with ⟨c⟩
  set Nv : Finset ((S.erase v : Finset V) : Set V) :=
    Finset.univ.filter (fun u => G.Adj v u.1)
  have hNv_card : Nv.card = ((S.erase v).filter (fun u => G.Adj v u)).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
      exact ⟨⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have himg_lt : (Nv.image (fun u => c u)).card < (Finset.univ : Finset (Fin k)).card := by
    have h1 : (Nv.image (fun u => c u)).card ≤ Nv.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : ((Finset.univ : Finset (Fin k)) \ Nv.image (fun u => c u)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  rcases hne with ⟨j, hj⟩
  have hj_not : j ∉ Nv.image (fun u => c u) := (Finset.mem_sdiff.mp hj).2
  refine ⟨mkColoring (fun u =>
    if hu : u.1 = v then j
    else c ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩) ?_⟩
  intro x y hxy hceq
  by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
  · have hxy' : G.Adj x.1 y.1 := hxy
    rw [hx, hy] at hxy'
    exact G.loopless.irrefl v hxy'
  · simp only [hx, hy, ↓reduceDIte] at hceq
    have hvy : G.Adj v y.1 := hx ▸ hxy
    exact hj_not (Finset.mem_image.mpr
      ⟨⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩, hceq.symm⟩)
  · simp only [hx, hy, ↓reduceDIte] at hceq
    have hvx : G.Adj v x.1 := G.symm.symm _ _ (hy ▸ hxy)
    exact hj_not (Finset.mem_image.mpr
      ⟨⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩, hceq⟩)
  · simp only [hx, hy, ↓reduceDIte] at hceq
    have hxy' : (G.induce ((S.erase v : Finset V) : Set V)).Adj
        ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := hxy
    exact c.valid hxy' hceq

/-- Any graph with `¬ Colorable G k` contains a minimal induced subgraph `S` that is
not `k`-colorable; every vertex of `S` has degree `≥ k` inside `S`. -/
lemma exists_minimal_not_colorable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hno : ¬ Nonempty (G.Coloring (Fin k))) :
    ∃ S : Finset V,
      ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin k)) ∧
      (∀ v ∈ S, Nonempty ((G.induce ((S.erase v : Finset V) : Set V)).Coloring (Fin k))) ∧
      (∀ v ∈ S, k ≤ ((S.erase v).filter (fun u => G.Adj v u)).card) := by
  classical
  let P : Finset V → Prop := fun S => ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin k))
  have hex : ∃ S : Finset V, P S := by
    refine ⟨Finset.univ, fun ⟨c⟩ => hno ⟨mkColoring (fun v => c ⟨v, Finset.mem_univ v⟩) ?_⟩⟩
    intro u v huv hcol
    exact c.valid (v := ⟨u, Finset.mem_univ u⟩) (w := ⟨v, Finset.mem_univ v⟩) huv hcol
  -- Pick a subset S of minimum cardinality satisfying P S.
  let n₀ := Nat.find (show ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ P S from
    let ⟨S, hS⟩ := hex; ⟨S.card, S, rfl, hS⟩)
  rcases Nat.find_spec (show ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ P S from
    let ⟨S, hS⟩ := hex; ⟨S.card, S, rfl, hS⟩) with ⟨S, hScard, hPS⟩
  have hmin : ∀ v ∈ S, Nonempty ((G.induce ((S.erase v : Finset V) : Set V)).Coloring (Fin k)) := by
    intro v hv
    by_contra hno'
    have hlt : (S.erase v).card < n₀ := by
      rw [Finset.card_erase_of_mem hv, hScard]
      have : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    exact Nat.find_min (show ∃ n : ℕ, ∃ T : Finset V, T.card = n ∧ P T from
      let ⟨T, hT⟩ := hex; ⟨T.card, T, rfl, hT⟩) hlt ⟨S.erase v, rfl, hno'⟩
  refine ⟨S, hPS, hmin, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hPS (colorable_insert_of_deg_lt hv hlt (hmin v hv))

/-- **Theorem 1 (Chromatic Splitting):** Every graph with `χ(G) ≥ a + b` (`a, b ≥ 1`, i.e.,
not `(a + b - 1)`-colorable) splits into `S ⊔ (V \ S)` with `χ(G[S]) ≥ a` and `χ(G[V \ S]) ≥ b`. -/
theorem exists_split_of_not_colorable_add {G : SimpleGraph V} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hno : ¬ Nonempty (G.Coloring (Fin (a + b - 1)))) :
    ∃ S : Finset V,
      ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin (a - 1))) ∧
      ¬ Nonempty ((G.induce ((Finset.univ \ S : Finset V) : Set V)).Coloring (Fin (b - 1))) := by
  classical
  have hno_a : ¬ Nonempty (G.Coloring (Fin (a - 1))) := fun hc =>
    hno (colorable_mono (by omega) hc)
  rcases exists_minimal_not_colorable hno_a with ⟨S, hS_no, hS_min, _⟩
  -- Since a ≥ 1 and S is not (a-1)-colorable, S is nonempty.
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hS_no
    refine ⟨mkColoring (fun u => False.elim (by simpa [hemp] using u.2)) ?_⟩
    intro u; exact False.elim (by simpa [hemp] using u.2)
  rcases hS_ne with ⟨v, hvS⟩
  -- Removing v leaves an (a-1)-colorable graph, so S itself is a-colorable!
  have hS_col : Nonempty ((G.induce (S : Set V)).Coloring (Fin a)) := by
    rcases hS_min v hvS with ⟨c⟩
    refine ⟨mkColoring (fun u =>
      if hu : u.1 = v then ⟨a - 1, by omega⟩
      else ⟨(c ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).val, by omega⟩) ?_⟩
    intro x y hxy hceq
    by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
    · have hxy' : G.Adj x.1 y.1 := hxy
      rw [hx, hy] at hxy'; exact G.loopless.irrefl v hxy'
    · simp only [hx, hy, ↓reduceDIte] at hceq
      have hlt := (c ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).isLt
      have heq := Fin.mk.inj hceq; omega
    · simp only [hx, hy, ↓reduceDIte] at hceq
      have hlt := (c ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).isLt
      have heq := Fin.mk.inj hceq; omega
    · simp only [hx, hy, ↓reduceDIte] at hceq
      have hxy' : (G.induce ((S.erase v : Finset V) : Set V)).Adj
          ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := hxy
      exact c.valid hxy' (Fin.ext (Fin.mk.inj hceq))
  refine ⟨S, hS_no, fun hB_col => hno ?_⟩
  have hcomb := colorable_add_of_partition S hS_col hB_col
  exact colorable_mono (by omega) hcomb

/-- **Theorem 2 (Join Chromatic Additivity):** If `G = G[A] + G[V \ A]` is a join with
`χ(G[A]) ≥ c₁` and `χ(G[V \ A]) ≥ c₂` (`c₁, c₂ ≥ 1`), then `χ(G) ≥ c₁ + c₂`. -/
theorem not_colorable_join {G : SimpleGraph V} {A : Finset V} {c₁ c₂ : ℕ}
    (hjoin : IsJoinCut G A) (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂)
    (hA : ¬ Nonempty ((G.induce (A : Set V)).Coloring (Fin (c₁ - 1))))
    (hB : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin (c₂ - 1)))) :
    ¬ Nonempty (G.Coloring (Fin (c₁ + c₂ - 1))) := by
  classical
  rintro ⟨c⟩
  set B : Finset V := Finset.univ \ A
  set CA : Finset (Fin (c₁ + c₂ - 1)) := A.image (fun v => c v)
  set CB : Finset (Fin (c₁ + c₂ - 1)) := B.image (fun v => c v)
  have hdisj : Disjoint CA CB := by
    rw [Finset.disjoint_left]
    intro col hcolA hcolB
    rcases Finset.mem_image.mp hcolA with ⟨u, huA, rfl⟩
    rcases Finset.mem_image.mp hcolB with ⟨v, hvB, hcv⟩
    have hvnotA : v ∉ A := (Finset.mem_sdiff.mp hvB).2
    exact c.valid (hjoin u huA v hvnotA) hcv.symm
  have hsum_le : CA.card + CB.card ≤ c₁ + c₂ - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have := Finset.card_le_univ (CA ∪ CB)
    simpa [Fintype.card_fin] using this
  -- Helper: if `S.image c` has card ≤ m, then `G[S]` is `m`-colorable!
  have hrecolor : ∀ (S : Finset V) (m : ℕ), (S.image (fun v => c v)).card ≤ m →
      Nonempty ((G.induce (S : Set V)).Coloring (Fin m)) := by
    intro S m hm
    set CS := S.image (fun v => c v)
    let e : (CS : Set (Fin (c₁ + c₂ - 1))) ≃ Fin CS.card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨mkColoring (fun u =>
      ⟨(e ⟨c u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩).val, by
        have := (e ⟨c u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩).isLt; omega⟩) ?_⟩
    intro x y hxy hceq
    have heq1 : e ⟨c x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩ =
                e ⟨c y.1, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩ := Fin.ext (Fin.mk.inj hceq)
    have heq2 : c x.1 = c y.1 := congrArg Subtype.val (e.injective heq1)
    exact c.valid hxy heq2
  by_cases h1 : CA.card ≤ c₁ - 1
  · exact hA (hrecolor A (c₁ - 1) h1)
  · have h2 : CB.card ≤ c₂ - 1 := by omega
    exact hB (hrecolor B (c₂ - 1) h2)

omit [Fintype V] [DecidableEq V] in
/-- Monotonicity of non-colorability under subset inclusion `S ⊆ T`. -/
lemma not_colorable_induce_mono {G : SimpleGraph V} {S T : Finset V} {k : ℕ}
    (hsub : S ⊆ T)
    (hS : ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin k))) :
    ¬ Nonempty ((G.induce (T : Set V)).Coloring (Fin k)) := by
  rintro ⟨c⟩
  apply hS
  refine ⟨mkColoring (fun u => c ⟨u.1, hsub u.2⟩) ?_⟩
  intro x y hxy hcol
  exact c.valid (v := ⟨x.1, hsub x.2⟩) (w := ⟨y.1, hsub y.2⟩) hxy hcol

omit [Fintype V] [DecidableEq V] in
/-- Helper: inducing `G[A]` further to a subset `A₁ ⊆ A` agrees with `G.induce A₁`. -/
lemma not_colorable_induce_of_subinduce {G : SimpleGraph V} {A : Finset V}
    {S : Finset (A : Set V)} {k : ℕ}
    (hS : ¬ Nonempty (((G.induce (A : Set V)).induce (S : Set (A : Set V))).Coloring (Fin k))) :
    ¬ Nonempty ((G.induce ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Coloring (Fin k)) := by
  rintro ⟨c⟩
  apply hS
  refine ⟨mkColoring (fun u =>
    c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
  intro x y hxy hcol
  exact c.valid (v := ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
    (w := ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩) hxy hcol

/-- **Theorem 3 (Join Lifting of Splittings):** If `G = G[A] + G[V \ A]` is a join,
`G[A]` is `(s₁, t₁)`-splittable (`s₁, t₁ ≥ 1`), and `χ(G[V \ A]) ≥ s₂ + t₂` (`s₂, t₂ ≥ 1`),
then `G` is `(s₁ + s₂, t₁ + t₂)`-splittable! -/
theorem isSplittable_join {G : SimpleGraph V} {A : Finset V} {s₁ t₁ s₂ t₂ : ℕ}
    (hjoin : IsJoinCut G A) (hs1 : 1 ≤ s₁) (ht1 : 1 ≤ t₁) (hs2 : 1 ≤ s₂) (ht2 : 1 ≤ t₂)
    (hA_split : IsSplittable (G.induce (A : Set V)) s₁ t₁)
    (hB_chi : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin (s₂ + t₂ - 1)))) :
    IsSplittable G (s₁ + s₂) (t₁ + t₂) := by
  classical
  set B : Finset V := Finset.univ \ A
  rcases hA_split with ⟨A₁', A₂', hAdisj', hA1', hA2'⟩
  rcases exists_split_of_not_colorable_add hs2 ht2 hB_chi with ⟨B₁', hB1', hB2'⟩
  set B₂' : Finset (B : Set V) := Finset.univ \ B₁'
  -- Map the 4 pieces back to V!
  let embA : (A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let embB : (B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set A₁ : Finset V := A₁'.map embA
  set A₂ : Finset V := A₂'.map embA
  set B₁ : Finset V := B₁'.map embB
  set B₂ : Finset V := B₂'.map embB
  have hA1_sub : A₁ ⊆ A := by
    intro v hv; rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hA2_sub : A₂ ⊆ A := by
    intro v hv; rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB1_sub : B₁ ⊆ B := by
    intro v hv; rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB2_sub : B₂ ⊆ B := by
    intro v hv; rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hA1A2_disj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨u₂, hu₂, heq⟩
    have : u₁ = u₂ := Subtype.ext heq.symm
    exact Finset.disjoint_left.mp hAdisj' hu₁ (this ▸ hu₂)
  have hB1B2_disj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨u₂, hu₂, heq⟩
    have : u₁ = u₂ := Subtype.ext heq.symm
    exact (Finset.mem_sdiff.mp (this ▸ hu₂)).2 hu₁
  -- Helper: join of X ⊆ A and Y ⊆ B has χ(X ∪ Y) ≥ c₁ + c₂!
  have hjoin_union : ∀ (X Y : Finset V) (c₁ c₂ : ℕ),
      X ⊆ A → Y ⊆ B → 1 ≤ c₁ → 1 ≤ c₂ →
      ¬ Nonempty ((G.induce (X : Set V)).Coloring (Fin (c₁ - 1))) →
      ¬ Nonempty ((G.induce (Y : Set V)).Coloring (Fin (c₂ - 1))) →
      ¬ Nonempty ((G.induce ((X ∪ Y : Finset V) : Set V)).Coloring (Fin (c₁ + c₂ - 1))) := by
    intro X Y c₁ c₂ hXA hYB hc1 hc2 hXno hYno
    set U : Finset V := X ∪ Y
    set X' : Finset (U : Set V) := Finset.univ.filter (fun u => u.1 ∈ X)
    have hcut : IsJoinCut (G.induce (U : Set V)) X' := by
      intro u hu v hv
      have huX : u.1 ∈ X := (Finset.mem_filter.mp hu).2
      have hvnotX : v.1 ∉ X := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      have hvY : v.1 ∈ Y := by
        rcases Finset.mem_union.mp v.2 with h | h
        · exact absurd h hvnotX
        · exact h
      have hvnotA : v.1 ∉ A := (Finset.mem_sdiff.mp (hYB hvY)).2
      exact hjoin u.1 (hXA huX) v.1 hvnotA
    have hX'_no : ¬ Nonempty (((G.induce (U : Set V)).induce (X' : Set (U : Set V))).Coloring (Fin (c₁ - 1))) := by
      rintro ⟨c⟩
      apply hXno
      refine ⟨mkColoring (fun u =>
        c ⟨⟨u.1, Finset.mem_union_left Y u.2⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩) ?_⟩
      intro x y hxy hcol
      exact c.valid (v := ⟨⟨x.1, Finset.mem_union_left Y x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩)
        (w := ⟨⟨y.1, Finset.mem_union_left Y y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩) hxy hcol
    have hY'_no : ¬ Nonempty (((G.induce (U : Set V)).induce ((Finset.univ \ X' : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (c₂ - 1))) := by
      rintro ⟨c⟩
      apply hYno
      have hXY_disj : Disjoint X Y := Disjoint.mono hXA hYB hAB_disj
      refine ⟨mkColoring (fun u =>
        c ⟨⟨u.1, Finset.mem_union_right X u.2⟩,
           Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
             Finset.disjoint_left.mp hXY_disj (Finset.mem_filter.mp h).2 u.2⟩⟩) ?_⟩
      intro x y hxy hcol
      exact c.valid
        (v := ⟨⟨x.1, Finset.mem_union_right X x.2⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
                 Finset.disjoint_left.mp hXY_disj (Finset.mem_filter.mp h).2 x.2⟩⟩)
        (w := ⟨⟨y.1, Finset.mem_union_right X y.2⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
                 Finset.disjoint_left.mp hXY_disj (Finset.mem_filter.mp h).2 y.2⟩⟩)
        hxy hcol
    exact not_colorable_join hcut hc1 hc2 hX'_no hY'_no
  refine ⟨A₁ ∪ B₁, A₂ ∪ B₂, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hA1A2_disj, Disjoint.mono hA1_sub hB2_sub hAB_disj⟩,
           ⟨(Disjoint.mono hA2_sub hB1_sub hAB_disj).symm, hB1B2_disj⟩⟩
  · exact hjoin_union A₁ B₁ s₁ s₂ hA1_sub hB1_sub hs1 hs2
      (not_colorable_induce_of_subinduce hA1')
      (not_colorable_induce_of_subinduce hB1')
  · exact hjoin_union A₂ B₂ t₁ t₂ hA2_sub hB2_sub ht1 ht2
      (not_colorable_induce_of_subinduce hA2')
      (not_colorable_induce_of_subinduce hB2')

end Basics

section TihanySmall

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Helper: an edge `{u, v}` is not 1-colorable (`χ ≥ 2`). -/
lemma not_one_colorable_pair {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    ¬ Nonempty ((G.induce (({u, v} : Finset V) : Set V)).Coloring (Fin 1)) := by
  rintro ⟨c⟩
  have h1 : c ⟨u, by simp⟩ = c ⟨v, by simp⟩ := Subsingleton.elim _ _
  exact c.valid (v := ⟨u, by simp⟩) (w := ⟨v, by simp⟩) huv h1

/-- **Theorem 4 (Universal Tihany `(2, 2)` — 15-line Book Proof):**
Every triangle-free graph with `χ(G) ≥ 3` (not 2-colorable) is `(2, 2)`-splittable
(contains two vertex-disjoint edges). -/
theorem tihany_2_2 {G : SimpleGraph V}
    (hnoK3 : ¬ HasClique G 3) (hchi3 : ¬ Nonempty (G.Coloring (Fin 2))) :
    IsSplittable G 2 2 := by
  classical
  rcases exists_minimal_not_colorable hchi3 with ⟨S, hS_no, _, hS_deg⟩
  -- G[S] is not 1-colorable, so it contains an edge u ~ v in S!
  have hedge : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
    by_contra hno
    push Not at hno
    apply hS_no
    refine ⟨mkColoring (fun _ => ⟨0, by decide⟩) ?_⟩
    intro x y hxy _
    exact hno x.1 x.2 y.1 y.2 hxy
  rcases hedge with ⟨u, huS, v, hvS, huv⟩
  -- deg_S(u) ≥ 2 -> ∃ w ∈ S \ {u, v} with u ~ w!
  have hu2 : 2 ≤ ((S.erase u).filter (fun x => G.Adj u x)).card := hS_deg u huS
  have hv_in : v ∈ (S.erase u).filter (fun x => G.Adj u x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hvS⟩, huv⟩
  have hrem_u : (((S.erase u).filter (fun x => G.Adj u x)).erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv_in]; omega
  rcases hrem_u with ⟨w, hw⟩
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hw_filt := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
  have hwu : w ≠ u := (Finset.mem_erase.mp hw_filt.1).1
  have hwS : w ∈ S := (Finset.mem_erase.mp hw_filt.1).2
  have huw : G.Adj u w := hw_filt.2
  -- deg_S(w) ≥ 2 -> ∃ z ∈ S \ {w, u} with w ~ z!
  have hw2 : 2 ≤ ((S.erase w).filter (fun x => G.Adj w x)).card := hS_deg w hwS
  have hu_in_w : u ∈ (S.erase w).filter (fun x => G.Adj w x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu.symm, huS⟩, G.symm.symm _ _ huw⟩
  have hrem_w : (((S.erase w).filter (fun x => G.Adj w x)).erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu_in_w]; omega
  rcases hrem_w with ⟨z, hz⟩
  have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
  have hz_filt := Finset.mem_filter.mp (Finset.mem_erase.mp hz).2
  have hzw : z ≠ w := (Finset.mem_erase.mp hz_filt.1).1
  have hwz : G.Adj w z := hz_filt.2
  -- Since G is triangle-free, z ≠ v (else {u, v, w} is a triangle)!
  have hzv : z ≠ v := by
    intro h_eq
    rw [h_eq] at hwz
    exact hnoK3 (hasClique3_of_triple huv huw (G.symm.symm _ _ hwz))
  refine ⟨{u, v}, {w, z}, ?_, not_one_colorable_pair huv, not_one_colorable_pair hwz⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
  · exact hwu h.symm
  · exact hzu h.symm
  · exact hwv h.symm
  · exact hzv h.symm

/-- Helper: splitting a walk at an index `i ≤ p.length` into prefix of length `i` and
suffix of length `p.length - i`. -/
private lemma walk_split_at {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (i : ℕ) (hi : i ≤ p.length) :
    ∃ (x : W) (p₁ : H.Walk u x) (p₂ : H.Walk x v),
      x = p.getVert i ∧ p₁.length = i ∧ p₂.length = p.length - i ∧
      (∀ z ∈ p₁.support, z ∈ p.support) ∧ (∀ z ∈ p₂.support, z ∈ p.support) := by
  induction p generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact ⟨_, .nil, .nil, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩
  | @cons a b c hab q ih =>
    cases i with
    | zero =>
      exact ⟨a, .nil, .cons hab q, rfl, rfl, by simp,
        fun z hz => by simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp,
        fun _ h => h⟩
    | succ j =>
      simp only [Walk.length_cons] at hi
      rcases ih j (by omega) with ⟨x, q₁, q₂, hx, hl1, hl2, hsup1, hsup2⟩
      refine ⟨x, .cons hab q₁, q₂, by simp [hx], by simp [hl1], by simp only [Walk.length_cons, hl2]; omega, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hsup1 z hz')
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons]
        exact Or.inr (hsup2 z hz)

/-- Helper: extracting the subwalk between two indices `i ≤ j ≤ p.length`. -/
private lemma walk_subwalk {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : H.Walk (p.getVert i) (p.getVert j), q.length = j - i := by
  induction p generalizing i j with
  | nil =>
    have hi0 : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0
    exact ⟨.nil, rfl⟩
  | @cons a b c hab p' ih =>
    cases i with
    | zero =>
      rcases walk_split_at (.cons hab p') j hj with ⟨x, p₁, _, hx, hl1, _, _, _⟩
      exact ⟨p₁.copy rfl hx, by simpa using hl1⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [Walk.length_cons] at hj
        rcases ih (by omega : i' ≤ j') (by omega : j' ≤ p'.length) with ⟨q, hq⟩
        exact ⟨q, by simpa using hq⟩

/-- **Theorem 5 (Universal Tihany `(2, 3)` — Shortest-Odd-Walk Book Proof):**
Every `K₄`-free graph with `χ(G) ≥ 4` (not 3-colorable) is `(2, 3)`-splittable
(contains an edge whose deletion leaves a non-2-colorable subgraph). -/
theorem tihany_2_3 {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hchi4 : ¬ Nonempty (G.Coloring (Fin 3))) :
    IsSplittable G 2 3 := by
  classical
  rcases exists_minimal_not_colorable hchi4 with ⟨S, hS_no3, _, hS_deg⟩
  set H : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hH_no2 : ¬ H.Colorable 2 := fun h2 => hS_no3 (colorable_mono (by omega) h2)
  have hex_odd : ∃ L : ℕ, ∃ (u : (S : Set V)) (w : H.Walk u u), Odd w.length ∧ w.length = L := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hH_no2
    push Not at hH_no2
    rcases hH_no2 with ⟨u, w, hne⟩
    exact ⟨w.length, u, w, Nat.not_even_iff_odd.mp hne, rfl⟩
  let L := Nat.find hex_odd
  rcases Nat.find_spec hex_odd with ⟨u₀, w₀, hL_odd, hw0_len⟩
  have hL_min : ∀ (u : (S : Set V)) (w : H.Walk u u), Odd w.length → L ≤ w.length := fun u w ho =>
    Nat.find_min' hex_odd ⟨u, w, ho, rfl⟩
  -- L ≥ 3 (length 0 is even, length 1 is impossible by looplessness).
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hL_eq1 : L = 1 := by
      rcases hL_odd with ⟨k, hk⟩
      omega
    have hw1 : w₀.length = 1 := hw0_len.trans hL_eq1
    cases w₀ with
    | nil => simp at hw1
    | @cons _ b _ hab p' =>
      simp only [Walk.length_cons] at hw1
      have hp0 : p'.length = 0 := by omega
      cases p' with
      | nil => exact H.loopless.irrefl _ hab
      | cons _ _ => simp at hp0
  -- Vertices on w₀ as a Finset of S (and lifted to V).
  set C : Finset (S : Set V) := w₀.support.toFinset
  -- Helper: w₀.getVert i = w₀.getVert j for 0 ≤ i < j < L is IMPOSSIBLE (minimality of L)!
  have hgetVert_inj : ∀ {i j : ℕ}, i < j → j < L → w₀.getVert i ≠ w₀.getVert j := by
    intro i j hij hjL heq
    rcases walk_split_at w₀ i (by omega) with ⟨xi, p₁, _, hxi, hl1, _, _, _⟩
    rcases walk_split_at w₀ j (by omega) with ⟨xj, _, p₃, hxj, _, hl3, _, _⟩
    rcases walk_subwalk w₀ (by omega : i ≤ j) (by omega : j ≤ w₀.length) with ⟨q, hq⟩
    -- Closed walk 1: q (from xi to xj = xi), length j - i (positive, < L)
    -- Closed walk 2: p₁.append p₃ (from u₀ to xi = xj to u₀), length i + (L - j) (positive, < L)
    have heq' : xi = xj := by rw [hxi, hxj]; exact heq
    have hq_loop : ∃ wq : H.Walk (w₀.getVert i) (w₀.getVert i), wq.length = j - i :=
      ⟨q.copy rfl heq.symm, by simpa using hq⟩
    have hout_loop : ∃ wo : H.Walk u₀ u₀, wo.length = i + (L - j) := by
      refine ⟨(p₁.copy rfl heq').append p₃, ?_⟩
      rw [Walk.length_append, Walk.length_copy, hl1, hl3, hw0_len]
    by_cases hodd1 : Odd (j - i)
    · rcases hq_loop with ⟨wq, hwq⟩
      have := hL_min _ wq (hwq ▸ hodd1); omega
    · have heven1 : Even (j - i) := Nat.not_odd_iff_even.mp hodd1
      have hodd2 : Odd (i + (L - j)) := by
        rcases hL_odd with ⟨k, hk⟩
        rcases heven1 with ⟨m, hm⟩
        refine ⟨k - m, ?_⟩; omega
      rcases hout_loop with ⟨wo, hwo⟩
      have := hL_min _ wo (hwo ▸ hodd2); omega
  -- Helper: for L ≥ 5, w₀ has NO chords (only consecutive indices mod L can be adjacent)!
  have hchordless : 5 ≤ L → ∀ {i j : ℕ}, i < j → j < L →
      H.Adj (w₀.getVert i) (w₀.getVert j) → (j = i + 1) ∨ (i = 0 ∧ j = L - 1) := by
    intro hL5 i j hij hjL hadj
    by_contra hnot
    push Not at hnot
    have hji_ge2 : 2 ≤ j - i := by omega
    have hout_ge2 : 2 ≤ i + (L - j) := by omega
    rcases walk_subwalk w₀ (by omega : i ≤ j) (by omega : j ≤ w₀.length) with ⟨q, hq⟩
    rcases walk_split_at w₀ i (by omega) with ⟨xi, p₁, _, hxi, hl1, _, _, _⟩
    rcases walk_split_at w₀ j (by omega) with ⟨xj, _, p₃, hxj, _, hl3, _, _⟩
    -- Arc 1 + chord has length (j - i) + 1; Arc 2 + chord has length i + (L - j) + 1.
    -- Their sum is L + 2 (odd), so one of them is odd and strictly < L!
    by_cases hodd_arc1 : Odd ((j - i) + 1)
    · let cyc1 : H.Walk (w₀.getVert i) (w₀.getVert i) :=
        q.concat (H.symm.symm _ _ hadj)
      have hlen1 : cyc1.length = (j - i) + 1 := by rw [Walk.length_concat, hq]
      have := hL_min _ cyc1 (hlen1 ▸ hodd_arc1); omega
    · have heven1 : Even ((j - i) + 1) := Nat.not_odd_iff_even.mp hodd_arc1
      have hodd_arc2 : Odd (i + (L - j) + 1) := by
        rcases hL_odd with ⟨k, hk⟩
        rcases heven1 with ⟨m, hm⟩
        refine ⟨k + 1 - m, ?_⟩; omega
      have hadj' : H.Adj xi xj := by rw [hxi, hxj]; exact hadj
      let cyc2 : H.Walk u₀ u₀ := (p₁.concat hadj').append p₃
      have hlen2 : cyc2.length = i + (L - j) + 1 := by
        rw [Walk.length_append, Walk.length_concat, hl1, hl3, hw0_len]
        dsimp only [L]; omega
      have := hL_min _ cyc2 (hlen2 ▸ hodd_arc2); omega
  -- Every vertex in C is w₀.getVert i for some i < L!
  have hC_idx : ∀ v ∈ C, ∃ i < L, w₀.getVert i = v := by
    intro v hv
    have hv_sup : v ∈ w₀.support := List.mem_toFinset.mp hv
    rcases Walk.mem_support_iff_exists_getVert.mp hv_sup with ⟨i, hgi, hi_le⟩
    by_cases hilt : i < L
    · exact ⟨i, hilt, hgi⟩
    · have hi_eq : i = w₀.length := by omega
      refine ⟨0, by omega, ?_⟩
      rw [Walk.getVert_zero, ← hgi, hi_eq, Walk.getVert_length]
  -- Claim 1: H[C] is 3-colorable (so S \ C is nonempty!).
  have hC_col3 : Nonempty ((H.induce (C : Set (S : Set V))).Coloring (Fin 3)) := by
    by_cases hL3 : L = 3
    · apply colorable_of_card_le
      rw [card_coe_set]
      have hsub : C ⊆ (Finset.range L).image (fun i => w₀.getVert i) := by
        intro v hv
        rcases hC_idx v hv with ⟨i, hi, rfl⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      have h1 := Finset.card_le_card hsub
      have h2 : ((Finset.range L).image (fun i => w₀.getVert i)).card ≤ L :=
        Finset.card_image_le.trans (by simp)
      omega
    · have hL5 : 5 ≤ L := by
        rcases hL_odd with ⟨k, hk⟩; omega
      -- Explicit 3-coloring: idx 0 ↦ 0, odd idx ↦ 1, positive even idx ↦ 2!
      let idx : ↥(C : Set (S : Set V)) → ℕ := fun v => Classical.choose (hC_idx v.1 v.2)
      have hidx_lt : ∀ v : ↥(C : Set (S : Set V)), idx v < L := fun v =>
        (Classical.choose_spec (hC_idx v.1 v.2)).1
      have hidx_eq : ∀ v : ↥(C : Set (S : Set V)), w₀.getVert (idx v) = v.1 := fun v =>
        (Classical.choose_spec (hC_idx v.1 v.2)).2
      refine ⟨mkColoring (fun v =>
        if idx v = 0 then ⟨0, by decide⟩
        else if idx v % 2 = 1 then ⟨1, by decide⟩
        else ⟨2, by decide⟩) ?_⟩
      intro x y hxy hcol
      have hxy_adj : H.Adj (w₀.getVert (idx x)) (w₀.getVert (idx y)) := by
        rw [hidx_eq x, hidx_eq y]; exact hxy
      have hne : idx x ≠ idx y := fun h => H.loopless.irrefl _ (h ▸ hxy_adj)
      have hcases : (idx y = idx x + 1 ∨ (idx x = 0 ∧ idx y = L - 1)) ∨
                    (idx x = idx y + 1 ∨ (idx y = 0 ∧ idx x = L - 1)) := by
        by_cases hlt : idx x < idx y
        · exact Or.inl (hchordless hL5 hlt (hidx_lt y) hxy_adj)
        · exact Or.inr (hchordless hL5 (by omega) (hidx_lt x) (H.symm.symm _ _ hxy_adj))
      rcases hcases with (h | ⟨hx0, hyL⟩) | (h | ⟨hy0, hxL⟩)
      · split_ifs at hcol <;> have heq := Fin.mk.inj hcol <;> omega
      · split_ifs at hcol <;> have heq := Fin.mk.inj hcol <;> omega
      · split_ifs at hcol <;> have heq := Fin.mk.inj hcol <;> omega
      · split_ifs at hcol <;> have heq := Fin.mk.inj hcol <;> omega
  -- Therefore S \ C is nonempty!
  have hrem_ne : (Finset.univ \ C : Finset (S : Set V)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    rcases hC_col3 with ⟨c⟩
    apply hS_no3
    refine ⟨mkColoring (fun u => c ⟨u, hemp (Finset.mem_univ u)⟩) ?_⟩
    intro x y hxy hcol
    exact c.valid (v := ⟨x, hemp (Finset.mem_univ x)⟩) (w := ⟨y, hemp (Finset.mem_univ y)⟩) hxy hcol
  rcases hrem_ne with ⟨x, hx_sdiff⟩
  have hx_notC : x ∉ C := (Finset.mem_sdiff.mp hx_sdiff).2
  -- Claim 2: x has AT MOST 2 neighbors in C!
  have hx_C_le2 : (C.filter (fun v => H.Adj x v)).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    rcases Finset.exists_subset_card_eq (by omega : 3 ≤ (C.filter (fun v => H.Adj x v)).card) with
      ⟨T, hTsub, hTcard⟩
    rcases Finset.card_eq_three.mp hTcard with ⟨v₁, v₂, v₃, h12, h13, h23, hTeq⟩
    have hv1 : v₁ ∈ C ∧ H.Adj x v₁ := Finset.mem_filter.mp (hTsub (by rw [hTeq]; simp))
    have hv2 : v₂ ∈ C ∧ H.Adj x v₂ := Finset.mem_filter.mp (hTsub (by rw [hTeq]; simp))
    have hv3 : v₃ ∈ C ∧ H.Adj x v₃ := Finset.mem_filter.mp (hTsub (by rw [hTeq]; simp))
    rcases hC_idx v₁ hv1.1 with ⟨i₁, hi₁, hgi₁⟩
    rcases hC_idx v₂ hv2.1 with ⟨i₂, hi₂, hgi₂⟩
    rcases hC_idx v₃ hv3.1 with ⟨i₃, hi₃, hgi₃⟩
    have hi12 : i₁ ≠ i₂ := fun h => h12 (by rw [← hgi₁, ← hgi₂, h])
    have hi13 : i₁ ≠ i₃ := fun h => h13 (by rw [← hgi₁, ← hgi₃, h])
    have hi23 : i₂ ≠ i₃ := fun h => h23 (by rw [← hgi₂, ← hgi₃, h])
    -- Helper: given sorted indices a < b < c < L all adjacent to x, derive contradiction!
    have hsorted : ∀ {a b c : ℕ}, a < b → b < c → c < L →
        H.Adj x (w₀.getVert a) → H.Adj x (w₀.getVert b) → H.Adj x (w₀.getVert c) → False := by
      intro a b c hab hbc hcL hxa hxb hxc
      by_cases hL3 : L = 3
      · -- a = 0, b = 1, c = 2: w₀ is a triangle {v_0, v_1, v_2}, so {x, v_0, v_1, v_2} is K₄!
        have ha0 : a = 0 := by omega
        have hb1 : b = 1 := by omega
        have hc2 : c = 2 := by omega
        subst ha0; subst hb1; subst hc2
        have h01 : H.Adj (w₀.getVert 0) (w₀.getVert 1) := w₀.adj_getVert_succ (by omega)
        have h12' : H.Adj (w₀.getVert 1) (w₀.getVert 2) := w₀.adj_getVert_succ (by omega)
        have h20 : H.Adj (w₀.getVert 2) (w₀.getVert 0) := by
          have h23' : H.Adj (w₀.getVert 2) (w₀.getVert 3) := w₀.adj_getVert_succ (by omega)
          have h3eq : w₀.getVert 3 = w₀.getVert 0 := by
            have : (3 : ℕ) = w₀.length := by omega
            rw [this, Walk.getVert_length, Walk.getVert_zero]
          exact h3eq ▸ h23'
        exact hnoK4 (hasClique4_of_quad hxa hxb hxc h01 (H.symm.symm _ _ h20) h12')
      · have hL5 : 5 ≤ L := by rcases hL_odd with ⟨k, hk⟩; omega
        -- Three arc lengths: d₁ = b - a, d₂ = c - b, d₃ = a + (L - c), sum = L (odd).
        -- For any arc of length d between two neighbors of x, x -> arc -> x has length d + 2!
        have harc_int : ∀ {p q : ℕ}, p < q → q < L →
            H.Adj x (w₀.getVert p) → H.Adj x (w₀.getVert q) →
            Odd (q - p) → L ≤ (q - p) + 2 := by
          intro p q hpq hqL hxp hxq hodd
          rcases walk_subwalk w₀ (by omega : p ≤ q) (by omega : q ≤ w₀.length) with ⟨seg, hseg⟩
          let cyc : H.Walk x x := (Walk.cons hxp seg).concat (H.symm.symm _ _ hxq)
          have hlen : cyc.length = (q - p) + 2 := by
            rw [Walk.length_concat, Walk.length_cons, hseg]
          have hodd2 : Odd cyc.length := by
            rw [hlen]; rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          have := hL_min x cyc hodd2
          omega
        have harc_wrap : Odd (a + (L - c)) → L ≤ (a + (L - c)) + 2 := by
          intro hodd
          rcases walk_split_at w₀ a (by omega) with ⟨xa, p₁, _, hxa_eq, hl1, _, _, _⟩
          rcases walk_split_at w₀ c (by omega) with ⟨xc, _, p₃, hxc_eq, _, hl3, _, _⟩
          have hxc' : H.Adj x xc := hxc_eq.symm ▸ hxc
          have hxa' : H.Adj xa x := H.symm.symm _ _ (hxa_eq.symm ▸ hxa)
          let cyc : H.Walk x x := ((Walk.cons hxc' p₃).append p₁).concat hxa'
          have hlen : cyc.length = a + (L - c) + 2 := by
            rw [Walk.length_concat, Walk.length_append, Walk.length_cons, hl1, hl3, hw0_len]; omega
          have hodd2 : Odd cyc.length := by
            rw [hlen]; rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          have := hL_min x cyc hodd2
          omega
        -- Arithmetic: d₁ = b - a ≥ 1, d₂ = c - b ≥ 1, d₃ = a + (L - c) ≥ 1, d₁ + d₂ + d₃ = L (odd).
        -- So at least one d_r is odd; by the 3 bounds, EVERY odd d_r satisfies d_r ≥ L - 2,
        -- forcing the OTHER two d's to BOTH equal 1 (hence BOTH odd too!), so 1 ≥ L - 2 -> L ≤ 3!
        set d₁ := b - a
        set d₂ := c - b
        set d₃ := a + (L - c)
        have hsum : d₁ + d₂ + d₃ = L := by omega
        have h1_bound : Odd d₁ → L ≤ d₁ + 2 := harc_int hab (by omega) hxa hxb
        have h2_bound : Odd d₂ → L ≤ d₂ + 2 := harc_int hbc hcL hxb hxc
        have h3_bound : Odd d₃ → L ≤ d₃ + 2 := harc_wrap
        have hodd_one : Odd d₁ ∨ Odd d₂ ∨ Odd d₃ := by
          by_contra h
          push Not at h
          rcases Nat.not_odd_iff_even.mp h.1 with ⟨m1, hm1⟩
          rcases Nat.not_odd_iff_even.mp h.2.1 with ⟨m2, hm2⟩
          rcases Nat.not_odd_iff_even.mp h.2.2 with ⟨m3, hm3⟩
          rcases hL_odd with ⟨k, hk⟩
          omega
        rcases hodd_one with ho1 | ho2 | ho3
        · have hb1 := h1_bound ho1
          have hd2 : d₂ = 1 := by omega
          have := h2_bound (by rw [hd2]; exact ⟨0, by omega⟩)
          omega
        · have hb2 := h2_bound ho2
          have hd1 : d₁ = 1 := by omega
          have := h1_bound (by rw [hd1]; exact ⟨0, by omega⟩)
          omega
        · have hb3 := h3_bound ho3
          have hd1 : d₁ = 1 := by omega
          have := h1_bound (by rw [hd1]; exact ⟨0, by omega⟩)
          omega
    -- Sort the 3 distinct indices {i₁, i₂, i₃} (6 permutations).
    have ha1 : H.Adj x (w₀.getVert i₁) := hgi₁.symm ▸ hv1.2
    have ha2 : H.Adj x (w₀.getVert i₂) := hgi₂.symm ▸ hv2.2
    have ha3 : H.Adj x (w₀.getVert i₃) := hgi₃.symm ▸ hv3.2
    rcases lt_or_gt_of_ne hi12 with h12' | h21'
    · rcases lt_or_gt_of_ne hi23 with h23' | h32'
      · exact hsorted h12' h23' hi₃ ha1 ha2 ha3
      · rcases lt_or_gt_of_ne hi13 with h13' | h31'
        · exact hsorted h13' h32' hi₂ ha1 ha3 ha2
        · exact hsorted h31' h12' hi₂ ha3 ha1 ha2
    · rcases lt_or_gt_of_ne hi13 with h13' | h31'
      · exact hsorted h21' h13' hi₃ ha2 ha1 ha3
      · rcases lt_or_gt_of_ne hi23 with h23' | h32'
        · exact hsorted h23' h31' hi₁ ha2 ha3 ha1
        · exact hsorted h32' h21' hi₁ ha3 ha2 ha1
  -- Since deg_S(x) ≥ 3 and |N_S(x) ∩ C| ≤ 2, x has a neighbor y ∈ S \ C!
  have hx_deg3 : 3 ≤ ((S.erase x.1).filter (fun u => G.Adj x.1 u)).card := hS_deg x.1 x.2
  have hx_Hdeg3 : 3 ≤ (Finset.univ.filter (fun v : (S : Set V) => H.Adj x v)).card := by
    have hbij : ((S.erase x.1).filter (fun u => G.Adj x.1 u)).card =
                (Finset.univ.filter (fun v : (S : Set V) => H.Adj x v)).card := by
      refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2⟩) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
      · intro v hv
        have hadj : G.Adj x.1 v.1 := (Finset.mem_filter.mp hv).2
        exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, v.2⟩, hadj⟩, rfl⟩
    omega
  have hout_pos : 0 < ((Finset.univ.filter (fun v : (S : Set V) => H.Adj x v)) \ C).card := by
    have h1 : (Finset.univ.filter (fun v : (S : Set V) => H.Adj x v) ∩ C).card ≤ 2 := by
      have hsub : (Finset.univ.filter (fun v : (S : Set V) => H.Adj x v) ∩ C) ⊆
                  C.filter (fun v => H.Adj x v) := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hf, hvC⟩
        exact Finset.mem_filter.mpr ⟨hvC, (Finset.mem_filter.mp hf).2⟩
      exact (Finset.card_le_card hsub).trans hx_C_le2
    have h2 := Finset.card_sdiff_add_card_inter
      (Finset.univ.filter (fun v : (S : Set V) => H.Adj x v)) C
    omega
  rcases Finset.card_pos.mp hout_pos with ⟨y, hy⟩
  have hy_adj : H.Adj x y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
  have hy_notC : y ∉ C := (Finset.mem_sdiff.mp hy).2
  -- Now {x.1, y.1} is an edge disjoint from C_V = C.map Subtype.val, and w₀ gives an odd loop in C_V!
  let embS : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set CV : Finset V := C.map embS
  have hdisj : Disjoint ({x.1, y.1} : Finset V) CV := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv2 with ⟨u, huC, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h | h
    · exact hx_notC ((Subtype.ext h) ▸ huC)
    · exact hy_notC ((Subtype.ext h) ▸ huC)
  have hCV_no2 : ¬ Nonempty ((G.induce (CV : Set V)).Coloring (Fin 2)) := by
    -- Lift w₀ into G.induce CV as an odd closed walk!
    intro h2
    have h2C : (G.induce (CV : Set V)).Colorable 2 := h2
    have hC_no2 : ¬ (H.induce (C : Set (S : Set V))).Colorable 2 := by
      -- Map w₀ into H.induce C: every vertex on w₀ is in C!
      have hlift : ∀ {a b : (S : Set V)} (p : H.Walk a b),
          (∀ z ∈ p.support, z ∈ C) →
          ∃ (ha : a ∈ C) (hb : b ∈ C)
            (q : (H.induce (C : Set (S : Set V))).Walk ⟨a, ha⟩ ⟨b, hb⟩),
            q.length = p.length := by
        intro a b p
        induction p with
        | @nil a =>
          intro hsup
          have ha : a ∈ C := hsup a (by simp)
          exact ⟨ha, ha, .nil, rfl⟩
        | @cons a b c hab q ih =>
          intro hsup
          have ha : a ∈ C := hsup a (by simp)
          rcases ih (fun z hz => hsup z (by simp [hz])) with ⟨hb, hc, q', hq'⟩
          exact ⟨ha, hc, .cons (show (H.induce (C : Set (S : Set V))).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) q', by simp [hq']⟩
      rcases hlift w₀ (fun z hz => List.mem_toFinset.mpr hz) with ⟨huC, _, wC, hwC_len⟩
      intro hcol2
      have hge3 := wC.three_le_chromaticNumber_of_odd_loop (by rw [hwC_len]; exact hL_odd)
      have hle2 := hcol2.chromaticNumber_le
      have : (3 : ℕ∞) ≤ 2 := hge3.trans hle2
      exact absurd (by exact_mod_cast this : 3 ≤ 2) (by decide)
    apply hC_no2
    rcases h2C with ⟨c⟩
    refine ⟨mkColoring (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
    intro a b hab hcol
    exact c.valid (v := ⟨a.1.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩)
      (w := ⟨b.1.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩) hab hcol
  exact ⟨{x.1, y.1}, CV, hdisj, not_one_colorable_pair hy_adj, hCV_no2⟩

/-- **Theorem 6 (Universal Join Tihany `(4, 4)` — Type `(3, 4)`):**
Any join `G = G[A] + G[V \ A]` where `G[A]` is triangle-free with `χ(G[A]) ≥ 3`
and `χ(G[V \ A]) ≥ 4` is unconditionally `(4, 4)`-splittable. -/
theorem tihany_4_4_of_join_3_4 {G : SimpleGraph V} {A : Finset V}
    (hjoin : IsJoinCut G A)
    (hA_noK3 : ¬ HasClique (G.induce (A : Set V)) 3)
    (hA_chi3 : ¬ Nonempty ((G.induce (A : Set V)).Coloring (Fin 2)))
    (hB_chi4 : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin 3))) :
    IsSplittable G 4 4 :=
  isSplittable_join (s₁ := 2) (t₁ := 2) (s₂ := 2) (t₂ := 2) hjoin
    (by decide) (by decide) (by decide) (by decide)
    (tihany_2_2 hA_noK3 hA_chi3) hB_chi4

/-- **Theorem 7 (Universal Join Tihany `(4, 4)` — Type `(4, 3)`):**
Any join `G = G[A] + G[V \ A]` where `G[A]` is `K₄`-free with `χ(G[A]) ≥ 4`
and `χ(G[V \ A]) ≥ 3` is unconditionally `(4, 4)`-splittable. -/
theorem tihany_4_4_of_join_4_3 {G : SimpleGraph V} {A : Finset V}
    (hjoin : IsJoinCut G A)
    (hA_noK4 : ¬ HasClique (G.induce (A : Set V)) 4)
    (hA_chi4 : ¬ Nonempty ((G.induce (A : Set V)).Coloring (Fin 3)))
    (hB_chi3 : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin 2))) :
    IsSplittable G 4 4 :=
  isSplittable_join (s₁ := 2) (t₁ := 3) (s₂ := 2) (t₂ := 1) hjoin
    (by decide) (by decide) (by decide) (by decide)
    (tihany_2_3 hA_noK4 hA_chi4) hB_chi3

end TihanySmall

end TihanyJoinSplit

#print axioms TihanyJoinSplit.exists_split_of_not_colorable_add
#print axioms TihanyJoinSplit.not_colorable_join
#print axioms TihanyJoinSplit.isSplittable_join
#print axioms TihanyJoinSplit.tihany_2_2
#print axioms TihanyJoinSplit.tihany_2_3
#print axioms TihanyJoinSplit.tihany_4_4_of_join_3_4
#print axioms TihanyJoinSplit.tihany_4_4_of_join_4_3

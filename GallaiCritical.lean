import TihanyJoinSplit
import GallaiEdmonds

/-!
# GallaiCritical: Full Formal Proof of Gallai's Theorem (1963) via Stehlík's Extreme Coloring Method

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

**Main Theorem (`gallai_join_of_critical_le`):**
Every `k`-vertex-critical finite graph `G` (`k ≥ 2`) on at most `2k - 2` vertices admits a
nontrivial complete join decomposition `G = G[A] + G[V \ A]` (`A.Nonempty`, `(univ \ A).Nonempty`,
`IsJoinCut G A`), i.e., its complement `Gᶜ` is disconnected.

Equivalently (`gallai_card_ge_of_critical_connected_compl`):
Every `k`-vertex-critical finite graph (`k ≥ 2`) with connected complement has `|V| ≥ 2k - 1`.

As an immediate corollary for `JSP-000509` (Erdős–Lovász–Tihany Conjecture):
Every 7-critical graph on `≤ 12` vertices is a nontrivial join!

All proofs are clean-room Lean v4.31.0 + Mathlib v4.31.0 with zero `sorry`, zero `native_decide`,
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace GallaiCritical

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyJoinSplit GallaiEdmonds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite graph `G` is `k`-vertex-critical if it is not `(k - 1)`-colorable,
while deleting any single vertex leaves a `(k - 1)`-colorable graph. -/
def IsVertexCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ Nonempty (G.Coloring (Fin (k - 1))) ∧
  ∀ v : V, Nonempty ((G.induce ((Finset.univ.erase v : Finset V) : Set V)).Coloring (Fin (k - 1)))

/-- Number of singleton color classes in a `k`-coloring `c`. -/
noncomputable def numSingletons {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => (Finset.univ.filter (fun v : V => c v = j)).card = 1)).card

/-- Every `k`-vertex-critical graph (`k ≥ 1`) admits a `k`-coloring. -/
lemma exists_k_coloring_of_critical {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hcrit : IsVertexCritical G k) : Nonempty (G.Coloring (Fin k)) := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hcrit.1
    refine ⟨mkColoring (fun v => False.elim (by simpa [hemp] using Finset.mem_univ v)) ?_⟩
    intro v; exact False.elim (by simpa [hemp] using Finset.mem_univ v)
  rcases hne with ⟨v₀, _⟩
  rcases hcrit.2 v₀ with ⟨c⟩
  refine ⟨mkColoring (fun v =>
    if hv : v = v₀ then ⟨k - 1, by omega⟩
    else ⟨(c ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩).val, by omega⟩) ?_⟩
  intro x y hxy hceq
  by_cases hx : x = v₀ <;> by_cases hy : y = v₀
  · rw [hx, hy] at hxy; exact G.loopless.irrefl v₀ hxy
  · simp only [hx, hy, ↓reduceDIte] at hceq
    have hlt := (c ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩).isLt
    have heq := Fin.mk.inj hceq; omega
  · simp only [hx, hy, ↓reduceDIte] at hceq
    have hlt := (c ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩).isLt
    have heq := Fin.mk.inj hceq; omega
  · simp only [hx, hy, ↓reduceDIte] at hceq
    exact c.valid (v := ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩)
      (w := ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩) hxy (Fin.ext (Fin.mk.inj hceq))

omit [DecidableEq V] in
/-- In any `k`-coloring of a graph that is not `(k - 1)`-colorable, every color class is nonempty. -/
lemma colorClass_nonempty_of_not_pred {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hno : ¬ Nonempty (G.Coloring (Fin (k - 1)))) (c : G.Coloring (Fin k)) (j : Fin k) :
    (Finset.univ.filter (fun v : V => c v = j)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hne_j : ∀ v : V, c v ≠ j := fun v hv => by
    have : v ∈ (∅ : Finset V) := hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    exact Finset.notMem_empty v this
  -- Re-index Fin k \ {j} into Fin (k - 1)!
  let reidx : (i : Fin k) → i ≠ j → Fin (k - 1) := fun i hij =>
    if hlt : i.val < j.val then ⟨i.val, by omega⟩
    else ⟨i.val - 1, by
      have hi := i.isLt; have hj := j.isLt
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega⟩
  apply hno
  refine ⟨mkColoring (fun v => reidx (c v) (hne_j v)) ?_⟩
  intro u v huv hcol
  have hu : c u ≠ j := hne_j u
  have hv : c v ≠ j := hne_j v
  have hneq : c u ≠ c v := c.valid huv
  have hu_ne : (c u).val ≠ j.val := fun h => hu (Fin.ext h)
  have hv_ne : (c v).val ≠ j.val := fun h => hv (Fin.ext h)
  have huv_ne : (c u).val ≠ (c v).val := fun h => hneq (Fin.ext h)
  simp only [reidx] at hcol
  split_ifs at hcol <;> have heq := Fin.mk.inj hcol <;> omega

/-- If `|V| ≤ 2k - 2` and `G` is not `(k - 1)`-colorable, every `k`-coloring has `≥ 2` singletons! -/
lemma two_le_numSingletons {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ Nonempty (G.Coloring (Fin (k - 1))))
    (hcard : Fintype.card V ≤ 2 * k - 2) (c : G.Coloring (Fin k)) :
    2 ≤ numSingletons c := by
  set S : Finset (Fin k) :=
    Finset.univ.filter (fun j : Fin k => (Finset.univ.filter (fun v : V => c v = j)).card = 1)
  have hsum : ∑ j : Fin k, (Finset.univ.filter (fun v : V => c v = j)).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ : Finset (Fin k)).biUnion (fun j => Finset.univ.filter (fun v : V => c v = j)) = Finset.univ := by
        ext v; simp
      rw [hun, Finset.card_univ]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hij ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hlb : ∑ j : Fin k, (if j ∈ S then 1 else 2) ≤
      ∑ j : Fin k, (Finset.univ.filter (fun v : V => c v = j)).card := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hpos : 1 ≤ (Finset.univ.filter (fun v : V => c v = j)).card :=
      Finset.card_pos.mpr (colorClass_nonempty_of_not_pred (by omega) hno c j)
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]; exact hpos
    · simp only [hj, ↓reduceIte]
      have hne1 : (Finset.univ.filter (fun v : V => c v = j)).card ≠ 1 := fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      omega
  have hsum_ite : ∑ j : Fin k, (if j ∈ S then (1 : ℕ) else 2) + S.card = 2 * k := by
    have h1 : ∑ j : Fin k, ((if j ∈ S then (1 : ℕ) else 2) + (if j ∈ S then 1 else 0)) = 2 * k := by
      have : ∀ j : Fin k, (if j ∈ S then (1 : ℕ) else 2) + (if j ∈ S then 1 else 0) = 2 := by
        intro j; split_ifs <;> rfl
      simp [this, mul_comm]
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ j : Fin k, (if j ∈ S then (1 : ℕ) else 0) = S.card := by
      simp
    rw [h2] at h1
    exact h1
  show 2 ≤ S.card
  omega

/-- Helper: a matching `M` on `Gᶜ` yields a proper coloring of `G` with
`(|V| + numUnmatched M) / 2` colors whose singletons are exactly the unmatched vertices of `M`! -/
lemma coloring_of_compl_matching {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {M : Gᶜ.Subgraph} (hM : M.IsMatching) :
    ∃ (c : G.Coloring (Fin ((Fintype.card W + numUnmatched M) / 2))),
      (∀ u v : W, c u = c v → u = v ∨ M.Adj u v) ∧
      (∀ u v : W, M.Adj u v → c u = c v) ∧
      (∀ u : W, u ∉ M.verts → ∀ v : W, c v = c u → v = u) := by
  -- Color each matched edge {u, v} by its Sym2 edge s(u, v), and each unmatched vertex u by Sum.inr u!
  -- Count the finite set of classes: M.edgeSet.toFinset ⊕ U has cardinality (|M.verts|/2) + |U| = (|W| + |U|) / 2!
  let U : Finset W := Finset.univ.filter (fun v : W => v ∉ M.verts)
  let E : Finset (Sym2 W) := M.edgeSet.toFinset
  have hE_card : 2 * E.card = M.verts.toFinset.card := by
    -- Double-count pairs (v, e) with v ∈ M.verts, e ∈ E, v ∈ e:
    -- each v ∈ M.verts lies in a UNIQUE edge hM.toEdge ⟨v, hv⟩ ∈ E,
    -- and each e = s(a, b) ∈ E has EXACTLY 2 distinct endpoints a ≠ b in M.verts!
    have hsum_v : M.verts.toFinset.card = ∑ e ∈ E, (M.verts.toFinset.filter (fun v => v ∈ e)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v
        simp only [E, Finset.mem_biUnion, Finset.mem_filter, Set.mem_toFinset]
        constructor
        · intro hv
          rcases hM hv with ⟨w, hvw, _⟩
          exact ⟨s(v, w), M.mem_edgeSet.mpr hvw, hv, Sym2.mem_mk_left v w⟩
        · rintro ⟨_, _, hv, _⟩; exact hv
      · intro e₁ he₁ e₂ he₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 : e₁ ∈ M.edgeSet := Set.mem_toFinset.mp he₁
        have h2 : e₂ ∈ M.edgeSet := Set.mem_toFinset.mp he₂
        have hv1' : v ∈ e₁ := (Finset.mem_filter.mp hv1).2
        have hv2' : v ∈ e₂ := (Finset.mem_filter.mp hv2).2
        rcases Sym2.mem_iff_exists.mp hv1' with ⟨w₁, rfl⟩
        rcases Sym2.mem_iff_exists.mp hv2' with ⟨w₂, rfl⟩
        have hM1 : M.Adj v w₁ := M.mem_edgeSet.mp h1
        have hM2 : M.Adj v w₂ := M.mem_edgeSet.mp h2
        have hw : w₁ = w₂ := hM.eq_of_adj_left hM1 hM2
        exact hne (hw ▸ rfl)
    have hdeg2 : ∀ e ∈ E, (M.verts.toFinset.filter (fun v => v ∈ e)).card = 2 := by
      intro e he
      have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp he
      induction e using Sym2.ind with
      | h a b =>
        have hab : M.Adj a b := M.mem_edgeSet.mp heM
        have hne : a ≠ b := (M.adj_sub hab).1
        have hfilt : M.verts.toFinset.filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v
          simp only [Finset.mem_filter, Set.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨M.edge_vert hab, Or.inl rfl⟩
            · exact ⟨M.edge_vert (M.symm.symm _ _ hab), Or.inr rfl⟩
        rw [hfilt, Finset.card_pair hne]
    rw [hsum_v, Finset.sum_congr rfl hdeg2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpart : M.verts.toFinset.card + U.card = Fintype.card W := by
    have hdisj : Disjoint M.verts.toFinset U := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Set.mem_toFinset.mp h1)
    have hun : M.verts.toFinset ∪ U = Finset.univ := by
      ext v; simp [U, em]
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
  have hU_eq : U.card = numUnmatched M := by unfold numUnmatched; convert rfl
  have htot : E.card + U.card = (Fintype.card W + numUnmatched M) / 2 := by omega
  let eE : ↥(E : Set (Sym2 W)) ≃ Fin E.card := Fintype.equivFinOfCardEq (by simp)
  let eU : ↥(U : Set W) ≃ Fin U.card := Fintype.equivFinOfCardEq (by simp)
  let f : W → Fin ((Fintype.card W + numUnmatched M) / 2) := fun v =>
    if hv : v ∈ M.verts then
      let w := Classical.choose (hM hv)
      have hvw : M.Adj v w := (Classical.choose_spec (hM hv)).1
      ⟨(eE ⟨s(v, w), Set.mem_toFinset.mpr (M.mem_edgeSet.mpr hvw)⟩).val, by
        have := (eE ⟨s(v, w), Set.mem_toFinset.mpr (M.mem_edgeSet.mpr hvw)⟩).isLt; omega⟩
    else
      ⟨E.card + (eU ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).val, by
        have := (eU ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).isLt; omega⟩
  have hf_eq_imp : ∀ u v : W, f u = f v → u = v ∨ M.Adj u v := by
    intro u v heq
    by_cases hu : u ∈ M.verts <;> by_cases hv : v ∈ M.verts
    · simp only [f, hu, hv, ↓reduceDIte] at heq
      have h1 := eE.injective (Fin.ext (Fin.mk.inj heq))
      have h2 : s(u, Classical.choose (hM hu)) = s(v, Classical.choose (hM hv)) := congrArg Subtype.val h1
      have hu_in : u ∈ s(v, Classical.choose (hM hv)) := h2 ▸ Sym2.mem_mk_left u _
      rcases Sym2.mem_iff.mp hu_in with rfl | h_eq
      · exact Or.inl rfl
      · exact Or.inr (M.symm.symm _ _ (h_eq ▸ (Classical.choose_spec (hM hv)).1))
    · simp only [f, hu, hv, ↓reduceDIte] at heq
      have hlt := (eE ⟨s(u, Classical.choose (hM hu)), Set.mem_toFinset.mpr (M.mem_edgeSet.mpr (Classical.choose_spec (hM hu)).1)⟩).isLt
      have := Fin.mk.inj heq; omega
    · simp only [f, hu, hv, ↓reduceDIte] at heq
      have hlt := (eE ⟨s(v, Classical.choose (hM hv)), Set.mem_toFinset.mpr (M.mem_edgeSet.mpr (Classical.choose_spec (hM hv)).1)⟩).isLt
      have := Fin.mk.inj heq; omega
    · simp only [f, hu, hv, ↓reduceDIte] at heq
      have hval : (eU ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩).val =
                  (eU ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).val := by
        have := Fin.mk.inj heq; omega
      exact Or.inl (Subtype.mk.inj (eU.injective (Fin.ext hval)))
  have hf_adj : ∀ u v : W, M.Adj u v → f u = f v := by
    intro u v huv
    have hu : u ∈ M.verts := M.edge_vert huv
    have hv : v ∈ M.verts := M.edge_vert (M.symm.symm _ _ huv)
    simp only [f, hu, hv, ↓reduceDIte]
    have hw1 : Classical.choose (hM hu) = v := ((Classical.choose_spec (hM hu)).2 v huv).symm
    have hw2 : Classical.choose (hM hv) = u := ((Classical.choose_spec (hM hv)).2 u (M.symm.symm _ _ huv)).symm
    apply Fin.ext; dsimp
    have hs : (⟨s(u, Classical.choose (hM hu)), Set.mem_toFinset.mpr (M.mem_edgeSet.mpr (Classical.choose_spec (hM hu)).1)⟩ : ↥(E : Set (Sym2 W))) =
              ⟨s(v, Classical.choose (hM hv)), Set.mem_toFinset.mpr (M.mem_edgeSet.mpr (Classical.choose_spec (hM hv)).1)⟩ := by
      apply Subtype.ext; dsimp; rw [hw1, hw2, Sym2.eq_swap]
    rw [hs]
  refine ⟨mkColoring f ?_, hf_eq_imp, hf_adj, ?_⟩
  · intro u v huv hcol
    rcases hf_eq_imp u v hcol with rfl | hMuv
    · exact G.loopless.irrefl _ huv
    · exact (M.adj_sub hMuv).2 huv
  · intro u hu v hv
    rcases hf_eq_imp v u hv with rfl | hMvu
    · rfl
    · exact absurd (M.edge_vert (M.symm.symm _ _ hMvu)) hu

/-- Helper: iterated join colorability — if `V \ A` is partitioned into `R` and a finite family
`F : Finset ι` of pairwise-disjoint nonempty subsets `D i ⊆ V \ A` such that every `u ∈ D i` is
adjacent to every `v ∈ (V \ A) \ D i`, and `G[D i]` is not `(b i - 1)`-colorable (`b i ≥ 1`),
then any `m`-coloring of `G[V \ A]` induces an `(m - ∑ i ∈ F, b i)`-coloring of `G[R]`! -/
lemma colorable_rest_of_iterated_join {G : SimpleGraph V} {ι : Type*} [DecidableEq ι]
    {A R : Finset V} {F : Finset ι} {D : ι → Finset V} {b : ι → ℕ} {m : ℕ}
    (hR_sub : R ⊆ Finset.univ \ A)
    (hD_sub : ∀ i ∈ F, D i ⊆ Finset.univ \ A)
    (hD_disj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D i) (D j))
    (hRD_disj : ∀ i ∈ F, Disjoint R (D i))
    (hjoin_D : ∀ i ∈ F, ∀ u ∈ D i, ∀ v ∈ Finset.univ \ A, v ∉ D i → G.Adj u v)
    (hb_pos : ∀ i ∈ F, 1 ≤ b i)
    (hD_chi : ∀ i ∈ F, ¬ Nonempty ((G.induce (D i : Set V)).Coloring (Fin (b i - 1))))
    (hcol : Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin m))) :
    ∑ i ∈ F, b i ≤ m ∧ Nonempty ((G.induce (R : Set V)).Coloring (Fin (m - ∑ i ∈ F, b i))) := by
  rcases hcol with ⟨c⟩
  let colOf : Finset V → Finset (Fin m) := fun S =>
    (Finset.univ.filter (fun x : ↥((Finset.univ \ A : Finset V) : Set V) => x.1 ∈ S)).image (fun x => c x)
  -- Helper: if (colOf S).card ≤ t for S ⊆ univ \ A, then G[S] is t-colorable!
  have hrecol : ∀ (S : Finset V) (t : ℕ), S ⊆ Finset.univ \ A → (colOf S).card ≤ t →
      Nonempty ((G.induce (S : Set V)).Coloring (Fin t)) := by
    intro S t hSsub ht
    let e : ↥(colOf S : Set (Fin m)) ≃ Fin (colOf S).card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨mkColoring (fun u =>
      let colu : colOf S := ⟨c ⟨u.1, hSsub u.2⟩,
        Finset.mem_image.mpr ⟨⟨u.1, hSsub u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩⟩
      ⟨(e colu).val, by have := (e colu).isLt; omega⟩) ?_⟩
    intro x y hxy hceq
    have h1 := e.injective (Fin.ext (Fin.mk.inj hceq))
    exact c.valid (v := ⟨x.1, hSsub x.2⟩) (w := ⟨y.1, hSsub y.2⟩) hxy (congrArg Subtype.val h1)
  -- Each D i uses at least b i colors!
  have hDi_ge : ∀ i ∈ F, b i ≤ (colOf (D i)).card := by
    intro i hi
    by_contra hlt
    have hle : (colOf (D i)).card ≤ b i - 1 := by have := hb_pos i hi; omega
    exact hD_chi i hi (hrecol (D i) (b i - 1) (hD_sub i hi) hle)
  -- Pairwise disjointness of colOf (D i) for i ∈ F, and disjointness from colOf R!
  have hC_disj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (colOf (D i)) (colOf (D j)) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro col h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, hy, hcy⟩
    have hxDi : x.1 ∈ D i := (Finset.mem_filter.mp hx).2
    have hyDj : y.1 ∈ D j := (Finset.mem_filter.mp hy).2
    have hynotDi : y.1 ∉ D i := Finset.disjoint_left.mp (hD_disj i hi j hj hij).symm hyDj
    exact c.valid (v := x) (w := y) (hjoin_D i hi x.1 hxDi y.1 y.2 hynotDi) hcy.symm
  have hCR_disj : Disjoint (colOf R) (F.biUnion (fun i => colOf (D i))) := by
    rw [Finset.disjoint_left]
    intro col h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hci⟩
    rcases Finset.mem_image.mp hci with ⟨y, hy, hcy⟩
    have hxR : x.1 ∈ R := (Finset.mem_filter.mp hx).2
    have hyDi : y.1 ∈ D i := (Finset.mem_filter.mp hy).2
    have hxnotDi : x.1 ∉ D i := Finset.disjoint_left.mp (hRD_disj i hi) hxR
    exact c.valid (v := y) (w := x) (hjoin_D i hi y.1 hyDi x.1 x.2 hxnotDi) hcy
  have hsum_le : (colOf R).card + ∑ i ∈ F, b i ≤ m := by
    have h1 : ∑ i ∈ F, b i ≤ ∑ i ∈ F, (colOf (D i)).card := Finset.sum_le_sum hDi_ge
    have h2 : ∑ i ∈ F, (colOf (D i)).card = (F.biUnion (fun i => colOf (D i))).card :=
      (Finset.card_biUnion (fun i hi j hj hij => hC_disj i hi j hj hij)).symm
    have h3 : (colOf R).card + (F.biUnion (fun i => colOf (D i))).card =
        (colOf R ∪ F.biUnion (fun i => colOf (D i))).card :=
      (Finset.card_union_of_disjoint hCR_disj).symm
    have h4 : (colOf R ∪ F.biUnion (fun i => colOf (D i))).card ≤ m := by
      have := Finset.card_le_univ (colOf R ∪ F.biUnion (fun i => colOf (D i)))
      simpa [Fintype.card_fin] using this
    omega
  exact ⟨by omega, hrecol R (m - ∑ i ∈ F, b i) hR_sub (by omega)⟩

/-- **GALLAI'S THEOREM (1963) — Full Formal Proof (`gallai_join_of_critical_le`):**
Every `k`-vertex-critical finite graph `G` (`k ≥ 2`) on at most `2k - 2` vertices admits a
nontrivial complete join cut `IsJoinCut G B` (`B.Nonempty`, `(Finset.univ \ B).Nonempty`). -/
theorem gallai_join_of_critical_le {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hcrit : IsVertexCritical G k) (hcard : Fintype.card V ≤ 2 * k - 2) :
    ∃ B : Finset V, B.Nonempty ∧ (Finset.univ \ B).Nonempty ∧ IsJoinCut G B := by
  -- Step 1: Pick an extreme k-coloring c₀ minimizing numSingletons!
  have hex_s : ∃ s : ℕ, ∃ c : G.Coloring (Fin k), numSingletons c = s := by
    rcases exists_k_coloring_of_critical (by omega) hcrit with ⟨c⟩
    exact ⟨numSingletons c, c, rfl⟩
  set s := Nat.find hex_s
  rcases Nat.find_spec hex_s with ⟨c₀, hc₀_s'⟩
  have hc₀_s : numSingletons c₀ = s := hc₀_s'
  have hs_min : ∀ c : G.Coloring (Fin k), s ≤ numSingletons c := fun c =>
    Nat.find_min' hex_s ⟨c, rfl⟩
  have hs_ge2 : 2 ≤ s := hc₀_s ▸ two_le_numSingletons hk hcrit.1 hcard c₀
  -- Step 2: Partition V into U (classes of size ≤ 2) and W (classes of size ≥ 3)!
  let cls : Fin k → Finset V := fun j => Finset.univ.filter (fun v : V => c₀ v = j)
  let J_U : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (cls j).card ≤ 2)
  let J_W : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => 3 ≤ (cls j).card)
  let U : Finset V := Finset.univ.filter (fun v : V => c₀ v ∈ J_U)
  let W : Finset V := Finset.univ \ U
  have hJU_JW_disj : Disjoint J_U J_W := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hJU_JW_card : J_U.card + J_W.card = k := by
    have hun : J_U ∪ J_W = Finset.univ := by
      ext j; simp only [J_U, J_W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [← Finset.card_union_of_disjoint hJU_JW_disj, hun, Finset.card_univ, Fintype.card_fin]
  -- Count |U| = 2 * |J_U| - s (each singleton in J_U has card 1, each non-singleton in J_U has card 2)!
  have hU_card_eq : U.card + s = 2 * J_U.card := by
    have hsum_U : U.card = ∑ j ∈ J_U, (cls j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp [U, cls]
      · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsing_sub : Finset.univ.filter (fun j : Fin k => (cls j).card = 1) ⊆ J_U := by
      intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by have := (Finset.mem_filter.mp hj).2; omega⟩
    have hsum_add : ∑ j ∈ J_U, ((cls j).card + (if (cls j).card = 1 then 1 else 0)) = 2 * J_U.card := by
      have hterm : ∀ j ∈ J_U, (cls j).card + (if (cls j).card = 1 then 1 else 0) = 2 := by
        intro j hj
        have hpos : 1 ≤ (cls j).card := Finset.card_pos.mpr (colorClass_nonempty_of_not_pred (by omega) hcrit.1 c₀ j)
        have hle2 : (cls j).card ≤ 2 := (Finset.mem_filter.mp hj).2
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib] at hsum_add
    have hsing_eq : ∑ j ∈ J_U, (if (cls j).card = 1 then (1 : ℕ) else 0) = s := by
      rw [← hc₀_s]; unfold numSingletons
      rw [Finset.sum_boole, Nat.cast_id]
      refine congrArg Finset.card (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, J_U, cls]; constructor <;> intro h; exact h.2; exact ⟨by omega, h⟩)
    rw [← hsum_U, hsing_eq] at hsum_add
    exact hsum_add
  -- Step 3: Define H = (G[U])ᶜ on ↥(U : Set V) and prove minUnmatched H = s!
  let GU : SimpleGraph ↥(U : Set V) := G.induce (U : Set V)
  let H : SimpleGraph ↥(U : Set V) := GUᶜ
  -- Every size-2 class of c₀ in J_U is a matching edge in H, so minUnmatched H ≤ s!
  have hmin_le : minUnmatched H ≤ s := by
    let Mc : H.Subgraph := {
      verts := {x : ↥(U : Set V) | (cls (c₀ x.1)).card = 2}
      Adj := fun x y => x ≠ y ∧ c₀ x.1 = c₀ y.1 ∧ (cls (c₀ x.1)).card = 2
      adj_sub := fun {x y} ⟨hne, hceq, _⟩ => ⟨hne, fun hadj => c₀.valid hadj hceq⟩
      edge_vert := fun {x y} ⟨_, _, h2⟩ => h2
      symm := ⟨fun _ _ ⟨hne, hceq, h2⟩ => ⟨hne.symm, hceq.symm, hceq ▸ h2⟩⟩
    }
    have hMc_match : Mc.IsMatching := by
      intro x hx
      rcases Finset.card_eq_two.mp hx with ⟨a, b, hab, hclseq⟩
      have hx_in : x.1 ∈ ({a, b} : Finset V) := hclseq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have haU : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by
        have : a ∈ cls (c₀ x.1) := by rw [hclseq]; simp
        rw [(Finset.mem_filter.mp this).2]; exact (Finset.mem_filter.mp x.2).2⟩
      have hbU : b ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ b, by
        have : b ∈ cls (c₀ x.1) := by rw [hclseq]; simp
        rw [(Finset.mem_filter.mp this).2]; exact (Finset.mem_filter.mp x.2).2⟩
      have hca : c₀ a = c₀ x.1 := (Finset.mem_filter.mp (by rw [hclseq]; simp : a ∈ cls (c₀ x.1))).2
      have hcb : c₀ b = c₀ x.1 := (Finset.mem_filter.mp (by rw [hclseq]; simp : b ∈ cls (c₀ x.1))).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with hxa | hxb
      · refine ⟨⟨b, hbU⟩, ⟨fun h => hab (hxa.symm.trans (congrArg Subtype.val h)), hcb.symm, hx⟩, fun y ⟨hxy, hcy, _⟩ => ?_⟩
        have hy_in : y.1 ∈ ({a, b} : Finset V) := hclseq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy.symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
        rcases hy_in with hya | hyb
        · exact absurd (Subtype.ext (hxa.trans hya.symm)) hxy
        · exact Subtype.ext hyb
      · refine ⟨⟨a, haU⟩, ⟨fun h => hab.symm (hxb.symm.trans (congrArg Subtype.val h)), hca.symm, hx⟩, fun y ⟨hxy, hcy, _⟩ => ?_⟩
        have hy_in : y.1 ∈ ({a, b} : Finset V) := hclseq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy.symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
        rcases hy_in with hya | hyb
        · exact Subtype.ext hya
        · exact absurd (Subtype.ext (hxb.trans hyb.symm)) hxy
    have hMc_unm : numUnmatched Mc ≤ s := by
      unfold numUnmatched
      -- Every unmatched vertex x ∈ U has (cls (c₀ x.1)).card = 1, so c₀ injects unmatched vertices into singleton colors!
      let Sing : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (cls j).card = 1)
      have hSing_card : Sing.card = s := by rw [← hc₀_s]; rfl
      rw [← hSing_card]
      refine Finset.card_le_card_of_injOn (fun x : ↥(U : Set V) => c₀ x.1) ?_ ?_
      · intro x hx
        have hxnotM : x ∉ Mc.verts := by simpa [Finset.mem_filter] using hx
        have hxnot2 : (cls (c₀ x.1)).card ≠ 2 := hxnotM
        have hxle2 : (cls (c₀ x.1)).card ≤ 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).2).2
        have hpos : 1 ≤ (cls (c₀ x.1)).card := Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have h1 : (cls (c₀ x.1)).card = 1 := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro x₁ hx₁ x₂ hx₂ hceq
        have h1 : (cls (c₀ x₁.1)).card = 1 := by
          have hx1notM : x₁ ∉ Mc.verts := by simpa [Finset.mem_filter] using hx₁
          have hne : (cls (c₀ x₁.1)).card ≠ 2 := hx1notM
          have hle := (Finset.mem_filter.mp (Finset.mem_filter.mp x₁.2).2).2
          have hpos : 1 ≤ (cls (c₀ x₁.1)).card := Finset.card_pos.mpr ⟨x₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          omega
        rcases Finset.card_eq_one.mp h1 with ⟨v₀, hv₀⟩
        have hx1v : x₁.1 = v₀ := Finset.mem_singleton.mp (hv₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        have hx2v : x₂.1 = v₀ := Finset.mem_singleton.mp (hv₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hceq.symm⟩)
        exact Subtype.ext (hx1v.trans hx2v.symm)
    exact (minUnmatched_le hMc_match).trans hMc_unm
  -- Conversely, any matching M of H gives a coloring of G[U] with (|U| + numUnmatched M)/2 colors,
  -- combined with J_W.card colors on W -> must be ≥ k = J_U.card + J_W.card -> numUnmatched M ≥ s!
  have hmin_ge : s ≤ minUnmatched H := by
    rcases minUnmatched_spec H with ⟨M, hM, hMle⟩
    rcases coloring_of_compl_matching hM with ⟨cU, _, _, _⟩
    -- Color G[W] with J_W.card colors via c₀!
    let eW : ↥(J_W : Set (Fin k)) ≃ Fin J_W.card := Fintype.equivFinOfCardEq (by simp)
    have hW_col : Nonempty ((G.induce (W : Set V)).Coloring (Fin J_W.card)) := by
      refine ⟨mkColoring (fun w => eW ⟨c₀ w.1, ?_⟩) ?_⟩
      · have hw_notU : w.1 ∉ U := (Finset.mem_sdiff.mp w.2).2
        have : ¬ (cls (c₀ w.1)).card ≤ 2 := fun h =>
          hw_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro x y hxy hcol
        have hceq : c₀ x.1 = c₀ y.1 := Subtype.mk.inj (eW.injective hcol)
        exact c₀.valid hxy hceq
    have hG_col := colorable_add_of_partition U ⟨cU⟩ hW_col
    have htot_ge : k ≤ (Fintype.card ↥(U : Set V) + numUnmatched M) / 2 + J_W.card := by
      by_contra hlt
      exact hcrit.1 (colorable_mono (by omega) hG_col)
    have hcardU : Fintype.card ↥(U : Set V) = U.card := by simp
    rw [hcardU] at htot_ge
    have : s ≤ numUnmatched M := by omega
    omega
  have hmin_eq : minUnmatched H = s := by omega
  -- Step 4: Apply GallaiEdmonds.exists_gallai_barrier to H!
  rcases exists_gallai_barrier H (by omega : 2 ≤ minUnmatched H) with
    ⟨Astar, Dstar, hDstar_card, hDstar_odd, hDstar_Mu, hDstar_closed, hHall, hDstar_fc⟩
  rw [hmin_eq] at hDstar_card hDstar_Mu
  -- Lift Astar and each c ∈ Dstar from ↥(U : Set V) to Finset V!
  let embU : ↥(U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A_V : Finset V := Astar.map embU
  let D_V : (delGraph H Astar).ConnectedComponent → Finset V :=
    fun c => c.supp.toFinset.image (fun x => x.1.1)
  have hDV_sub_U : ∀ c, D_V c ⊆ U := fun c v hv => by
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.1.2
  have hDV_disj_A : ∀ c, Disjoint (D_V c) A_V := by
    intro c; rw [Finset.disjoint_left]
    intro v hvD hvA
    rcases Finset.mem_image.mp hvD with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp hvA with ⟨a, haA, hax⟩
    have : x.1 = a := Subtype.ext hax.symm
    exact x.2 (this ▸ haA)
  -- Fact A: Every u ∈ D_V c (c ∈ Dstar) is adjacent in G to EVERY w ∈ W!
  have hfactA : ∀ c ∈ Dstar, ∀ u ∈ D_V c, ∀ w ∈ W, G.Adj u w := by
    intro c hcD u huD w hwW
    by_contra hnadj
    rcases Finset.mem_image.mp huD with ⟨u', hu'c, rfl⟩
    have hu'supp : u' ∈ c.supp := Set.mem_toFinset.mp hu'c
    rcases hDstar_Mu c hcD u' hu'supp with ⟨Mu, hMu_match, hMu_unm, hu'_notM, _, _⟩
    -- Build a k-coloring c_u of G from Mu (on U) and c₀ (on W) with s singletons, where u'.1 is a singleton
    -- and w lies in a class of size ≥ 3! Then move w to u'.1's color -> s - 1 singletons -> contradiction!
    rcases coloring_of_compl_matching hMu_match with ⟨cU, hcU_eq, hcU_adj, hcU_sing⟩
    have hcardU_dim : (Fintype.card ↥(U : Set V) + numUnmatched Mu) / 2 = J_U.card := by
      have : Fintype.card ↥(U : Set V) = U.card := by simp
      omega
    let eW : ↥(J_W : Set (Fin k)) ≃ Fin J_W.card := Fintype.equivFinOfCardEq (by simp)
    have hwJW : c₀ w ∈ J_W := by
      have hwnotU : w ∉ U := (Finset.mem_sdiff.mp hwW).2
      have : ¬ (cls (c₀ w)).card ≤ 2 := fun h =>
        hwnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    let col_u : Fin k := ⟨(cU u'.1).val, by omega⟩
    let col_W : V → Fin k := fun v =>
      if hv : v ∈ U then ⟨(cU ⟨v, hv⟩).val, by omega⟩
      else
        have hvJW : c₀ v ∈ J_W := by
          have : ¬ (cls (c₀ v)).card ≤ 2 := fun h =>
            hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        ⟨J_U.card + (eW ⟨c₀ v, hvJW⟩).val, by
          have := (eW ⟨c₀ v, hvJW⟩).isLt; omega⟩
    -- Now move w to col_u!
    let col' : V → Fin k := fun v => if v = w then col_u else col_W v
    have hcol'_valid : ∀ x y : V, G.Adj x y → col' x ≠ col' y := by
      intro x y hxy hceq
      have hu_unique : ∀ z : V, col_W z = col_u → z = u'.1.1 := by
        intro z hz
        by_cases hzU : z ∈ U
        · simp only [col_W, hzU, ↓reduceDIte, col_u] at hz
          have h1 : cU ⟨z, hzU⟩ = cU u'.1 := Fin.ext (Fin.mk.inj hz)
          exact congrArg Subtype.val (hcU_sing u'.1 hu'_notM ⟨z, hzU⟩ h1)
        · simp only [col_W, hzU, ↓reduceDIte, col_u] at hz
          have hlt := (cU u'.1).isLt
          have := Fin.mk.inj hz; omega
      by_cases hxw : x = w <;> by_cases hyw : y = w
      · rw [hxw, hyw] at hxy; exact G.loopless.irrefl w hxy
      · simp only [col', hxw, hyw, ↓reduceIte] at hceq
        have hyu : y = u'.1.1 := hu_unique y hceq.symm
        rw [hxw, hyu] at hxy; exact hnadj (G.symm.symm _ _ hxy)
      · simp only [col', hxw, hyw, ↓reduceIte] at hceq
        have hxu : x = u'.1.1 := hu_unique x hceq
        rw [hxu, hyw] at hxy; exact hnadj hxy
      · simp only [col', hxw, hyw, ↓reduceIte] at hceq
        by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
        · simp only [col_W, hxU, hyU, ↓reduceDIte] at hceq
          exact cU.valid (v := ⟨x, hxU⟩) (w := ⟨y, hyU⟩) hxy (Fin.ext (Fin.mk.inj hceq))
        · simp only [col_W, hxU, hyU, ↓reduceDIte] at hceq
          have := (cU ⟨x, hxU⟩).isLt; have := Fin.mk.inj hceq; omega
        · simp only [col_W, hxU, hyU, ↓reduceDIte] at hceq
          have := (cU ⟨y, hyU⟩).isLt; have := Fin.mk.inj hceq; omega
        · simp only [col_W, hxU, hyU, ↓reduceDIte] at hceq
          have hxJW : c₀ x ∈ J_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            by_contra hlt; exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)⟩
          have hyJW : c₀ y ∈ J_W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            by_contra hlt; exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)⟩
          have heqW : (eW ⟨c₀ x, hxJW⟩).val = (eW ⟨c₀ y, hyJW⟩).val := by have := Fin.mk.inj hceq; omega
          exact c₀.valid hxy (Subtype.mk.inj (eW.injective (Fin.ext heqW)))
    let c' : G.Coloring (Fin k) := mkColoring col' hcol'_valid
    have hc'_apply : ∀ z : V, c' z = col' z := fun _ => rfl
    -- Count singletons of c': EVERY singleton color j of c' must come from an unmatched vertex x ≠ u'.1 of Mu!
    -- Wait: col_u has BOTH u'.1.1 AND w (≠ u'.1.1 since u'.1.1 ∈ U, w ∈ W), so card ≥ 2 (NOT singleton!).
    -- Every class in J_W had card ≥ 3 in c₀, so after deleting w it STILL has card ≥ 2 (NOT singleton!).
    -- Every matched pair of Mu in U has card 2 (NOT singleton!).
    -- Thus singletons of c' inject into (unmatched vertices of Mu) \ {u'.1}, which has card = s - 1!
    have hlt_s : numSingletons c' < s := by
      unfold numSingletons
      let UnmRest : Finset ↥(U : Set V) :=
        (Finset.univ.filter (fun x : ↥(U : Set V) => x ∉ Mu.verts)).erase u'.1
      have hUnm_card : UnmRest.card = s - 1 := by
        have hmem : u'.1 ∈ Finset.univ.filter (fun x : ↥(U : Set V) => x ∉ Mu.verts) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_notM⟩
        rw [Finset.card_erase_of_mem hmem]
        have heq : (Finset.univ.filter (fun x : ↥(U : Set V) => x ∉ Mu.verts)).card = numUnmatched Mu := by
          unfold numUnmatched; convert rfl
        omega
      -- Every singleton class j of c' contains a unique vertex v, which must lie in U, not equal u'.1.1, and ∉ Mu.verts!
      have hsing_img : ∀ j : Fin k,
          (Finset.univ.filter (fun v : V => c' v = j)).card = 1 →
          ∃ x ∈ UnmRest, c' x.1 = j := by
        intro j hj1
        rcases Finset.card_eq_one.mp hj1 with ⟨v₀, hv₀⟩
        have hv0_mem : v₀ ∈ Finset.univ.filter (fun v : V => c' v = j) := by rw [hv₀]; simp
        have hv0j : c' v₀ = j := (Finset.mem_filter.mp hv0_mem).2
        have hv0_neq_w : v₀ ≠ w := by
          intro hv0w
          have hu_in : u'.1.1 ∈ Finset.univ.filter (fun v : V => c' v = j) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have huw : u'.1.1 ≠ w := fun h => (Finset.mem_sdiff.mp hwW).2 (h ▸ u'.1.2)
            have hu'U : u'.1.1 ∈ U := u'.1.2
            rw [← hv0j, hv0w, hc'_apply, hc'_apply]
            simp only [col', huw, ↓reduceIte, col_W, hu'U, ↓reduceDIte, col_u]
          have : u'.1.1 = w := hv0w ▸ Finset.mem_singleton.mp (hv₀ ▸ hu_in)
          exact (Finset.mem_sdiff.mp hwW).2 (this ▸ u'.1.2)
        have hv0U : v₀ ∈ U := by
          by_contra hv0_notU
          -- cls (c₀ v₀) has card ≥ 3 and is disjoint from U; deleting w leaves ≥ 2 vertices with color j!
          have hge3 : 3 ≤ (cls (c₀ v₀)).card := by
            by_contra hlt3
            exact hv0_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
          have hrem2 : 2 ≤ ((cls (c₀ v₀)).erase w).card := by
            have := Finset.pred_card_le_card_erase (s := cls (c₀ v₀)) (a := w); omega
          have hsub : (cls (c₀ v₀)).erase w ⊆ Finset.univ.filter (fun v : V => c' v = j) := by
            intro z hz
            have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
            have hcz : c₀ z = c₀ v₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
            have hz_notU : z ∉ U := fun hzU => hv0_notU
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz ▸ (Finset.mem_filter.mp hzU).2⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hv0j, hc'_apply, hc'_apply]
            simp only [col', hzw, hv0_neq_w, ↓reduceIte, col_W, hz_notU, hv0_notU, ↓reduceDIte]
            apply Fin.ext; dsimp only; congr 1
            exact congrArg Fin.val (congrArg eW (Subtype.ext hcz))
          have hle1 := Finset.card_le_card hsub
          omega
        have hv0_ne_u : (⟨v₀, hv0U⟩ : ↥(U : Set V)) ≠ u'.1 := by
          intro h
          have hw_in : w ∈ Finset.univ.filter (fun v : V => c' v = j) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hv0j, hc'_apply, hc'_apply]
            simp only [col', hv0_neq_w, ↓reduceIte, col_W, hv0U, ↓reduceDIte, col_u]
            exact Fin.ext (by dsimp only; rw [h])
          exact hv0_neq_w (Finset.mem_singleton.mp (hv₀ ▸ hw_in)).symm
        have hv0_notM : (⟨v₀, hv0U⟩ : ↥(U : Set V)) ∉ Mu.verts := by
          intro hM
          rcases hMu_match hM with ⟨y, hvy, _⟩
          have hy_ne_v : y.1 ≠ v₀ := fun h => (Mu.adj_sub hvy).1 (Subtype.ext h.symm)
          have hy_ne_w : y.1 ≠ w := fun h => (Finset.mem_sdiff.mp hwW).2 (h ▸ y.2)
          have hyU : y.1 ∈ U := y.2
          have hy_in : y.1 ∈ Finset.univ.filter (fun v : V => c' v = j) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hv0j, hc'_apply, hc'_apply]
            simp only [col', hy_ne_w, hv0_neq_w, ↓reduceIte, col_W, hyU, hv0U, ↓reduceDIte]
            apply Fin.ext; dsimp only
            exact congrArg Fin.val (hcU_adj ⟨v₀, hv0U⟩ y hvy).symm
          exact hy_ne_v (Finset.mem_singleton.mp (hv₀ ▸ hy_in))
        exact ⟨⟨v₀, hv0U⟩, Finset.mem_erase.mpr ⟨hv0_ne_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_notM⟩⟩, hv0j⟩
      have hsub_s : (Finset.univ.filter (fun j : Fin k => (Finset.univ.filter (fun v : V => c' v = j)).card = 1)) ⊆
                    UnmRest.image (fun x => c' x.1) := by
        intro j hj
        rcases hsing_img j (Finset.mem_filter.mp hj).2 with ⟨x, hx, hxj⟩
        exact Finset.mem_image.mpr ⟨x, hx, hxj⟩
      have h1 := (Finset.card_le_card hsub_s).trans Finset.card_image_le
      omega
    have := hs_min c'
    omega
  -- Fact B: Every u ∈ D_V c (c ∈ Dstar) is adjacent in G to EVERY v ∈ (V \ A_V) \ D_V c!
  have hfactB : ∀ c ∈ Dstar, ∀ u ∈ D_V c, ∀ v ∈ Finset.univ \ A_V, v ∉ D_V c → G.Adj u v := by
    intro c hcD u huD v hvnotA hvnotD
    by_cases hvU : v ∈ U
    · rcases Finset.mem_image.mp huD with ⟨u', hu'c, rfl⟩
      have hu'supp : u' ∈ c.supp := Set.mem_toFinset.mp hu'c
      have hvnotAstar : (⟨v, hvU⟩ : ↥(U : Set V)) ∉ (Astar : Set ↥(U : Set V)) := fun h =>
        (Finset.mem_sdiff.mp hvnotA).2 (Finset.mem_map.mpr ⟨⟨v, hvU⟩, h, rfl⟩)
      by_contra hnadj
      have hne : u'.1 ≠ ⟨v, hvU⟩ := fun h => by
        have hval : u'.1.1 = v := congrArg Subtype.val h
        exact hvnotD (hval ▸ huD)
      have hHadj : H.Adj u'.1 ⟨v, hvU⟩ := ⟨hne, hnadj⟩
      have hv_supp := hDstar_closed c hcD u' hu'supp ⟨⟨v, hvU⟩, hvnotAstar⟩ hHadj
      exact hvnotD (Finset.mem_image.mpr ⟨⟨⟨v, hvU⟩, hvnotAstar⟩, Set.mem_toFinset.mpr hv_supp, rfl⟩)
    · exact hfactA c hcD u huD v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩)
  -- Fact C: For every c ∈ Dstar, χ(G[D_V c]) ≥ (|D_V c| + 1) / 2!
  have hfactC : ∀ c ∈ Dstar,
      ¬ Nonempty ((G.induce (D_V c : Set V)).Coloring (Fin ((D_V c).card / 2))) := by
    intro c hcD ⟨cD⟩
    rcases c.nonempty_supp with ⟨u', hu'supp⟩
    rcases hDstar_Mu c hcD u' hu'supp with ⟨Mu, hMu_match, hMu_unm, hu'_notM, hMu_closed, hMu_cov⟩
    -- Restrict Mu to U_out = U \ D_V c!
    set U_out : Finset V := U \ D_V c
    let M_out : ((G.induce (U_out : Set V))ᶜ).Subgraph := {
      verts := {x : ↥(U_out : Set V) | (⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ : ↥(U : Set V)) ∈ Mu.verts}
      Adj := fun x y => Mu.Adj ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      adj_sub := fun {x y} hxy => by
        have h1 := Mu.adj_sub hxy
        exact ⟨fun heq => h1.1 (Subtype.ext (congrArg (fun q : ↥(U_out : Set V) => q.1) heq)), h1.2⟩
      edge_vert := fun {x y} hxy => Mu.edge_vert hxy
      symm := ⟨fun _ _ hxy => Mu.symm.symm _ _ hxy⟩
    }
    have hMout_match : M_out.IsMatching := by
      intro x hx
      rcases hMu_match hx with ⟨y, hxy, hy_uniq⟩
      have hy_notD : y.1 ∉ D_V c := by
        intro hyD
        rcases Finset.mem_image.mp hyD with ⟨y', hy'c, hy'eq⟩
        have hy_supp : ∃ hy : y ∉ (Astar : Set ↥(U : Set V)), (⟨y, hy⟩ : ↥((Astar : Set ↥(U : Set V))ᶜ)) ∈ c.supp := by
          have hy_eq : y = y'.1 := Subtype.ext hy'eq.symm
          refine ⟨hy_eq ▸ y'.2, ?_⟩
          have h1 : y' ∈ c.supp := Set.mem_toFinset.mp hy'c
          have h2 : (⟨y, hy_eq ▸ y'.2⟩ : ↥((Astar : Set ↥(U : Set V))ᶜ)) = y' := Subtype.ext hy_eq
          exact h2.symm ▸ h1
        rcases (hMu_closed _ _ hxy).mpr hy_supp with ⟨hxA, hxc⟩
        exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_image.mpr ⟨⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, hxA⟩, Set.mem_toFinset.mpr hxc, rfl⟩)
      refine ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy_notD⟩⟩, hxy, fun z hz => ?_⟩
      exact Subtype.ext (congrArg (fun q : ↥(U : Set V) => q.1) (hy_uniq ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ hz))
    -- Count numUnmatched M_out = s - 1 (every unmatched vertex of Mu except u'.1 lies in U_out)!
    have hMout_unm : numUnmatched M_out = s - 1 := by
      unfold numUnmatched
      have hbij : (Finset.univ.filter (fun x : ↥(U_out : Set V) => x ∉ M_out.verts)).card =
                  ((Finset.univ.filter (fun x : ↥(U : Set V) => x ∉ Mu.verts)).erase u'.1).card := by
        refine Finset.card_bij (fun x _ => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) ?_ ?_ ?_
        · intro x hx
          have hxnotM : (⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ : ↥(U : Set V)) ∉ Mu.verts := (Finset.mem_filter.mp hx).2
          have hxneu : (⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ : ↥(U : Set V)) ≠ u'.1 := fun h =>
            (Finset.mem_sdiff.mp x.2).2 (Finset.mem_image.mpr ⟨u', Set.mem_toFinset.mpr hu'supp, (congrArg Subtype.val h).symm⟩)
          exact Finset.mem_erase.mpr ⟨hxneu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnotM⟩⟩
        · intro x₁ _ x₂ _ heq; exact Subtype.ext (congrArg (fun q : ↥(U : Set V) => q.1) heq)
        · intro y hy
          have hyneu : y ≠ u'.1 := (Finset.mem_erase.mp hy).1
          have hynotM : y ∉ Mu.verts := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
          have hynotD : y.1 ∉ D_V c := by
            intro hyD
            rcases Finset.mem_image.mp hyD with ⟨y', hy'c, hy'eq⟩
            have hy_eq : y'.1 = y := Subtype.ext hy'eq
            have hy'ne : y' ≠ u' := fun h => hyneu (hy_eq.symm.trans (congrArg Subtype.val h))
            exact hynotM (hy_eq ▸ hMu_cov y' (Set.mem_toFinset.mp hy'c) hy'ne)
          exact ⟨⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hynotD⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hynotM⟩, rfl⟩
      have hu'_in : u'.1 ∈ Finset.univ.filter (fun x : ↥(U : Set V) => x ∉ Mu.verts) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_notM⟩
      have hcard_Mu : (Finset.univ.filter (fun x : ↥(U : Set V) => x ∉ Mu.verts)).card = numUnmatched Mu := by
        unfold numUnmatched; convert rfl
      have hcard_out : (Finset.univ.filter (fun v : ↥(U_out : Set V) => v ∉ M_out.verts)).card =
                       (Finset.univ.filter (fun x : ↥(U_out : Set V) => x ∉ M_out.verts)).card := by
        congr 1
      exact hcard_out.trans (by rw [hbij, Finset.card_erase_of_mem hu'_in, hcard_Mu, hMu_unm])
    -- Color G[U_out] with ((U.card - (D_V c).card) + (s - 1)) / 2 colors, G[D_V c] with (D_V c).card / 2,
    -- and G[W] with J_W.card colors!
    rcases coloring_of_compl_matching hMout_match with ⟨cOut, _, _, _⟩
    have hDV_odd : Odd (D_V c).card := by
      have hinj : Function.Injective (fun x : ↥((Astar : Set ↥(U : Set V))ᶜ) => x.1.1) :=
        fun a b hab => Subtype.ext (Subtype.ext hab)
      have hcard_eq : (D_V c).card = c.supp.ncard := by
        rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_eq_toFinset_card']
      rw [hcard_eq]; exact hDstar_odd c hcD
    have hUout_card : Fintype.card ↥(U_out : Set V) = U.card - (D_V c).card := by
      rw [show Fintype.card ↥(U_out : Set V) = U_out.card from by simp]
      exact Finset.card_sdiff_of_subset (hDV_sub_U c)
    have hDV_le_U : (D_V c).card ≤ U.card := Finset.card_le_card (hDV_sub_U c)
    -- Combine cD (on D_V c) + cOut (on U_out) into a (J_U.card - 1)-coloring of G[U]!
    have hU_col_lt : Nonempty ((G.induce (U : Set V)).Coloring (Fin (J_U.card - 1))) := by
      have hsum_U_lt : (D_V c).card / 2 + (Fintype.card ↥(U_out : Set V) + numUnmatched M_out) / 2 ≤ J_U.card - 1 := by
        rw [hUout_card, hMout_unm]
        rcases hDV_odd with ⟨m, hm⟩
        omega
      refine ⟨mkColoring (fun x =>
        if hx : x.1 ∈ D_V c then ⟨(cD ⟨x.1, hx⟩).val, by have := (cD ⟨x.1, hx⟩).isLt; omega⟩
        else ⟨(D_V c).card / 2 + (cOut ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val, by
          have := (cOut ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).isLt; omega⟩) ?_⟩
      intro x y hxy hceq
      by_cases hx : x.1 ∈ D_V c <;> by_cases hy : y.1 ∈ D_V c
      · simp only [hx, hy, ↓reduceDIte] at hceq
        exact cD.valid (v := ⟨x.1, hx⟩) (w := ⟨y.1, hy⟩) hxy (Fin.ext (Fin.mk.inj hceq))
      · simp only [hx, hy, ↓reduceDIte] at hceq
        have := (cD ⟨x.1, hx⟩).isLt; have := Fin.mk.inj hceq; omega
      · simp only [hx, hy, ↓reduceDIte] at hceq
        have := (cD ⟨y.1, hy⟩).isLt; have := Fin.mk.inj hceq; omega
      · simp only [hx, hy, ↓reduceDIte] at hceq
        have heq : (cOut ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val =
                   (cOut ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).val := by have := Fin.mk.inj hceq; omega
        exact cOut.valid (v := ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
          (w := ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩) hxy (Fin.ext heq)
    -- Combine with J_W.card colors on W -> (k - 1)-coloring of G -> contradiction!
    let eW : ↥(J_W : Set (Fin k)) ≃ Fin J_W.card := Fintype.equivFinOfCardEq (by simp)
    have hW_col : Nonempty ((G.induce (W : Set V)).Coloring (Fin J_W.card)) := by
      refine ⟨mkColoring (fun w => eW ⟨c₀ w.1, ?_⟩) ?_⟩
      · have hw_notU : w.1 ∉ U := (Finset.mem_sdiff.mp w.2).2
        have : ¬ (cls (c₀ w.1)).card ≤ 2 := fun h =>
          hw_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro x y hxy hcol; exact c₀.valid hxy (Subtype.mk.inj (eW.injective hcol))
    have hJU_pos : 1 ≤ J_U.card := by omega
    exact hcrit.1 (colorable_mono (by omega) (colorable_add_of_partition U hU_col_lt hW_col))
  -- Step 5: Deduce A_V = ∅ (else G - A_V is (k - 1)-colorable, yielding a (k - 1)-coloring of G via Hall + FC)!
  have hAV_empty : A_V = ∅ := by
    by_contra hne
    have hAne : A_V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    rcases hAne with ⟨a₀, ha₀⟩
    have hGA_col : Nonempty ((G.induce ((Finset.univ \ A_V : Finset V) : Set V)).Coloring (Fin (k - 1))) := by
      rcases hcrit.2 a₀ with ⟨ca0⟩
      refine ⟨mkColoring (fun x => ca0 ⟨x.1, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp x.2).2 (h ▸ ha₀), Finset.mem_univ x.1⟩⟩) ?_⟩
      intro x y hxy hcol
      exact ca0.valid (v := ⟨x.1, _⟩) (w := ⟨y.1, _⟩) hxy hcol
    -- Partition V = Top ⊔ R where Top = A_V ∪ ⋃_{c ∈ Dstar} D_V c and R = V \ Top!
    set UnionD : Finset V := Dstar.biUnion D_V
    set Top : Finset V := A_V ∪ UnionD
    set R : Finset V := Finset.univ \ Top
    have hR_sub : R ⊆ Finset.univ \ A_V := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hA => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hA)⟩
    have hD_sub : ∀ c ∈ Dstar, D_V c ⊆ Finset.univ \ A_V := fun c _ v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp (hDV_disj_A c) hv⟩
    have hD_disj : ∀ c₁ ∈ Dstar, ∀ c₂ ∈ Dstar, c₁ ≠ c₂ → Disjoint (D_V c₁) (D_V c₂) := by
      intro c₁ _ c₂ _ hne'
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, hx12⟩
      have : x₁ = x₂ := Subtype.ext (Subtype.ext hx12.symm)
      rw [this] at hx₁
      have h1' := Set.mem_toFinset.mp hx₁
      have h2' := Set.mem_toFinset.mp hx₂
      rw [ConnectedComponent.mem_supp_iff] at h1' h2'
      exact hne' (h1'.symm.trans h2')
    have hRD_disj : ∀ c ∈ Dstar, Disjoint R (D_V c) := fun c hc => by
      rw [Finset.disjoint_left]; intro v hvR hvD
      exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hvD⟩))
    have hDV_odd : ∀ c ∈ Dstar, Odd (D_V c).card := by
      intro c hc
      have hinj : Function.Injective (fun x : ↥((Astar : Set ↥(U : Set V))ᶜ) => x.1.1) :=
        fun a b hab => Subtype.ext (Subtype.ext hab)
      have hcard_eq : (D_V c).card = c.supp.ncard := by
        rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_eq_toFinset_card']
      rw [hcard_eq]; exact hDstar_odd c hc
    let b : (delGraph H Astar).ConnectedComponent → ℕ := fun c => ((D_V c).card + 1) / 2
    have hb_pred : ∀ c ∈ Dstar, b c - 1 = (D_V c).card / 2 := by
      intro c hc; rcases hDV_odd c hc with ⟨m, hm⟩; dsimp only [b]; omega
    have hb_pos : ∀ c ∈ Dstar, 1 ≤ b c := by
      intro c hc; rcases hDV_odd c hc with ⟨m, hm⟩; dsimp only [b]; omega
    rcases colorable_rest_of_iterated_join hR_sub hD_sub hD_disj hRD_disj hfactB hb_pos
      (fun c hc => by rw [hb_pred c hc]; exact hfactC c hc) hGA_col with ⟨hsum_le, hR_col⟩
    -- Now color G[Top] with ∑ c ∈ Dstar, b c colors via Hall injection + factor-criticality!
    -- Build a matching M_top on (G.induce Top)ᶜ missing EXACTLY Dstar.card - Astar.card vertices!
    rcases hHall with ⟨fHall, hfHall_inj, hfHall_adj⟩
    let wa : ↥(Astar : Set ↥(U : Set V)) → ↥((Astar : Set ↥(U : Set V))ᶜ) :=
      fun a => Classical.choose (hfHall_adj a)
    have hwa_spec : ∀ a : ↥(Astar : Set ↥(U : Set V)), wa a ∈ (fHall a).1.supp ∧ H.Adj a.1 (wa a).1 :=
      fun a => Classical.choose_spec (hfHall_adj a)
    have hpiv_ex : ∀ c ∈ Dstar, ∃ w : ↥((Astar : Set ↥(U : Set V))ᶜ), w ∈ c.supp ∧
        (∀ a : ↥(Astar : Set ↥(U : Set V)), (fHall a).1 = c → w = wa a) := by
      intro c _
      by_cases hhit : ∃ a : ↥(Astar : Set ↥(U : Set V)), (fHall a).1 = c
      · rcases hhit with ⟨a, rfl⟩
        exact ⟨wa a, (hwa_spec a).1, fun a' ha' => by rw [hfHall_inj (Subtype.ext ha')]⟩
      · push Not at hhit
        rcases c.nonempty_supp with ⟨w, hw⟩
        exact ⟨w, hw, fun a ha => absurd ha (hhit a)⟩
    let piv : ∀ c ∈ Dstar, ↥((Astar : Set ↥(U : Set V))ᶜ) := fun c hc => Classical.choose (hpiv_ex c hc)
    have hpiv_spec : ∀ c (hc : c ∈ Dstar), piv c hc ∈ c.supp ∧
        (∀ a : ↥(Astar : Set ↥(U : Set V)), (fHall a).1 = c → piv c hc = wa a) :=
      fun c hc => Classical.choose_spec (hpiv_ex c hc)
    let PM : ∀ c (hc : c ∈ Dstar),
        (H.induce ((Subtype.val '' c.supp) \ {(piv c hc).1})).Subgraph :=
      fun c hc => Classical.choose (hDstar_fc c hc (piv c hc) (hpiv_spec c hc).1)
    have hPM_perf : ∀ c (hc : c ∈ Dstar), (PM c hc).IsPerfectMatching :=
      fun c hc => Classical.choose_spec (hDstar_fc c hc (piv c hc) (hpiv_spec c hc).1)
    -- Helper: map membership between D_V c and Subtype.val '' c.supp
    have hDV_iff : ∀ (c : (delGraph H Astar).ConnectedComponent) (v : V),
        v ∈ D_V c ↔ ∃ hv : v ∈ U, (⟨v, hv⟩ : ↥(U : Set V)) ∈ Subtype.val '' c.supp := by
      intro c v
      constructor
      · intro hv; rcases Finset.mem_image.mp hv with ⟨x, hxc, rfl⟩
        exact ⟨x.1.2, x, Set.mem_toFinset.mp hxc, rfl⟩
      · rintro ⟨hv, x, hxc, hxv⟩
        exact Finset.mem_image.mpr ⟨x, Set.mem_toFinset.mpr hxc, congrArg Subtype.val hxv⟩
    have hwa_in_DV : ∀ a : ↥(Astar : Set ↥(U : Set V)), (wa a).1.1 ∈ D_V (fHall a).1 :=
      fun a => Finset.mem_image.mpr ⟨wa a, Set.mem_toFinset.mpr (hwa_spec a).1, rfl⟩
    have hAV_disj_UnionD : Disjoint A_V UnionD := by
      rw [Finset.disjoint_right]; intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨c, _, hvc⟩
      exact Finset.disjoint_left.mp (hDV_disj_A c) hvc
    have hTop_eq : Top.card = Astar.card + ∑ c ∈ Dstar, (D_V c).card := by
      rw [Finset.card_union_of_disjoint hAV_disj_UnionD, Finset.card_map,
          Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne' => hD_disj c₁ hc₁ c₂ hc₂ hne')]
    -- Build M_top on (G.induce Top)ᶜ!
    let isMatchedTop : ↥(Top : Set V) → Prop := fun v =>
      v.1 ∈ A_V ∨
      ∃ (c : (delGraph H Astar).ConnectedComponent) (hc : c ∈ Dstar),
        (v.1 ∈ D_V c ∧ v.1 ≠ (piv c hc).1.1) ∨
        (∃ a : ↥(Astar : Set ↥(U : Set V)), (fHall a).1 = c ∧ v.1 = (wa a).1.1)
    let adjTop : ↥(Top : Set V) → ↥(Top : Set V) → Prop := fun x y =>
      (∃ a : ↥(Astar : Set ↥(U : Set V)), (x.1 = a.1.1 ∧ y.1 = (wa a).1.1) ∨ (y.1 = a.1.1 ∧ x.1 = (wa a).1.1)) ∨
      (∃ (c : (delGraph H Astar).ConnectedComponent) (hc : c ∈ Dstar),
        ∃ (hxU : x.1 ∈ U) (hyU : y.1 ∈ U)
          (hx : (⟨x.1, hxU⟩ : ↥(U : Set V)) ∈ (Subtype.val '' c.supp) \ {(piv c hc).1})
          (hy : (⟨y.1, hyU⟩ : ↥(U : Set V)) ∈ (Subtype.val '' c.supp) \ {(piv c hc).1}),
          (PM c hc).Adj ⟨⟨x.1, hxU⟩, hx⟩ ⟨⟨y.1, hyU⟩, hy⟩)
    let Mtop : ((G.induce (Top : Set V))ᶜ).Subgraph := {
      verts := {v : ↥(Top : Set V) | isMatchedTop v}
      Adj := adjTop
      adj_sub := by
        intro x y hxy
        rcases hxy with ⟨a, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨c, hc, hxU, hyU, hx, hy, hPM⟩
        · have hadj := (hwa_spec a).2
          exact ⟨fun heq => hadj.1 (Subtype.ext (hx.symm.trans ((congrArg Subtype.val heq).trans hy))),
                 fun hG => hadj.2 (by show G.Adj a.1.1 (wa a).1.1; rw [← hx, ← hy]; exact hG)⟩
        · have hadj := H.symm.symm _ _ (hwa_spec a).2
          exact ⟨fun heq => hadj.1 (Subtype.ext (hx.symm.trans ((congrArg Subtype.val heq).trans hy))),
                 fun hG => hadj.2 (by show G.Adj (wa a).1.1 a.1.1; rw [← hx, ← hy]; exact hG)⟩
        · have hadj : H.Adj ⟨x.1, hxU⟩ ⟨y.1, hyU⟩ := (PM c hc).adj_sub hPM
          exact ⟨fun heq => hadj.1 (Subtype.ext (congrArg (fun q : ↥(Top : Set V) => q.1) heq)), hadj.2⟩
      edge_vert := by
        intro x y hxy
        rcases hxy with ⟨a, ⟨hx, _⟩ | ⟨_, hx⟩⟩ | ⟨c, hc, hxU, _, hx, _, _⟩
        · exact Or.inl (hx ▸ Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)
        · exact Or.inr ⟨(fHall a).1, (fHall a).2, Or.inr ⟨a, rfl, hx⟩⟩
        · refine Or.inr ⟨c, hc, Or.inl ⟨(hDV_iff c x.1).mpr ⟨hxU, hx.1⟩, fun h => hx.2 (Subtype.ext h)⟩⟩
      symm := ⟨by
        intro x y hxy
        rcases hxy with ⟨a, h | h⟩ | ⟨c, hc, hxU, hyU, hx, hy, hPM⟩
        · exact Or.inl ⟨a, Or.inr h⟩
        · exact Or.inl ⟨a, Or.inl h⟩
        · exact Or.inr ⟨c, hc, hyU, hxU, hy, hx, (PM c hc).symm.symm _ _ hPM⟩⟩
    }
    have hMtop_match : Mtop.IsMatching := by
      have hwa_inj : Function.Injective (fun a : ↥(Astar : Set ↥(U : Set V)) => (wa a).1.1) := by
        intro a₁ a₂ heq
        have hc : (fHall a₁).1 = (fHall a₂).1 := by
          by_contra hne'
          dsimp only at heq
          exact Finset.disjoint_left.mp (hD_disj _ (fHall a₁).2 _ (fHall a₂).2 hne')
            (hwa_in_DV a₁) (by rw [heq]; exact hwa_in_DV a₂)
        exact hfHall_inj (Subtype.ext hc)
      intro v hv
      rcases hv with hvA | ⟨c, hcD, ⟨hvD, hvnep⟩ | ⟨a, rfl, hva⟩⟩
      · rcases Finset.mem_map.mp hvA with ⟨a, haA, hav⟩
        let a' : ↥(Astar : Set ↥(U : Set V)) := ⟨a, haA⟩
        have hwaTop : (wa a').1.1 ∈ Top := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(fHall a').1, (fHall a').2, hwa_in_DV a'⟩)
        refine ⟨⟨(wa a').1.1, hwaTop⟩, Or.inl ⟨a', Or.inl ⟨hav.symm, rfl⟩⟩, fun y hy => ?_⟩
        rcases hy with ⟨a'', ⟨h1, h2⟩ | ⟨_, h2⟩⟩ | ⟨c, hc, hxU, _, hx, _, _⟩
        · have : a'' = a' := Subtype.ext (Subtype.ext (h1.symm.trans hav.symm))
          exact Subtype.ext (h2.trans (by rw [this]))
        · exact absurd (h2 ▸ hvA) (Finset.disjoint_left.mp (hDV_disj_A (fHall a'').1) (hwa_in_DV a''))
        · exact absurd hvA (Finset.disjoint_left.mp (hDV_disj_A c) ((hDV_iff c v.1).mpr ⟨hxU, hx.1⟩))
      · rcases (hDV_iff c v.1).mp hvD with ⟨hvU, hvsupp⟩
        have hv_mem : (⟨v.1, hvU⟩ : ↥(U : Set V)) ∈ (Subtype.val '' c.supp) \ {(piv c hcD).1} :=
          ⟨hvsupp, fun h => hvnep (congrArg Subtype.val h)⟩
        rcases (hPM_perf c hcD).1 ((hPM_perf c hcD).2 ⟨⟨v.1, hvU⟩, hv_mem⟩) with ⟨y, hvy, hy_uniq⟩
        have hyTop : y.1.1 ∈ Top := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨c, hcD, (hDV_iff c y.1.1).mpr ⟨y.1.2, y.2.1⟩⟩)
        refine ⟨⟨y.1.1, hyTop⟩, Or.inr ⟨c, hcD, hvU, y.1.2, hv_mem, y.2, hvy⟩, fun z hz => ?_⟩
        rcases hz with ⟨a, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨c', hc', hzU1, hzU2, hz1, hz2, hPM'⟩
        · exact absurd (h1 ▸ Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩) (Finset.disjoint_left.mp (hDV_disj_A c) hvD)
        · have hcf : (fHall a).1 = c := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hD_disj _ (fHall a).2 _ hcD hne') (h2 ▸ hwa_in_DV a) hvD
          have hpiv_eq := (hpiv_spec c hcD).2 a hcf
          exact absurd (h2.trans (congrArg (fun x => x.1.1) hpiv_eq).symm) hvnep
        · have hcc' : c' = c := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hD_disj c' hc' c hcD hne') ((hDV_iff c' v.1).mpr ⟨hzU1, hz1.1⟩) hvD
          subst hcc'
          exact Subtype.ext (congrArg (fun q => q.1.1) (hy_uniq ⟨⟨z.1, hzU2⟩, hz2⟩ hPM'))
      · have haTop : a.1.1 ∈ Top := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)
        refine ⟨⟨a.1.1, haTop⟩, Or.inl ⟨a, Or.inr ⟨rfl, hva⟩⟩, fun y hy => ?_⟩
        rcases hy with ⟨a', ⟨h1, _⟩ | ⟨h1, h2⟩⟩ | ⟨c', hc', hxU, _, hx, _, _⟩
        · exact absurd (h1 ▸ Finset.mem_map.mpr ⟨a'.1, a'.2, rfl⟩)
            (Finset.disjoint_left.mp (hDV_disj_A (fHall a).1) (hva ▸ hwa_in_DV a))
        · have : a' = a := hwa_inj (h2.symm.trans hva)
          exact Subtype.ext (h1.trans (by rw [this]))
        · have hcf : (fHall a).1 = c' := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hD_disj _ (fHall a).2 c' hc' hne')
              (hva ▸ hwa_in_DV a) ((hDV_iff c' v.1).mpr ⟨hxU, hx.1⟩)
          have hpiv_eq := (hpiv_spec c' hc').2 a hcf
          exact False.elim (hx.2 (Set.mem_singleton_iff.mpr (Subtype.ext (hva.trans (congrArg (fun x => x.1.1) hpiv_eq).symm))))
    -- Count numUnmatched Mtop ≤ Dstar.card - Astar.card!
    have hMtop_unm_le : numUnmatched Mtop ≤ Dstar.card - Astar.card := by
      unfold numUnmatched
      let FreeD : Finset (delGraph H Astar).ConnectedComponent :=
        Dstar \ Finset.univ.image (fun a : ↥(Astar : Set ↥(U : Set V)) => (fHall a).1)
      have hFreeD_card : FreeD.card = Dstar.card - Astar.card := by
        have hsub : Finset.univ.image (fun a : ↥(Astar : Set ↥(U : Set V)) => (fHall a).1) ⊆ Dstar :=
          fun c hc => by rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩; exact (fHall a).2
        have hinj : Function.Injective (fun a : ↥(Astar : Set ↥(U : Set V)) => (fHall a).1) :=
          fun a₁ a₂ h => hfHall_inj (Subtype.ext h)
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ]
        simp
      rw [← hFreeD_card]
      -- Every unmatched vertex v ∈ Top must equal (piv c hc).1.1 for a unique c ∈ FreeD!
      have hunm_in : ∀ v : ↥(Top : Set V), v ∉ Mtop.verts →
          ∃ c ∈ FreeD, ∃ hc : c ∈ Dstar, v.1 = (piv c hc).1.1 := by
        intro v hvnotM
        have hvnotA : v.1 ∉ A_V := fun h => hvnotM (Or.inl h)
        have hvUn : v.1 ∈ UnionD := by
          rcases Finset.mem_union.mp v.2 with h | h; exact absurd h hvnotA; exact h
        rcases Finset.mem_biUnion.mp hvUn with ⟨c, hcD, hvDc⟩
        have hveq : v.1 = (piv c hcD).1.1 := by
          by_contra hne'; exact hvnotM (Or.inr ⟨c, hcD, Or.inl ⟨hvDc, hne'⟩⟩)
        have hcnotImg : c ∉ Finset.univ.image (fun a : ↥(Astar : Set ↥(U : Set V)) => (fHall a).1) := by
          intro himg; rcases Finset.mem_image.mp himg with ⟨a, _, hfa⟩
          have hpiv_eq := (hpiv_spec c hcD).2 a hfa
          exact hvnotM (Or.inr ⟨c, hcD, Or.inr ⟨a, hfa, hveq.trans (congrArg (fun x => x.1.1) hpiv_eq)⟩⟩)
        exact ⟨c, Finset.mem_sdiff.mpr ⟨hcD, hcnotImg⟩, hcD, hveq⟩
      let UnmTop : Finset ↥(Top : Set V) := Finset.univ.filter (fun v : ↥(Top : Set V) => v ∉ Mtop.verts)
      let gUnm : ↥(UnmTop : Set ↥(Top : Set V)) →
          ↥(FreeD : Set (delGraph H Astar).ConnectedComponent) := fun v =>
        ⟨Classical.choose (hunm_in v.1 (Finset.mem_filter.mp (Finset.mem_coe.mp v.2)).2),
         (Classical.choose_spec (hunm_in v.1 (Finset.mem_filter.mp (Finset.mem_coe.mp v.2)).2)).1⟩
      have hgUnm_inj : Function.Injective gUnm := by
        intro v₁ v₂ heq
        have hc : (gUnm v₁).1 = (gUnm v₂).1 := congrArg Subtype.val heq
        rcases (Classical.choose_spec (hunm_in v₁.1 (Finset.mem_filter.mp (Finset.mem_coe.mp v₁.2)).2)).2 with ⟨hc1, hv1⟩
        rcases (Classical.choose_spec (hunm_in v₂.1 (Finset.mem_filter.mp (Finset.mem_coe.mp v₂.2)).2)).2 with ⟨hc2, hv2⟩
        have h_piv_eq : ∀ {c₁ c₂ : (delGraph H Astar).ConnectedComponent} (h1 : c₁ ∈ Dstar) (h2 : c₂ ∈ Dstar),
            c₁ = c₂ → piv c₁ h1 = piv c₂ h2 := by rintro c₁ _ h1 h2 rfl; rfl
        have hv12 : v₁.1.1 = v₂.1.1 := by rw [hv1, hv2, h_piv_eq hc1 hc2 hc]
        exact Subtype.ext (Subtype.ext hv12)
      have hle := Fintype.card_le_of_injective gUnm hgUnm_inj
      have hle' : UnmTop.card ≤ FreeD.card := by simpa using hle
      refine le_trans (le_of_eq ?_) hle'
      congr 1; ext x; simp only [UnmTop, Finset.mem_filter, Finset.mem_univ, true_and]
    -- Apply coloring_of_compl_matching to Mtop!
    rcases coloring_of_compl_matching hMtop_match with ⟨cTop, _, _, _⟩
    have hTop_colors_le : (Fintype.card ↥(Top : Set V) + numUnmatched Mtop) / 2 ≤ ∑ c ∈ Dstar, b c := by
      have hcardTop : Fintype.card ↥(Top : Set V) = Top.card := by simp
      have hsum_b : 2 * ∑ c ∈ Dstar, b c = ∑ c ∈ Dstar, (D_V c).card + Dstar.card := by
        rw [Finset.mul_sum]
        have h1 : ∑ c ∈ Dstar, (2 * b c) = ∑ c ∈ Dstar, ((D_V c).card + 1) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rcases hDV_odd c hc with ⟨m, hm⟩; dsimp only [b]; omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hAstar_le : Astar.card ≤ Dstar.card := by omega
      rw [hcardTop, hTop_eq]
      omega
    have hTop_col : Nonempty ((G.induce (Top : Set V)).Coloring (Fin (∑ c ∈ Dstar, b c))) :=
      colorable_mono hTop_colors_le ⟨cTop⟩
    -- Combine Top + R (= Finset.univ \ Top) -> (k - 1)-coloring of G -> contradiction!
    have hG_col := colorable_add_of_partition Top hTop_col hR_col
    exact hcrit.1 (colorable_mono (by omega) hG_col)
  -- Step 6: Since A_V = ∅ and |Dstar| = s ≥ 2, pick any c₁ ∈ Dstar -> B := D_V c₁ is a nontrivial join cut!
  have hDstar_ge2 : 2 ≤ Dstar.card := by
    have hAstar0 : Astar.card = 0 := by
      have : A_V.card = 0 := by rw [hAV_empty]; rfl
      simpa [A_V] using this
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < Dstar.card) with ⟨c₁, hc₁, c₂, hc₂, hc12⟩
  refine ⟨D_V c₁, ?_, ?_, ?_⟩
  · rcases c₁.nonempty_supp with ⟨x₁, hx₁⟩
    exact ⟨x₁.1.1, Finset.mem_image.mpr ⟨x₁, Set.mem_toFinset.mpr hx₁, rfl⟩⟩
  · rcases c₂.nonempty_supp with ⟨x₂, hx₂⟩
    refine ⟨x₂.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
    rcases Finset.mem_image.mp hmem with ⟨y, hyc1, hyx2⟩
    have hy_eq : y = x₂ := Subtype.ext (Subtype.ext hyx2)
    rw [hy_eq] at hyc1
    have h1 := Set.mem_toFinset.mp hyc1
    rw [ConnectedComponent.mem_supp_iff] at h1 hx₂
    exact hc12 (h1.symm.trans hx₂)
  · intro u hu v hv
    exact hfactB c₁ hc₁ u hu v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by rw [hAV_empty]; exact Finset.notMem_empty v⟩) hv

/-- **GALLAI'S THEOREM (1963) — Connected Complement Lower Bound:**
Every `k`-vertex-critical finite graph (`k ≥ 2`) whose complement is connected (equivalently,
admits no nontrivial complete join cut) has at least `2k - 1` vertices. -/
theorem gallai_card_ge_of_critical_connected_compl {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hcrit : IsVertexCritical G k)
    (hnojoin : ∀ B : Finset V, B.Nonempty → (Finset.univ \ B).Nonempty → ¬ IsJoinCut G B) :
    2 * k - 1 ≤ Fintype.card V := by
  by_contra hlt
  rcases gallai_join_of_critical_le hk hcrit (by omega) with ⟨B, hBne, hCne, hcut⟩
  exact hnojoin B hBne hCne hcut

/-- **Corollary for `JSP-000509` (Tihany `(4, 4)`):**
Every 7-vertex-critical graph on `≤ 12` vertices is a nontrivial complete join `G = G[B] + G[V \ B]`. -/
theorem seven_critical_le_12_is_join {G : SimpleGraph V}
    (hcrit : IsVertexCritical G 7) (hcard : Fintype.card V ≤ 12) :
    ∃ B : Finset V, B.Nonempty ∧ (Finset.univ \ B).Nonempty ∧ IsJoinCut G B :=
  gallai_join_of_critical_le (by decide) hcrit (by omega)

end GallaiCritical

#print axioms GallaiCritical.gallai_join_of_critical_le
#print axioms GallaiCritical.gallai_card_ge_of_critical_connected_compl
#print axioms GallaiCritical.seven_critical_le_12_is_join

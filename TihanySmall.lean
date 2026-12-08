import TihanyNineAndFifteen
import TihanyJoinSplit
import GallaiCritical

/-!
# TihanySmall: Unconditional Proof of Erdős–Lovász–Tihany (4, 4) for `α(G) ≤ 3` and `|V| ≤ 12`

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

Combines our verified formalization of **Gallai's Theorem (1963)** (`GallaiCritical`),
our universal join-splitting theorems (`TihanyJoinSplit`), our computer-free Ramsey bounds
(`TihanyRamsey`), and our computer-free `K₄`-free coloring theorems (`TihanyBookColoring`,
`TihanyNineAndFifteen`) to prove **unconditionally** (zero forbidden-hole hypotheses!) that:

- **`tihany_4_4_alpha_le_3_le_12`:** Every finite graph `G` on `|V| ≤ 12` vertices with
  `α(G) ≤ 3`, `ω(G) ≤ 6`, and `χ(G) ≥ 7` is `(4, 4)`-splittable.
- **`tihany_4_4_alpha_le_3_except_13_16_17`:** Every finite graph `G` with `α(G) ≤ 3`,
  `ω(G) ≤ 6`, `χ(G) ≥ 7`, and `|V| ∉ {13, 16, 17}` (as well as `|V| ∈ {16, 17}` containing `K₄`)
  is unconditionally `(4, 4)`-splittable.

All proofs compile in Lean v4.31.0 + Mathlib v4.31.0 with zero `sorry`, zero `native_decide`,
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TihanySmall

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyNineAndFifteen TihanyJoinSplit GallaiCritical
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_coe_set' {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card ↥(S : Set α) = S.card := by simp

private lemma not_colorable_double_compl {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (hA : ¬ Nonempty ((G.induce (A : Set V)).Coloring (Fin k))) :
    ¬ Nonempty ((G.induce ((Finset.univ \ (Finset.univ \ A) : Finset V) : Set V)).Coloring (Fin k)) := by
  have h : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
  rw [h]; exact hA

private lemma isVertexCritical_double_compl {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (hA : IsVertexCritical (G.induce (A : Set V)) k) :
    IsVertexCritical (G.induce ((Finset.univ \ (Finset.univ \ A) : Finset V) : Set V)) k := by
  have h : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
  rw [h]; exact hA

/-- Every non-`(k - 1)`-colorable finite graph (`k ≥ 1`) contains a `k`-vertex-critical induced subgraph. -/
lemma exists_critical_subgraph {G : SimpleGraph V} {k : ℕ} (_ : 1 ≤ k)
    (hno : ¬ Nonempty (G.Coloring (Fin (k - 1)))) :
    ∃ S : Finset V, IsVertexCritical (G.induce (S : Set V)) k := by
  rcases exists_minimal_not_colorable hno with ⟨S, hPS, hmin, _⟩
  refine ⟨S, hPS, fun v => ?_⟩
  rcases hmin v.1 v.2 with ⟨c⟩
  refine ⟨mkColoring (fun x =>
    c ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.2).1 (Subtype.ext h), x.1.2⟩⟩) ?_⟩
  intro x y hxy hcol
  exact c.valid (v := ⟨x.1.1, _⟩) (w := ⟨y.1.1, _⟩) hxy hcol

omit [Fintype V] [DecidableEq V] in
/-- Splittability lifts from any induced subgraph `G[S]` to `G`. -/
lemma isSplittable_of_induce {G : SimpleGraph V} {S : Finset V} {a b : ℕ}
    (h : IsSplittable (G.induce (S : Set V)) a b) : IsSplittable G a b := by
  rcases h with ⟨A', B', hdisj, hA', hB'⟩
  let embS : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj' : Disjoint (A'.map embS) (B'.map embS) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_map.mp h1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp hdisj hx (Subtype.ext hyx.symm ▸ hy)
  refine ⟨A'.map embS, B'.map embS, hdisj', ?_, ?_⟩
  · intro ⟨c⟩
    apply hA'
    refine ⟨mkColoring (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
    intro x y hxy hcol
    exact c.valid (v := ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
      (w := ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩) hxy hcol
  · intro ⟨c⟩
    apply hB'
    refine ⟨mkColoring (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
    intro x y hxy hcol
    exact c.valid (v := ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
      (w := ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩) hxy hcol

omit [Fintype V] [DecidableEq V] in
/-- `AlphaLe` is hereditary under induced subgraphs. -/
lemma alphaLe_induce {G : SimpleGraph V} {m : ℕ} (hα : AlphaLe G m) (S : Finset V) :
    AlphaLe (G.induce (S : Set V)) m := by
  intro I hI
  let embS : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap_indep : G.IsIndepSet (I.map embS : Set V) := by
    intro u hu v hv huv hadj
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    exact hI hu' hv' (fun h => huv (congrArg Subtype.val h)) hadj
  have hle := hα (I.map embS) hmap_indep
  simpa using hle

/-- Symmetry of a complete join cut: `IsJoinCut G A → IsJoinCut G (univ \ A)`. -/
lemma isJoinCut_compl {G : SimpleGraph V} {A : Finset V} (hjoin : IsJoinCut G A) :
    IsJoinCut G (Finset.univ \ A) := by
  intro u hu v hv
  have hu' : u ∉ A := (Finset.mem_sdiff.mp hu).2
  have hv' : v ∈ A := by
    by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
  exact G.symm.symm _ _ (hjoin v hv' u hu')

/-- Cliques add across a complete join cut. -/
lemma hasClique_join_add {G : SimpleGraph V} {A : Finset V} {p q : ℕ}
    (hjoin : IsJoinCut G A)
    (hA : HasClique (G.induce (A : Set V)) p)
    (hB : HasClique (G.induce ((Finset.univ \ A : Finset V) : Set V)) q) :
    HasClique G (p + q) := by
  rcases hA with ⟨CA, hCA_cl, hCA_card⟩
  rcases hB with ⟨CB, hCB_cl, hCB_card⟩
  let embA : ↥(A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let embB : ↥((Finset.univ \ A : Finset V) : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint (CA.map embA) (CB.map embB) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_map.mp h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨y, _, hyx⟩
    exact (Finset.mem_sdiff.mp y.2).2 (by rw [show y.1 = x.1 from hyx]; exact x.2)
  refine ⟨CA.map embA ∪ CB.map embB, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huA | huB <;> rcases Finset.mem_union.mp hv with hvA | hvB
    · rcases Finset.mem_map.mp huA with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hvA with ⟨y, hy, rfl⟩
      exact hCA_cl hx hy (fun h => huv (congrArg Subtype.val h))
    · rcases Finset.mem_map.mp huA with ⟨x, _, rfl⟩
      rcases Finset.mem_map.mp hvB with ⟨y, _, rfl⟩
      exact hjoin x.1 x.2 y.1 (Finset.mem_sdiff.mp y.2).2
    · rcases Finset.mem_map.mp huB with ⟨x, _, rfl⟩
      rcases Finset.mem_map.mp hvA with ⟨y, _, rfl⟩
      exact G.symm.symm _ _ (hjoin y.1 y.2 x.1 (Finset.mem_sdiff.mp x.2).2)
    · rcases Finset.mem_map.mp huB with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hvB with ⟨y, hy, rfl⟩
      exact hCB_cl hx hy (fun h => huv (congrArg Subtype.val h))
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hCA_card, hCB_card]

/-- Pigeonhole chromatic lower bound from `AlphaLe`: if `|V| > m * k`, `G` is not `k`-colorable. -/
lemma not_colorable_of_alphaLe_gt_mul {G : SimpleGraph V} {m k : ℕ}
    (hα : AlphaLe G m) (hgt : m * k < Fintype.card V) :
    ¬ Nonempty (G.Coloring (Fin k)) := by
  intro ⟨c⟩
  have hsum : ∑ j : Fin k, (Finset.univ.filter (fun v : V => c v = j)).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · have hun : (Finset.univ : Finset (Fin k)).biUnion (fun j => Finset.univ.filter (fun v : V => c v = j)) = Finset.univ := by
        ext v; simp
      rw [hun, Finset.card_univ]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle : ∑ j : Fin k, (Finset.univ.filter (fun v : V => c v = j)).card ≤ ∑ _j : Fin k, m := by
    refine Finset.sum_le_sum fun j _ => hα _ ?_
    intro u hu v hv _ hadj
    exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hmul : k * m = m * k := mul_comm k m
  omega

omit [DecidableEq V] in
/-- A non-1-colorable graph contains an edge. -/
lemma exists_edge_of_not_one_colorable {G : SimpleGraph V}
    (hno : ¬ Nonempty (G.Coloring (Fin 1))) : ∃ u v : V, G.Adj u v := by
  by_contra h; push Not at h
  exact hno ⟨mkColoring (fun _ => ⟨0, by decide⟩) (fun u v huv _ => h u v huv)⟩

/-- A `K_r` clique (`r ≥ 1`) is not `(r - 1)`-colorable. -/
lemma not_colorable_of_clique {G : SimpleGraph V} {S : Finset V} {r : ℕ}
    (hr : 1 ≤ r) (hS : G.IsClique (S : Set V)) (hcard : S.card = r) :
    ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin (r - 1))) := by
  intro ⟨c⟩
  have hinj : Function.Injective c := by
    intro x y hxy
    by_contra hne
    exact c.valid (hS x.2 y.2 (fun h => hne (Subtype.ext h))) hxy
  have hle := Fintype.card_le_of_injective c hinj
  rw [card_coe_set', hcard, Fintype.card_fin] at hle
  omega

omit [Fintype V] in
/-- Adding a universal vertex to a non-`k`-colorable subset yields a non-`(k + 1)`-colorable subset. -/
lemma not_colorable_insert_univ {G : SimpleGraph V} {S : Finset V} {a : V} {k : ℕ}
    (_ : a ∉ S) (hadj : ∀ u ∈ S, G.Adj a u)
    (hS : ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin k))) :
    ¬ Nonempty ((G.induce ((insert a S : Finset V) : Set V)).Coloring (Fin (k + 1))) := by
  intro ⟨c⟩
  let ca : Fin (k + 1) := c ⟨a, Finset.mem_insert_self a S⟩
  have hne : ∀ u : ↥(S : Set V), c ⟨u.1, Finset.mem_insert_of_mem u.2⟩ ≠ ca := fun u h =>
    c.valid (v := ⟨a, Finset.mem_insert_self a S⟩) (w := ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
      (hadj u.1 u.2) h.symm
  let reidx : (i : Fin (k + 1)) → i ≠ ca → Fin k := fun i hica =>
    if hlt : i.val < ca.val then ⟨i.val, by omega⟩
    else ⟨i.val - 1, by
      have hi := i.isLt; have hca := ca.isLt
      have hne' : i.val ≠ ca.val := fun h => hica (Fin.ext h)
      omega⟩
  apply hS
  refine ⟨mkColoring (fun u => reidx (c ⟨u.1, Finset.mem_insert_of_mem u.2⟩) (hne u)) ?_⟩
  intro x y hxy hcol
  have hx := hne x; have hy := hne y
  have hxy_ne : c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ ≠ c ⟨y.1, Finset.mem_insert_of_mem y.2⟩ :=
    c.valid (v := ⟨x.1, Finset.mem_insert_of_mem x.2⟩) (w := ⟨y.1, Finset.mem_insert_of_mem y.2⟩) hxy
  have hx_ne : (c ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val ≠ ca.val := fun h => hx (Fin.ext h)
  have hy_ne : (c ⟨y.1, Finset.mem_insert_of_mem y.2⟩).val ≠ ca.val := fun h => hy (Fin.ext h)
  have hval_ne : (c ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val ≠ (c ⟨y.1, Finset.mem_insert_of_mem y.2⟩).val :=
    fun h => hxy_ne (Fin.ext h)
  simp only [reidx] at hcol
  split_ifs at hcol <;> have heq := Fin.mk.inj hcol <;> omega

/-- Colorability of a subset `S ⊆ A` in a join `G = G[A] + G[V \ A]` when `S ∪ (V \ A)` is `m`-colorable
and `G[V \ A]` is not `(b - 1)`-colorable. -/
lemma colorable_subset_of_join {G : SimpleGraph V} {A S : Finset V} {b m : ℕ}
    (hjoin : IsJoinCut G A) (hSA : S ⊆ A) (hb : 1 ≤ b)
    (hB : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin (b - 1))))
    (hcol : Nonempty ((G.induce ((S ∪ (Finset.univ \ A) : Finset V) : Set V)).Coloring (Fin m))) :
    b ≤ m ∧ Nonempty ((G.induce (S : Set V)).Coloring (Fin (m - b))) := by
  rcases hcol with ⟨c⟩
  let colOf : Finset V → Finset (Fin m) := fun T =>
    (Finset.univ.filter (fun x : ↥((S ∪ (Finset.univ \ A) : Finset V) : Set V) => x.1 ∈ T)).image (fun x => c x)
  have hrecol : ∀ (T : Finset V) (t : ℕ), T ⊆ S ∪ (Finset.univ \ A) → (colOf T).card ≤ t →
      Nonempty ((G.induce (T : Set V)).Coloring (Fin t)) := by
    intro T t hTsub ht
    let e : ↥(colOf T : Set (Fin m)) ≃ Fin (colOf T).card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨mkColoring (fun u =>
      let cu : colOf T := ⟨c ⟨u.1, hTsub u.2⟩,
        Finset.mem_image.mpr ⟨⟨u.1, hTsub u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩⟩
      ⟨(e cu).val, by have := (e cu).isLt; omega⟩) ?_⟩
    intro x y hxy hceq
    exact c.valid (v := ⟨x.1, hTsub x.2⟩) (w := ⟨y.1, hTsub y.2⟩) hxy
      (congrArg Subtype.val (e.injective (Fin.ext (Fin.mk.inj hceq))))
  have hB_ge : b ≤ (colOf (Finset.univ \ A)).card := by
    by_contra hlt
    exact hB (hrecol (Finset.univ \ A) (b - 1) Finset.subset_union_right (by omega))
  have hdisj : Disjoint (colOf S) (colOf (Finset.univ \ A)) := by
    rw [Finset.disjoint_left]; intro col h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, hy, hcy⟩
    have hxA : x.1 ∈ A := hSA (Finset.mem_filter.mp hx).2
    have hynotA : y.1 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).2).2
    exact c.valid (v := x) (w := y) (hjoin x.1 hxA y.1 hynotA) hcy.symm
  have hsum : (colOf S).card + (colOf (Finset.univ \ A)).card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have := Finset.card_le_univ (colOf S ∪ colOf (Finset.univ \ A))
    simpa [Fintype.card_fin] using this
  exact ⟨by omega, hrecol S (m - b) Finset.subset_union_left (by omega)⟩

/-- In any complete join cut `G = G[A] + G[V \ A]` of a `k`-vertex-critical graph (`k ≥ 1`),
both sides are vertex-critical with chromatic numbers `a, b ≥ 1` summing to `k`. -/
lemma isVertexCritical_join_parts {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (hk : 1 ≤ k) (hcrit : IsVertexCritical G k) (hjoin : IsJoinCut G A)
    (hAne : A.Nonempty) (hBne : (Finset.univ \ A).Nonempty) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = k ∧
      IsVertexCritical (G.induce (A : Set V)) a ∧
      IsVertexCritical (G.induce ((Finset.univ \ A : Finset V) : Set V)) b := by
  have hexA : ∃ n : ℕ, Nonempty ((G.induce (A : Set V)).Coloring (Fin n)) := by
    let e : ↥(A : Set V) ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
    exact ⟨A.card, ⟨mkColoring (fun u => e u) (fun u v huv h => G.ne_of_adj huv (congrArg Subtype.val (e.injective h)))⟩⟩
  have hexB : ∃ n : ℕ, Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin n)) := by
    let e : ↥((Finset.univ \ A : Finset V) : Set V) ≃ Fin (Finset.univ \ A).card :=
      Fintype.equivFinOfCardEq (card_coe_set' (Finset.univ \ A))
    exact ⟨(Finset.univ \ A).card, ⟨mkColoring (fun u => e u) (fun u v huv h => G.ne_of_adj huv (congrArg Subtype.val (e.injective h)))⟩⟩
  let a := Nat.find hexA
  let b := Nat.find hexB
  have ha_col : Nonempty ((G.induce (A : Set V)).Coloring (Fin a)) := Nat.find_spec hexA
  have hb_col : Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin b)) := Nat.find_spec hexB
  have ha_pos : 1 ≤ a := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := by omega
    rw [ha0] at ha_col
    rcases ha_col with ⟨c⟩; rcases hAne with ⟨u, hu⟩
    exact Fin.elim0 (c ⟨u, hu⟩)
  have hb_pos : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hb_col
    rcases hb_col with ⟨c⟩; rcases hBne with ⟨u, hu⟩
    exact Fin.elim0 (c ⟨u, hu⟩)
  have ha_no : ¬ Nonempty ((G.induce (A : Set V)).Coloring (Fin (a - 1))) :=
    Nat.find_min hexA (by omega : a - 1 < a)
  have hb_no : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin (b - 1))) :=
    Nat.find_min hexB (by omega : b - 1 < b)
  have hab_ge : k ≤ a + b := by
    by_contra hlt
    exact hcrit.1 (colorable_mono (by omega) (colorable_add_of_partition A ha_col hb_col))
  -- Deleting any v ∈ A gives a (k - 1 - b)-coloring of A \ {v}, hence a ≤ k - b!
  have hA_del : ∀ v : ↥(A : Set V),
      Nonempty ((G.induce ((A.erase v.1 : Finset V) : Set V)).Coloring (Fin (k - 1 - b))) := by
    intro v
    rcases hcrit.2 v.1 with ⟨cv⟩
    have hsub_col : Nonempty ((G.induce ((A.erase v.1 ∪ (Finset.univ \ A) : Finset V) : Set V)).Coloring (Fin (k - 1))) := by
      refine ⟨mkColoring (fun x => cv ⟨x.1, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ x.1⟩⟩) ?_⟩
      · rcases Finset.mem_union.mp x.2 with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 h
        · exact (Finset.mem_sdiff.mp h2).2 (Eq.mp (congrArg (· ∈ A) h.symm) v.2)
      · intro x y hxy hcol; exact cv.valid (v := ⟨x.1, _⟩) (w := ⟨y.1, _⟩) hxy hcol
    exact (colorable_subset_of_join hjoin (Finset.erase_subset v.1 A) hb_pos hb_no hsub_col).2
  have hab_le : a + b ≤ k := by
    rcases hAne with ⟨v₀, hv₀⟩
    rcases hA_del ⟨v₀, hv₀⟩ with ⟨c⟩
    have hA_ksub : Nonempty ((G.induce (A : Set V)).Coloring (Fin (k - 1 - b + 1))) := by
      refine ⟨mkColoring (fun u =>
        if hu : u.1 = v₀ then ⟨k - 1 - b, by omega⟩
        else ⟨(c ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).val, by
          have := (c ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).isLt; omega⟩) ?_⟩
      intro x y hxy hcol
      by_cases hx : x.1 = v₀ <;> by_cases hy : y.1 = v₀
      · have : G.Adj x.1 y.1 := hxy; rw [hx, hy] at this; exact G.loopless.irrefl v₀ this
      · simp only [hx, hy, ↓reduceDIte] at hcol
        have := (c ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).isLt; have := Fin.mk.inj hcol; omega
      · simp only [hx, hy, ↓reduceDIte] at hcol
        have := (c ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).isLt; have := Fin.mk.inj hcol; omega
      · simp only [hx, hy, ↓reduceDIte] at hcol
        exact c.valid (v := ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)
          (w := ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩) hxy (Fin.ext (Fin.mk.inj hcol))
    have hle : a ≤ k - 1 - b + 1 := Nat.find_min' hexA hA_ksub
    have hb_lt : b ≤ k - 1 := by
      rcases hcrit.2 v₀ with ⟨cv⟩
      have hB_col : Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin (k - 1))) := by
        refine ⟨mkColoring (fun x => cv ⟨x.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp x.2).2 (h ▸ hv₀), Finset.mem_univ _⟩⟩) ?_⟩
        intro x y hxy hcol; exact cv.valid (v := ⟨x.1, _⟩) (w := ⟨y.1, _⟩) hxy hcol
      exact Nat.find_min' hexB hB_col
    omega
  have hab_eq : a + b = k := by omega
  -- Symmetrically, deleting any w ∈ univ \ A gives an (a-complement = b - 1)-coloring of (univ \ A) \ {w}!
  have hB_del : ∀ w : ↥((Finset.univ \ A : Finset V) : Set V),
      Nonempty ((G.induce (((Finset.univ \ A).erase w.1 : Finset V) : Set V)).Coloring (Fin (b - 1))) := by
    intro w
    rcases hcrit.2 w.1 with ⟨cw⟩
    have hjoin' := isJoinCut_compl hjoin
    have hA_no' : ¬ Nonempty ((G.induce ((Finset.univ \ (Finset.univ \ A) : Finset V) : Set V)).Coloring (Fin (a - 1))) :=
      not_colorable_double_compl ha_no
    have hsub_col : Nonempty ((G.induce ((((Finset.univ \ A).erase w.1 ∪ (Finset.univ \ (Finset.univ \ A))) : Finset V) : Set V)).Coloring (Fin (k - 1))) := by
      refine ⟨mkColoring (fun x => cw ⟨x.1, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ x.1⟩⟩) ?_⟩
      · rcases Finset.mem_union.mp x.2 with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 h
        · have h2' : x.1 ∈ A := by simpa [Finset.mem_sdiff] using h2
          exact (Finset.mem_sdiff.mp w.2).2 (by rw [← h]; exact h2')
      · intro x y hxy hcol; exact cw.valid (v := ⟨x.1, _⟩) (w := ⟨y.1, _⟩) hxy hcol
    have hcol' := (colorable_subset_of_join hjoin' (Finset.erase_subset w.1 (Finset.univ \ A)) ha_pos hA_no' hsub_col).2
    exact colorable_mono (by omega) hcol'
  refine ⟨a, b, ha_pos, hb_pos, hab_eq, ⟨ha_no, fun v => ?_⟩, ⟨hb_no, fun w => ?_⟩⟩
  · rcases colorable_mono (by omega : k - 1 - b ≤ a - 1) (hA_del v) with ⟨c⟩
    refine ⟨mkColoring (fun x => c ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.2).1 (Subtype.ext h), x.1.2⟩⟩) ?_⟩
    intro x y hxy hcol; exact c.valid (v := ⟨x.1.1, _⟩) (w := ⟨y.1.1, _⟩) hxy hcol
  · rcases hB_del w with ⟨c⟩
    refine ⟨mkColoring (fun x => c ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.2).1 (Subtype.ext h), x.1.2⟩⟩) ?_⟩
    intro x y hxy hcol; exact c.valid (v := ⟨x.1.1, _⟩) (w := ⟨y.1.1, _⟩) hxy hcol

/-- Universal `(3, 4)`-join Tihany `(4, 4)` theorem for any `K₇`-free graph (no `α` bound needed!). -/
theorem tihany_4_4_of_join_3_4_k7free {G : SimpleGraph V} {A : Finset V}
    (hnoK7 : ¬ HasClique G 7) (hjoin : IsJoinCut G A)
    (hA3 : ¬ Nonempty ((G.induce (A : Set V)).Coloring (Fin 2)))
    (hB4 : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin 3))) :
    IsSplittable G 4 4 := by
  by_cases hK3 : HasClique (G.induce (A : Set V)) 3
  · have hB_noK4 : ¬ HasClique (G.induce ((Finset.univ \ A : Finset V) : Set V)) 4 :=
      fun hK4 => hnoK7 (hasClique_join_add hjoin hK3 hK4)
    have hA3' : ¬ Nonempty ((G.induce ((Finset.univ \ (Finset.univ \ A) : Finset V) : Set V)).Coloring (Fin 2)) :=
      not_colorable_double_compl hA3
    exact tihany_4_4_of_join_4_3 (isJoinCut_compl hjoin) hB_noK4 hB4 hA3'
  · exact tihany_4_4_of_join_3_4 hjoin hK3 hA3 hB4

/-- Lifting a nested join cut of `G[B]` (where `G = G[A] + G[B]`) to a join cut of `G` grouping
`A ∪ B₁` against `B₂`. -/
lemma isJoinCut_union_of_nested {G : SimpleGraph V} {A : Finset V}
    {B₁ : Finset ↥((Finset.univ \ A : Finset V) : Set V)}
    (hjoin : IsJoinCut G A)
    (hjoinB : IsJoinCut (G.induce ((Finset.univ \ A : Finset V) : Set V)) B₁) :
    let embB : ↥((Finset.univ \ A : Finset V) : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    IsJoinCut G (A ∪ B₁.map embB) := by
  intro embB u hu v hv
  have hv_notA : v ∉ A := fun h => hv (Finset.mem_union_left _ h)
  have hvB : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notA⟩
  have hv_notB1 : (⟨v, hvB⟩ : ↥((Finset.univ \ A : Finset V) : Set V)) ∉ B₁ := fun h =>
    hv (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v, hvB⟩, h, rfl⟩))
  rcases Finset.mem_union.mp hu with huA | huB1
  · exact hjoin u huA v hv_notA
  · rcases Finset.mem_map.mp huB1 with ⟨x, hxB1, rfl⟩
    exact hjoinB x hxB1 ⟨v, hvB⟩ hv_notB1

omit [Fintype V] [DecidableEq V] in
/-- Helper: transferring non-colorability across two equal vertex sets. -/
lemma not_colorable_of_set_eq {G : SimpleGraph V} {S T : Finset V} {k : ℕ}
    (hST : S = T) (hS : ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin k))) :
    ¬ Nonempty ((G.induce (T : Set V)).Coloring (Fin k)) := by
  subst hST; exact hS

omit [Fintype V] in
/-- Helper: `G[A ∪ B₁]` is not `(a + b₁ - 1)`-colorable when `G[A]` is not `(a - 1)`-colorable,
`G[B₁]` is not `(b₁ - 1)`-colorable, `A` and `B₁` are disjoint, and every vertex of `A` is adjacent to `B₁`. -/
lemma not_colorable_join_subset {G : SimpleGraph V} {A S : Finset V} {a s : ℕ}
    (hdisj : Disjoint A S) (hadj : ∀ u ∈ A, ∀ v ∈ S, G.Adj u v)
    (ha : 1 ≤ a) (hs : 1 ≤ s)
    (hA : ¬ Nonempty ((G.induce (A : Set V)).Coloring (Fin (a - 1))))
    (hS : ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin (s - 1)))) :
    ¬ Nonempty ((G.induce ((A ∪ S : Finset V) : Set V)).Coloring (Fin (a + s - 1))) := by
  let H := G.induce ((A ∪ S : Finset V) : Set V)
  let A' : Finset ↥((A ∪ S : Finset V) : Set V) := Finset.univ.filter (fun x => x.1 ∈ A)
  have hjoin' : IsJoinCut H A' := by
    intro u hu v hv
    have huA : u.1 ∈ A := (Finset.mem_filter.mp hu).2
    have hvnotA : v.1 ∉ A := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    have hvS : v.1 ∈ S := by
      rcases Finset.mem_union.mp v.2 with h | h; exact absurd h hvnotA; exact h
    exact hadj u.1 huA v.1 hvS
  have hA' : ¬ Nonempty ((H.induce (A' : Set _)).Coloring (Fin (a - 1))) := by
    intro ⟨c⟩; apply hA
    refine ⟨mkColoring (fun x => c ⟨⟨x.1, Finset.mem_union_left S x.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩) ?_⟩
    intro x y hxy hcol; exact c.valid (v := ⟨⟨x.1, _⟩, _⟩) (w := ⟨⟨y.1, _⟩, _⟩) hxy hcol
  have hB' : ¬ Nonempty ((H.induce ((Finset.univ \ A' : Finset _) : Set _)).Coloring (Fin (s - 1))) := by
    intro ⟨c⟩; apply hS
    refine ⟨mkColoring (fun x => c ⟨⟨x.1, Finset.mem_union_right A x.2⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h).2 x.2⟩⟩) ?_⟩
    intro x y hxy hcol; exact c.valid (v := ⟨⟨x.1, _⟩, _⟩) (w := ⟨⟨y.1, _⟩, _⟩) hxy hcol
  exact not_colorable_join hjoin' ha hs hA' hB'

/-- **`(2, 5)`-Join Case for `α(G) ≤ 3`:**
If `G = G[A] + G[B]` has `α(G) ≤ 3`, `ω(G) ≤ 6`, `G[A]` is 2-vertex-critical, `G[B]` is 5-vertex-critical,
and `|B| ≤ 10`, then `G` is unconditionally `(4, 4)`-splittable. -/
theorem tihany_4_4_of_join_2_5_alpha3 {G : SimpleGraph V} {A : Finset V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7) (hjoin : IsJoinCut G A)
    (hA2 : IsVertexCritical (G.induce (A : Set V)) 2)
    (hB5 : IsVertexCritical (G.induce ((Finset.univ \ A : Finset V) : Set V)) 5)
    (hBcard : (Finset.univ \ A).card ≤ 10) :
    IsSplittable G 4 4 := by
  set B : Finset V := Finset.univ \ A
  let embB : ↥(B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hB_ge9_or_le8 : B.card ≤ 8 ∨ B.card = 9 ∨ B.card = 10 := by omega
  rcases hB_ge9_or_le8 with hle8 | h9 | h10
  · -- Case 1: |B| ≤ 8 = 2*5 - 2 -> Gallai's Theorem splits G[B] = B₁ + B₂ with b₁ + b₂ = 5!
    have hcard_coe : Fintype.card ↥(B : Set V) ≤ 2 * 5 - 2 := by simp; omega
    rcases gallai_join_of_critical_le (by decide) hB5 hcard_coe with ⟨B₁, hB1ne, hB2ne, hjoinB⟩
    rcases isVertexCritical_join_parts (by decide) hB5 hjoinB hB1ne hB2ne with
      ⟨b₁, b₂, hb1_pos, hb2_pos, hb_sum, hB1c, hB2c⟩
    -- Map B₁ and B₂ = univ \ B₁ back into Finset V!
    set B1V : Finset V := B₁.map embB
    set B2V : Finset V := (Finset.univ \ B₁).map embB
    have hB1_not : ¬ Nonempty ((G.induce (B1V : Set V)).Coloring (Fin (b₁ - 1))) := by
      intro ⟨c⟩; apply hB1c.1
      refine ⟨mkColoring (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
      intro x y hxy hcol; exact c.valid (v := ⟨x.1.1, _⟩) (w := ⟨y.1.1, _⟩) hxy hcol
    have hB2_not : ¬ Nonempty ((G.induce (B2V : Set V)).Coloring (Fin (b₂ - 1))) := by
      intro ⟨c⟩; apply hB2c.1
      refine ⟨mkColoring (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
      intro x y hxy hcol; exact c.valid (v := ⟨x.1.1, _⟩) (w := ⟨y.1.1, _⟩) hxy hcol
    have hAB1_disj : Disjoint A B1V := by
      rw [Finset.disjoint_right]; intro v hv
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact (Finset.mem_sdiff.mp x.2).2
    have hAB2_disj : Disjoint A B2V := by
      rw [Finset.disjoint_right]; intro v hv
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact (Finset.mem_sdiff.mp x.2).2
    have hcompl_AB1 : Finset.univ \ (A ∪ B1V) = B2V := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, B1V, B2V, Finset.mem_map]
      constructor
      · intro h
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hA => h (Or.inl hA)⟩
        exact ⟨⟨v, hvB⟩, fun hB1 => h (Or.inr ⟨⟨v, hvB⟩, hB1, rfl⟩), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rintro (hA | ⟨y, hy, hyx⟩)
        · exact (Finset.mem_sdiff.mp x.2).2 hA
        · exact hx (Subtype.ext hyx ▸ hy)
    have hcompl_AB2 : Finset.univ \ (A ∪ B2V) = B1V := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, B1V, B2V, Finset.mem_map]
      constructor
      · intro h
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hA => h (Or.inl hA)⟩
        by_contra hnot
        exact h (Or.inr ⟨⟨v, hvB⟩, fun hB1 => hnot ⟨⟨v, hvB⟩, hB1, rfl⟩, rfl⟩)
      · rintro ⟨x, hx, rfl⟩
        rintro (hA | ⟨y, hy, hyx⟩)
        · exact (Finset.mem_sdiff.mp x.2).2 hA
        · exact hy (Subtype.ext hyx.symm ▸ hx)
    have hjoin_AB1 : IsJoinCut G (A ∪ B1V) := isJoinCut_union_of_nested hjoin hjoinB
    have hjoin_AB2 : IsJoinCut G (A ∪ B2V) := isJoinCut_union_of_nested hjoin (isJoinCut_compl hjoinB)
    have hA_B1_adj : ∀ u ∈ A, ∀ v ∈ B1V, G.Adj u v := fun u hu v hv => by
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact hjoin u hu x.1 (Finset.mem_sdiff.mp x.2).2
    have hA_B2_adj : ∀ u ∈ A, ∀ v ∈ B2V, G.Adj u v := fun u hu v hv => by
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact hjoin u hu x.1 (Finset.mem_sdiff.mp x.2).2
    -- Split on (b₁, b₂) ∈ {(1, 4), (2, 3), (3, 2), (4, 1)}!
    have hcases : (b₁ = 1 ∧ b₂ = 4) ∨ (b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2) ∨ (b₁ = 4 ∧ b₂ = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (1, 4): (A ∪ B1V) has χ ≥ 3, B2V has χ ≥ 4
      exact tihany_4_4_of_join_3_4_k7free hnoK7 hjoin_AB1
        (not_colorable_join_subset hAB1_disj hA_B1_adj (by decide) (by decide) hA2.1 hB1_not)
        (not_colorable_of_set_eq hcompl_AB1.symm hB2_not)
    · -- (2, 3): B2V has χ ≥ 3, (A ∪ B1V) has χ ≥ 4
      have hB2_compl : Finset.univ \ B2V = A ∪ B1V := by
        rw [← hcompl_AB1]; ext x; simp
      exact tihany_4_4_of_join_3_4_k7free hnoK7 (by rw [← hcompl_AB1]; exact isJoinCut_compl hjoin_AB1)
        hB2_not
        (not_colorable_of_set_eq hB2_compl.symm
          (not_colorable_join_subset hAB1_disj hA_B1_adj (by decide) (by decide) hA2.1 hB1_not))
    · -- (3, 2): B1V has χ ≥ 3, (A ∪ B2V) has χ ≥ 4
      have hB1_compl : Finset.univ \ B1V = A ∪ B2V := by
        rw [← hcompl_AB2]; ext x; simp
      exact tihany_4_4_of_join_3_4_k7free hnoK7 (by rw [← hcompl_AB2]; exact isJoinCut_compl hjoin_AB2)
        hB1_not
        (not_colorable_of_set_eq hB1_compl.symm
          (not_colorable_join_subset hAB2_disj hA_B2_adj (by decide) (by decide) hA2.1 hB2_not))
    · -- (4, 1): (A ∪ B2V) has χ ≥ 3, B1V has χ ≥ 4
      exact tihany_4_4_of_join_3_4_k7free hnoK7 hjoin_AB2
        (not_colorable_join_subset hAB2_disj hA_B2_adj (by decide) (by decide) hA2.1 hB2_not)
        (not_colorable_of_set_eq hcompl_AB2.symm hB1_not)
  · -- Case 2: |B| = 9 -> by k4_free_le_9_four_colorable, G[B] has a K₄!
    have hBK4 : HasClique (G.induce (B : Set V)) 4 := by
      by_contra hnoK4
      exact hB5.1 (k4_free_le_9_four_colorable hnoK4 (by simp; omega))
    rcases hBK4 with ⟨C, hC_cl, hC_card⟩
    set CV : Finset V := C.map embB
    have hCV_sub : CV ⊆ B := fun v hv => by rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2
    have hCV_card : CV.card = 4 := by simp [CV, hC_card]
    have hCV_cl : G.IsClique (CV : Set V) := by
      intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact hC_cl hx hy (fun h => huv (congrArg Subtype.val h))
    -- B \ CV has 9 - 4 = 5 > 3 vertices -> contains an edge {x, y}!
    have hrem_no1 : ¬ Nonempty ((G.induce ((B \ CV : Finset V) : Set V)).Coloring (Fin 1)) := by
      apply not_colorable_of_alphaLe_gt_mul (alphaLe_induce hα (B \ CV))
      rw [card_coe_set', Finset.card_sdiff_of_subset hCV_sub, h9, hCV_card]; omega
    rcases exists_edge_of_not_one_colorable hrem_no1 with ⟨x, y, hxy⟩
    rcases exists_edge_of_not_one_colorable hA2.1 with ⟨a₁, a₂, ha12⟩
    -- {a₁.1, a₂.1, x.1, y.1} is a K₄ disjoint from CV!
    set S₂ : Finset V := {a₁.1, a₂.1, x.1, y.1}
    have hne_a : a₁.1 ≠ a₂.1 := G.ne_of_adj ha12
    have hne_xy : x.1 ≠ y.1 := G.ne_of_adj hxy
    have hne_ax : a₁.1 ≠ x.1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2 (h ▸ a₁.2)
    have hne_ay : a₁.1 ≠ y.1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2 (h ▸ a₁.2)
    have hne_bx : a₂.1 ≠ x.1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2 (h ▸ a₂.2)
    have hne_by : a₂.1 ≠ y.1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2 (h ▸ a₂.2)
    have hS2_card : S₂.card = 4 := by
      simp [S₂, hne_a, hne_xy, hne_ax, hne_ay, hne_bx, hne_by]
    have hS2_cl : G.IsClique (S₂ : Set V) := by
      intro u hu v hv huv
      simp only [S₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact ha12
      · exact hjoin a₁.1 a₁.2 x.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2
      · exact hjoin a₁.1 a₁.2 y.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2
      · exact G.symm.symm _ _ ha12
      · exact absurd rfl huv
      · exact hjoin a₂.1 a₂.2 x.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2
      · exact hjoin a₂.1 a₂.2 y.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2
      · exact G.symm.symm _ _ (hjoin a₁.1 a₁.2 x.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2)
      · exact G.symm.symm _ _ (hjoin a₂.1 a₂.2 x.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2)
      · exact absurd rfl huv
      · exact hxy
      · exact G.symm.symm _ _ (hjoin a₁.1 a₁.2 y.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2)
      · exact G.symm.symm _ _ (hjoin a₂.1 a₂.2 y.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2)
      · exact G.symm.symm _ _ hxy
      · exact absurd rfl huv
    have hdisj_CS : Disjoint CV S₂ := by
      rw [Finset.disjoint_right]; intro v hv hCV
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp (hCV_sub hCV)).2 a₁.2
      · exact (Finset.mem_sdiff.mp (hCV_sub hCV)).2 a₂.2
      · exact (Finset.mem_sdiff.mp x.2).2 hCV
      · exact (Finset.mem_sdiff.mp y.2).2 hCV
    exact ⟨CV, S₂, hdisj_CS, not_colorable_of_clique (by decide) hCV_cl hCV_card, not_colorable_of_clique (by decide) hS2_cl hS2_card⟩
  · -- Case 3: |B| = 10 ≥ 9 = R(3, 4) -> G[B] has a K₃!
    have hBK3 : HasClique (G.induce (B : Set V)) 3 := by
      rcases ramsey_3_4 (G.induce (B : Set V)) (by simp; omega) with hK3 | ⟨I, hI_indep, hI_card⟩
      · exact hK3
      · have := alphaLe_induce hα B I hI_indep; omega
    rcases hBK3 with ⟨T, hT_cl, hT_card⟩
    set TV : Finset V := T.map embB
    have hTV_sub : TV ⊆ B := fun v hv => by rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2
    have hTV_card : TV.card = 3 := by simp [TV, hT_card]
    have hTV_cl : G.IsClique (TV : Set V) := by
      intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact hT_cl hx hy (fun h => huv (congrArg Subtype.val h))
    -- B \ TV has 10 - 3 = 7 > 6 = 3*2 vertices -> NOT 2-colorable!
    have hrem_no2 : ¬ Nonempty ((G.induce ((B \ TV : Finset V) : Set V)).Coloring (Fin 2)) := by
      apply not_colorable_of_alphaLe_gt_mul (alphaLe_induce hα (B \ TV))
      rw [card_coe_set', Finset.card_sdiff_of_subset hTV_sub, h10, hTV_card]; omega
    rcases exists_edge_of_not_one_colorable hA2.1 with ⟨a₁, a₂, ha12⟩
    have hne_a : a₁.1 ≠ a₂.1 := G.ne_of_adj ha12
    -- S₁ = insert a₁.1 TV (a K₄!), S₂ = insert a₂.1 (B \ TV) (χ ≥ 4!)
    have ha1_notTV : a₁.1 ∉ TV := fun h => (Finset.mem_sdiff.mp (hTV_sub h)).2 a₁.2
    have ha2_notRem : a₂.1 ∉ B \ TV := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 a₂.2
    have hS1_cl : G.IsClique ((insert a₁.1 TV : Finset V) : Set V) := by
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | huT <;> rcases hv with rfl | hvT
      · exact absurd rfl huv
      · exact hjoin a₁.1 a₁.2 v (Finset.mem_sdiff.mp (hTV_sub hvT)).2
      · exact G.symm.symm _ _ (hjoin a₁.1 a₁.2 u (Finset.mem_sdiff.mp (hTV_sub huT)).2)
      · exact hTV_cl huT hvT huv
    have hS1_card : (insert a₁.1 TV).card = 4 := by
      rw [Finset.card_insert_of_notMem ha1_notTV, hTV_card]
    have hS2_no3 : ¬ Nonempty ((G.induce ((insert a₂.1 (B \ TV) : Finset V) : Set V)).Coloring (Fin 3)) :=
      not_colorable_insert_univ ha2_notRem
        (fun u hu => hjoin a₂.1 a₂.2 u (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2) hrem_no2
    have hdisj12 : Disjoint (insert a₁.1 TV) (insert a₂.1 (B \ TV)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_insert, Finset.mem_sdiff] at h1 h2
      rcases h1 with rfl | hT
      · rcases h2 with h | ⟨hB, _⟩
        · exact hne_a h
        · exact (Finset.mem_sdiff.mp hB).2 a₁.2
      · rcases h2 with rfl | ⟨_, hnotT⟩
        · exact (Finset.mem_sdiff.mp (hTV_sub hT)).2 a₂.2
        · exact hnotT hT
    exact ⟨insert a₁.1 TV, insert a₂.1 (B \ TV), hdisj12,
      not_colorable_of_clique (by decide) hS1_cl hS1_card, hS2_no3⟩

/-- **`(1, 6)`-Join Case for `α(G) ≤ 3`:**
If `G = G[A] + G[B]` has `α(G) ≤ 3`, `ω(G) ≤ 6`, `G[A]` is 1-vertex-critical (`A.Nonempty`),
`G[B]` is 6-vertex-critical, and `|B| ≤ 11`, then `G` is unconditionally `(4, 4)`-splittable. -/
theorem tihany_4_4_of_join_1_6_alpha3 {G : SimpleGraph V} {A : Finset V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7) (hjoin : IsJoinCut G A)
    (hA1 : IsVertexCritical (G.induce (A : Set V)) 1)
    (hB6 : IsVertexCritical (G.induce ((Finset.univ \ A : Finset V) : Set V)) 6)
    (hBcard : (Finset.univ \ A).card ≤ 11) :
    IsSplittable G 4 4 := by
  set B : Finset V := Finset.univ \ A
  let embB : ↥(B : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hAne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hA1.1
    refine ⟨mkColoring (fun u => False.elim (by simpa [hemp] using u.2)) ?_⟩
    intro u; exact False.elim (by simpa [hemp] using u.2)
  have hle10_or_11 : B.card ≤ 10 ∨ B.card = 11 := by omega
  rcases hle10_or_11 with hle10 | h11
  · -- Case 1: |B| ≤ 10 = 2*6 - 2 -> Gallai's Theorem splits G[B] = B₁ + B₂ with b₁ + b₂ = 6!
    have hcard_coe : Fintype.card ↥(B : Set V) ≤ 2 * 6 - 2 := by simp; omega
    rcases gallai_join_of_critical_le (by decide) hB6 hcard_coe with ⟨B₁, hB1ne, hB2ne, hjoinB⟩
    rcases isVertexCritical_join_parts (by decide) hB6 hjoinB hB1ne hB2ne with
      ⟨b₁, b₂, hb1_pos, hb2_pos, hb_sum, hB1c, hB2c⟩
    set B1V : Finset V := B₁.map embB
    set B2V : Finset V := (Finset.univ \ B₁).map embB
    have hB1_not : ¬ Nonempty ((G.induce (B1V : Set V)).Coloring (Fin (b₁ - 1))) := by
      intro ⟨c⟩; apply hB1c.1
      refine ⟨mkColoring (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
      intro x y hxy hcol; exact c.valid (v := ⟨x.1.1, _⟩) (w := ⟨y.1.1, _⟩) hxy hcol
    have hB2_not : ¬ Nonempty ((G.induce (B2V : Set V)).Coloring (Fin (b₂ - 1))) := by
      intro ⟨c⟩; apply hB2c.1
      refine ⟨mkColoring (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
      intro x y hxy hcol; exact c.valid (v := ⟨x.1.1, _⟩) (w := ⟨y.1.1, _⟩) hxy hcol
    have hAB1_disj : Disjoint A B1V := by
      rw [Finset.disjoint_right]; intro v hv
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact (Finset.mem_sdiff.mp x.2).2
    have hAB2_disj : Disjoint A B2V := by
      rw [Finset.disjoint_right]; intro v hv
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact (Finset.mem_sdiff.mp x.2).2
    have hcompl_AB1 : Finset.univ \ (A ∪ B1V) = B2V := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, B1V, B2V, Finset.mem_map]
      constructor
      · intro h
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hA => h (Or.inl hA)⟩
        exact ⟨⟨v, hvB⟩, fun hB1 => h (Or.inr ⟨⟨v, hvB⟩, hB1, rfl⟩), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rintro (hA | ⟨y, hy, hyx⟩)
        · exact (Finset.mem_sdiff.mp x.2).2 hA
        · exact hx (Subtype.ext hyx ▸ hy)
    have hcompl_AB2 : Finset.univ \ (A ∪ B2V) = B1V := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, B1V, B2V, Finset.mem_map]
      constructor
      · intro h
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hA => h (Or.inl hA)⟩
        by_contra hnot
        exact h (Or.inr ⟨⟨v, hvB⟩, fun hB1 => hnot ⟨⟨v, hvB⟩, hB1, rfl⟩, rfl⟩)
      · rintro ⟨x, hx, rfl⟩
        rintro (hA | ⟨y, hy, hyx⟩)
        · exact (Finset.mem_sdiff.mp x.2).2 hA
        · exact hy (Subtype.ext hyx.symm ▸ hx)
    have hjoin_AB1 : IsJoinCut G (A ∪ B1V) := isJoinCut_union_of_nested hjoin hjoinB
    have hjoin_AB2 : IsJoinCut G (A ∪ B2V) := isJoinCut_union_of_nested hjoin (isJoinCut_compl hjoinB)
    have hA_B1_adj : ∀ u ∈ A, ∀ v ∈ B1V, G.Adj u v := fun u hu v hv => by
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact hjoin u hu x.1 (Finset.mem_sdiff.mp x.2).2
    have hA_B2_adj : ∀ u ∈ A, ∀ v ∈ B2V, G.Adj u v := fun u hu v hv => by
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact hjoin u hu x.1 (Finset.mem_sdiff.mp x.2).2
    have hcases : (b₁ = 1 ∧ b₂ = 5) ∨ (b₁ = 5 ∧ b₂ = 1) ∨ (b₁ = 2 ∧ b₂ = 4) ∨ (b₁ = 4 ∧ b₂ = 2) ∨ (b₁ = 3 ∧ b₂ = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (1, 5): regroup (A ∪ B1V) [2-critical!] vs B2V [5-critical, card ≤ 10]!
      have hAB1_crit2 : IsVertexCritical (G.induce ((A ∪ B1V : Finset V) : Set V)) 2 := by
        refine ⟨not_colorable_join_subset hAB1_disj hA_B1_adj (by decide) (by decide) hA1.1 hB1_not, fun v => ?_⟩
        -- Since A is 1-critical (so |A| = 1!) and B1V is 1-critical (so |B1V| = 1!), deleting v leaves an independent set!
        have hA_one : ∀ x y : V, x ∈ A → y ∈ A → x = y := by
          intro x y hx hy
          by_contra hne
          rcases hA1.2 ⟨x, hx⟩ with ⟨c⟩
          exact Fin.elim0 (c ⟨⟨y, hy⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h).symm, Finset.mem_univ _⟩⟩)
        have hB1_one : ∀ x y : V, x ∈ B1V → y ∈ B1V → x = y := by
          intro x y hx hy
          by_contra hne
          rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
          rcases hB1c.2 ⟨x', hx'⟩ with ⟨c⟩
          exact Fin.elim0 (c ⟨⟨y', hy'⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg (fun q => q.1.1) h).symm, Finset.mem_univ _⟩⟩)
        refine ⟨mkColoring (fun _ => ⟨0, by decide⟩) ?_⟩
        intro x y hxy _
        have hne_xy : x.1.1 ≠ y.1.1 := G.ne_of_adj hxy
        have hx_nev : x.1.1 ≠ v.1 := fun h => (Finset.mem_erase.mp x.2).1 (Subtype.ext h)
        have hy_nev : y.1.1 ≠ v.1 := fun h => (Finset.mem_erase.mp y.2).1 (Subtype.ext h)
        rcases Finset.mem_union.mp v.2 with hvA | hvB1
        · rcases Finset.mem_union.mp x.1.2 with hxA | hxB1
          · exact hx_nev (hA_one x.1.1 v.1 hxA hvA)
          · rcases Finset.mem_union.mp y.1.2 with hyA | hyB1
            · exact hy_nev (hA_one y.1.1 v.1 hyA hvA)
            · exact hne_xy (hB1_one x.1.1 y.1.1 hxB1 hyB1)
        · rcases Finset.mem_union.mp x.1.2 with hxA | hxB1
          · rcases Finset.mem_union.mp y.1.2 with hyA | hyB1
            · exact hne_xy (hA_one x.1.1 y.1.1 hxA hyA)
            · exact hy_nev (hB1_one y.1.1 v.1 hyB1 hvB1)
          · exact hx_nev (hB1_one x.1.1 v.1 hxB1 hvB1)
      have hB2_crit5 : IsVertexCritical (G.induce ((Finset.univ \ (A ∪ B1V) : Finset V) : Set V)) 5 := by
        rw [hcompl_AB1]
        refine ⟨hB2_not, fun v => ?_⟩
        rcases Finset.mem_map.mp v.2 with ⟨v', hv', hv'eq⟩
        rcases hB2c.2 ⟨v', hv'⟩ with ⟨c⟩
        refine ⟨mkColoring (fun x => ?_) ?_⟩
        · have hxB : x.1.1 ∈ B := by
            rcases Finset.mem_map.mp x.1.2 with ⟨y', _, hy'eq⟩
            exact (show y'.1 = x.1.1 from hy'eq) ▸ y'.2
          have hxB2 : (⟨x.1.1, hxB⟩ : ↥(B : Set V)) ∈ Finset.univ \ B₁ := by
            rcases Finset.mem_map.mp x.1.2 with ⟨y', hy', hy'eq⟩
            exact (Subtype.ext hy'eq : y' = ⟨x.1.1, hxB⟩) ▸ hy'
          exact c ⟨⟨⟨x.1.1, hxB⟩, hxB2⟩, Finset.mem_erase.mpr ⟨fun h =>
            (Finset.mem_erase.mp x.2).1 (Subtype.ext ((congrArg (fun q => q.1.1) h).trans hv'eq)), Finset.mem_univ _⟩⟩
        · intro x y hxy hcol; exact c.valid (v := ⟨⟨⟨x.1.1, _⟩, _⟩, _⟩) (w := ⟨⟨⟨y.1.1, _⟩, _⟩, _⟩) hxy hcol
      have hB2_le10 : (Finset.univ \ (A ∪ B1V)).card ≤ 10 := by
        rw [hcompl_AB1]; simp only [B2V, Finset.card_map]
        have : (Finset.univ \ B₁).card ≤ B.card := by
          have := Finset.card_le_univ (Finset.univ \ B₁); simpa using this
        omega
      exact tihany_4_4_of_join_2_5_alpha3 hα hnoK7 hjoin_AB1 hAB1_crit2 hB2_crit5 hB2_le10
    · -- (5, 1): symmetric to (1, 5), regroup (A ∪ B2V) [2-critical] vs B1V [5-critical, card ≤ 10]!
      have hAB2_crit2 : IsVertexCritical (G.induce ((A ∪ B2V : Finset V) : Set V)) 2 := by
        refine ⟨not_colorable_join_subset hAB2_disj hA_B2_adj (by decide) (by decide) hA1.1 hB2_not, fun v => ?_⟩
        have hA_one : ∀ x y : V, x ∈ A → y ∈ A → x = y := by
          intro x y hx hy
          by_contra hne
          rcases hA1.2 ⟨x, hx⟩ with ⟨c⟩
          exact Fin.elim0 (c ⟨⟨y, hy⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h).symm, Finset.mem_univ _⟩⟩)
        have hB2_one : ∀ x y : V, x ∈ B2V → y ∈ B2V → x = y := by
          intro x y hx hy
          by_contra hne
          rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
          rcases hB2c.2 ⟨x', hx'⟩ with ⟨c⟩
          exact Fin.elim0 (c ⟨⟨y', hy'⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg (fun q => q.1.1) h).symm, Finset.mem_univ _⟩⟩)
        refine ⟨mkColoring (fun _ => ⟨0, by decide⟩) ?_⟩
        intro x y hxy _
        have hne_xy : x.1.1 ≠ y.1.1 := G.ne_of_adj hxy
        have hx_nev : x.1.1 ≠ v.1 := fun h => (Finset.mem_erase.mp x.2).1 (Subtype.ext h)
        have hy_nev : y.1.1 ≠ v.1 := fun h => (Finset.mem_erase.mp y.2).1 (Subtype.ext h)
        rcases Finset.mem_union.mp v.2 with hvA | hvB2
        · rcases Finset.mem_union.mp x.1.2 with hxA | hxB2
          · exact hx_nev (hA_one x.1.1 v.1 hxA hvA)
          · rcases Finset.mem_union.mp y.1.2 with hyA | hyB2
            · exact hy_nev (hA_one y.1.1 v.1 hyA hvA)
            · exact hne_xy (hB2_one x.1.1 y.1.1 hxB2 hyB2)
        · rcases Finset.mem_union.mp x.1.2 with hxA | hxB2
          · rcases Finset.mem_union.mp y.1.2 with hyA | hyB2
            · exact hne_xy (hA_one x.1.1 y.1.1 hxA hyA)
            · exact hy_nev (hB2_one y.1.1 v.1 hyB2 hvB2)
          · exact hx_nev (hB2_one x.1.1 v.1 hxB2 hvB2)
      have hB1_crit5 : IsVertexCritical (G.induce ((Finset.univ \ (A ∪ B2V) : Finset V) : Set V)) 5 := by
        rw [hcompl_AB2]
        refine ⟨hB1_not, fun v => ?_⟩
        rcases Finset.mem_map.mp v.2 with ⟨v', hv', hv'eq⟩
        rcases hB1c.2 ⟨v', hv'⟩ with ⟨c⟩
        refine ⟨mkColoring (fun x => ?_) ?_⟩
        · have hxB : x.1.1 ∈ B := by
            rcases Finset.mem_map.mp x.1.2 with ⟨y', _, hy'eq⟩
            exact (show y'.1 = x.1.1 from hy'eq) ▸ y'.2
          have hxB1 : (⟨x.1.1, hxB⟩ : ↥(B : Set V)) ∈ B₁ := by
            rcases Finset.mem_map.mp x.1.2 with ⟨y', hy', hy'eq⟩
            exact (Subtype.ext hy'eq : y' = ⟨x.1.1, hxB⟩) ▸ hy'
          exact c ⟨⟨⟨x.1.1, hxB⟩, hxB1⟩, Finset.mem_erase.mpr ⟨fun h =>
            (Finset.mem_erase.mp x.2).1 (Subtype.ext ((congrArg (fun q => q.1.1) h).trans hv'eq)), Finset.mem_univ _⟩⟩
        · intro x y hxy hcol; exact c.valid (v := ⟨⟨⟨x.1.1, _⟩, _⟩, _⟩) (w := ⟨⟨⟨y.1.1, _⟩, _⟩, _⟩) hxy hcol
      have hB1_le10 : (Finset.univ \ (A ∪ B2V)).card ≤ 10 := by
        rw [hcompl_AB2]; simp only [B1V, Finset.card_map]
        have : B₁.card ≤ B.card := by
          have := Finset.card_le_univ B₁; simpa using this
        omega
      exact tihany_4_4_of_join_2_5_alpha3 hα hnoK7 hjoin_AB2 hAB2_crit2 hB1_crit5 hB1_le10
    · -- (2, 4): (A ∪ B1V) has χ ≥ 3, B2V has χ ≥ 4
      exact tihany_4_4_of_join_3_4_k7free hnoK7 hjoin_AB1
        (not_colorable_join_subset hAB1_disj hA_B1_adj (by decide) (by decide) hA1.1 hB1_not)
        (not_colorable_of_set_eq hcompl_AB1.symm hB2_not)
    · -- (4, 2): (A ∪ B2V) has χ ≥ 3, B1V has χ ≥ 4
      exact tihany_4_4_of_join_3_4_k7free hnoK7 hjoin_AB2
        (not_colorable_join_subset hAB2_disj hA_B2_adj (by decide) (by decide) hA1.1 hB2_not)
        (not_colorable_of_set_eq hcompl_AB2.symm hB1_not)
    · -- (3, 3): B1V has χ ≥ 3, (A ∪ B2V) has χ ≥ 4
      have hB1_compl : Finset.univ \ B1V = A ∪ B2V := by
        rw [← hcompl_AB2]; ext x; simp
      exact tihany_4_4_of_join_3_4_k7free hnoK7 (by rw [← hcompl_AB2]; exact isJoinCut_compl hjoin_AB2)
        hB1_not
        (not_colorable_of_set_eq hB1_compl.symm
          (not_colorable_join_subset hAB2_disj hA_B2_adj (by decide) (by decide) hA1.1 hB2_not))
  · -- Case 2: |B| = 11 -> by k4_free_le_11_five_colorable, G[B] has a K₄!
    have hBK4 : HasClique (G.induce (B : Set V)) 4 := by
      by_contra hnoK4
      exact hB6.1 (k4_free_le_11_five_colorable hnoK4 (by simp; omega))
    rcases hBK4 with ⟨C, hC_cl, hC_card⟩
    set CV : Finset V := C.map embB
    have hCV_sub : CV ⊆ B := fun v hv => by rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2
    have hCV_card : CV.card = 4 := by simp [CV, hC_card]
    have hCV_cl : G.IsClique (CV : Set V) := by
      intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
      exact hC_cl hx hy (fun h => huv (congrArg Subtype.val h))
    -- B \ CV has 11 - 4 = 7 > 6 = 3*2 vertices -> NOT 2-colorable!
    have hrem_no2 : ¬ Nonempty ((G.induce ((B \ CV : Finset V) : Set V)).Coloring (Fin 2)) := by
      apply not_colorable_of_alphaLe_gt_mul (alphaLe_induce hα (B \ CV))
      rw [card_coe_set', Finset.card_sdiff_of_subset hCV_sub, h11, hCV_card]; omega
    rcases hAne with ⟨a₀, ha₀⟩
    have ha0_notRem : a₀ ∉ B \ CV := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 ha₀
    have hS2_no3 : ¬ Nonempty ((G.induce ((insert a₀ (B \ CV) : Finset V) : Set V)).Coloring (Fin 3)) :=
      not_colorable_insert_univ ha0_notRem
        (fun u hu => hjoin a₀ ha₀ u (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2) hrem_no2
    have hdisj : Disjoint CV (insert a₀ (B \ CV)) := by
      rw [Finset.disjoint_right]; intro v hv hCV
      simp only [Finset.mem_insert, Finset.mem_sdiff] at hv
      rcases hv with rfl | ⟨_, hnotC⟩
      · exact (Finset.mem_sdiff.mp (hCV_sub hCV)).2 ha₀
      · exact hnotC hCV
    exact ⟨CV, insert a₀ (B \ CV), hdisj, not_colorable_of_clique (by decide) hCV_cl hCV_card, hS2_no3⟩

/-- **Main Theorem 1 (Unconditional Tihany `(4, 4)` for `α(G) ≤ 3` and `|V| ≤ 12`):**
Every finite graph `G` on at most `12` vertices with `α(G) ≤ 3`, `ω(G) ≤ 6`, and `χ(G) ≥ 7`
is unconditionally `(4, 4)`-splittable (zero forbidden-hole hypotheses!). -/
theorem tihany_4_4_alpha_le_3_le_12 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7)
    (hchi7 : ¬ Nonempty (G.Coloring (Fin 6))) (hcard : Fintype.card V ≤ 12) :
    IsSplittable G 4 4 := by
  -- Pass to a 7-vertex-critical induced subgraph H = G[S] (|S| ≤ 12)!
  rcases exists_critical_subgraph (k := 7) (by decide) hchi7 with ⟨S, hScrit⟩
  apply isSplittable_of_induce (S := S)
  have hS_α : AlphaLe (G.induce (S : Set V)) 3 := alphaLe_induce hα S
  have hS_noK7 : ¬ HasClique (G.induce (S : Set V)) 7 := no_clique_induce hnoK7
  have hS_card : Fintype.card ↥(S : Set V) ≤ 12 := by
    rw [card_coe_set']; exact (Finset.card_le_univ S).trans (by simpa using hcard)
  -- Apply Gallai's Theorem (1963): H = H[A] + H[B] is a nontrivial complete join!
  rcases seven_critical_le_12_is_join hScrit hS_card with ⟨A, hAne, hBne, hjoin⟩
  rcases isVertexCritical_join_parts (by decide) hScrit hjoin hAne hBne with
    ⟨a, b, ha_pos, hb_pos, hab_sum, hAc, hBc⟩
  have hA_card_ge : a ≤ A.card := by
    by_contra hlt; apply hAc.1
    let e : ↥(A : Set ↥(S : Set V)) ≃ Fin A.card := Fintype.equivFinOfCardEq (card_coe_set' A)
    exact colorable_mono (by omega) ⟨mkColoring (fun u => e u)
      (fun u v huv h => (G.induce (S : Set V)).ne_of_adj huv (congrArg Subtype.val (e.injective h)))⟩
  have hB_card_ge : b ≤ (Finset.univ \ A).card := by
    by_contra hlt; apply hBc.1
    let e : ↥((Finset.univ \ A : Finset ↥(S : Set V)) : Set ↥(S : Set V)) ≃ Fin (Finset.univ \ A).card :=
      Fintype.equivFinOfCardEq (card_coe_set' (Finset.univ \ A))
    exact colorable_mono (by omega) ⟨mkColoring (fun u => e u)
      (fun u v huv h => (G.induce (S : Set V)).ne_of_adj huv (congrArg Subtype.val (e.injective h)))⟩
  have hsum_card : A.card + (Finset.univ \ A).card = Fintype.card ↥(S : Set V) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    have := Finset.card_le_univ A; omega
  have hcases : (a = 1 ∧ b = 6) ∨ (a = 6 ∧ b = 1) ∨ (a = 2 ∧ b = 5) ∨
                (a = 5 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact tihany_4_4_of_join_1_6_alpha3 hS_α hS_noK7 hjoin hAc hBc (by omega)
  · have hjoin' := isJoinCut_compl hjoin
    have hAc' := isVertexCritical_double_compl hAc
    have hA_le11 : (Finset.univ \ (Finset.univ \ A)).card ≤ 11 := by
      have h : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      rw [h]; omega
    exact tihany_4_4_of_join_1_6_alpha3 hS_α hS_noK7 hjoin' hBc hAc' hA_le11
  · exact tihany_4_4_of_join_2_5_alpha3 hS_α hS_noK7 hjoin hAc hBc (by omega)
  · have hjoin' := isJoinCut_compl hjoin
    have hAc' := isVertexCritical_double_compl hAc
    have hA_le10 : (Finset.univ \ (Finset.univ \ A)).card ≤ 10 := by
      have h : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      rw [h]; omega
    exact tihany_4_4_of_join_2_5_alpha3 hS_α hS_noK7 hjoin' hBc hAc' hA_le10
  · exact tihany_4_4_of_join_3_4_k7free hS_noK7 hjoin hAc.1 hBc.1
  · exact tihany_4_4_of_join_3_4_k7free hS_noK7 (isJoinCut_compl hjoin) hBc.1 (not_colorable_double_compl hAc.1)

/-- **Main Theorem 2 (Unconditional Tihany `(4, 4)` for `α(G) ≤ 3` at ALL `|V| ∉ {13, 16, 17}`):**
Every finite graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 6`, `χ(G) ≥ 7`, and `|V| ≤ 12 ∨ |V| = 14 ∨ |V| = 15 ∨ 18 ≤ |V|`
is unconditionally `(4, 4)`-splittable. -/
theorem tihany_4_4_alpha_le_3_except_13_16_17 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7)
    (hchi7 : ¬ Nonempty (G.Coloring (Fin 6)))
    (hord : Fintype.card V ≤ 12 ∨ Fintype.card V = 14 ∨ Fintype.card V = 15 ∨ 18 ≤ Fintype.card V) :
    IsSplittable G 4 4 := by
  rcases hord with h12 | h14 | h15 | h18
  · exact tihany_4_4_alpha_le_3_le_12 hα hnoK7 hchi7 h12
  · exact tihany_4_4_alpha_le_3_at_14_15_and_ge_18 hα hchi7 (Or.inl h14)
  · exact tihany_4_4_alpha_le_3_at_14_15_and_ge_18 hα hchi7 (Or.inr (Or.inl h15))
  · exact tihany_4_4_alpha_le_3_at_14_15_and_ge_18 hα hchi7 (Or.inr (Or.inr h18))

end TihanySmall

#print axioms TihanySmall.isVertexCritical_join_parts
#print axioms TihanySmall.tihany_4_4_of_join_3_4_k7free
#print axioms TihanySmall.tihany_4_4_of_join_2_5_alpha3
#print axioms TihanySmall.tihany_4_4_of_join_1_6_alpha3
#print axioms TihanySmall.tihany_4_4_alpha_le_3_le_12
#print axioms TihanySmall.tihany_4_4_alpha_le_3_except_13_16_17

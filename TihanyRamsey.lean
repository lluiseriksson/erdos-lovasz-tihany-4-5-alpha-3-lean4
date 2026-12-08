import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# Ramsey–Tihany Splitting Theorems for Independence Number ≤ 3 (JSP-000509 / Erdős #628)

Clean-room Lean 4.31.0 + Mathlib formalization establishing unconditional splitting bounds
for the Erdős–Lovász Tihany conjecture (`JSP-000509` / Erdős #628) in the open regime
`α(G) ≤ 3` (with NO forbidden-hole restrictions):

1. **Classical Ramsey Numbers from Scratch (zero external axioms):**
   - `ramsey_3_3`: Every finite simple graph on `≥ 6` vertices has a `K₃` or `I₃`.
   - `ramsey_3_4`: Every finite simple graph on `≥ 9` vertices has a `K₃` or `I₄`
     (via `ramsey_3_3` + the Handshaking Lemma on odd `9 * 3 = 27`).
   - `ramsey_4_3`: Dual of `ramsey_3_4`: every graph on `≥ 9` vertices has a `K₄` or `I₃`.
   - `ramsey_4_4`: Every finite simple graph on `≥ 18` vertices has a `K₄` or `I₄`.

2. **Independence-Number Chromatic Lower Bound (`not_colorable_of_alpha_mul_lt`):**
   If every independent set of `G` has cardinality `≤ α` and `α * c < |V|`, then `G` admits
   no proper `c`-coloring (`χ(G) ≥ c + 1`).

3. **Unconditional Ramsey–Tihany Splitting Theorems for `α(G) ≤ 3`:**
   - `tihany_3_t_of_alpha_le_3`: For all `t ≥ 3`, every graph with `α(G) ≤ 3` and
     `|V| ≥ 3 * t + 1` is `(3, t)`-splittable (in particular `(3, 6)`-splittable for `|V| ≥ 19`).
   - `tihany_4_t_of_alpha_le_3`: For all `t ≥ 4`, every graph with `α(G) ≤ 3` and
     `|V| ≥ max 18 (3 * t + 2)` is `(4, t)`-splittable (in particular `(4, 4)`- and
     `(4, 5)`-splittable for all `|V| ≥ 18`).
   - `tihany_4_4_of_has_K4_and_alpha_le_3`: Every graph with `α(G) ≤ 3`, `|V| ≥ 14`,
     and a `K₄` is `(4, 4)`-splittable.
   - `k4_free_alpha_le_3_bounds`: Every `(K₄, I₄)`-free graph has maximum degree `≤ 8`,
     non-degree `≤ 8`, and order `≤ 17`.
-/

namespace TihanyRamsey

open SimpleGraph Finset

section BasicHelpers

variable {V : Type*}

/-- `G` has independence number at most `α`: every independent Finset has card ≤ `α`. -/
def AlphaLe (G : SimpleGraph V) (α : ℕ) : Prop :=
  ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ α

/-- `G` contains a clique of size `k`. -/
def HasClique (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, G.IsNClique k S

/-- `G` contains an independent set of size `k`. -/
def HasIndep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, G.IsNIndepSet k S

/-- `G` is `(s, t)`-splittable: there exist disjoint vertex subsets `S, T` whose induced
subgraphs are not `(s - 1)`-colorable and not `(t - 1)`-colorable respectively. -/
def IsSplittable (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ S T : Finset V, Disjoint S T ∧
    ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin (s - 1))) ∧
    ¬ Nonempty ((G.induce (T : Set V)).Coloring (Fin (t - 1)))

lemma card_coe_set (S : Finset V) : Fintype.card (S : Set V) = S.card :=
  Fintype.card_coe S

/-- A clique of size `k` induces a subgraph that is not `(k - 1)`-colorable. -/
lemma not_colorable_induce_of_clique {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hk : 1 ≤ k) (hS : G.IsNClique k S) :
    ¬ Nonempty ((G.induce (S : Set V)).Coloring (Fin (k - 1))) := by
  rintro ⟨f⟩
  have hinj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    by_contra hne
    have hxy_v : x ≠ y := fun h => hne (Subtype.ext h)
    have hadj : (G.induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hS.1 hx hy hxy_v
    exact f.valid hadj hxy
  have hle := Fintype.card_le_of_injective f hinj
  rw [card_coe_set, Fintype.card_fin] at hle
  have hc : S.card = k := hS.2
  omega

/-- If `α(G) ≤ α` and `G` is `c`-colorable, then `|V| ≤ α * c`. -/
lemma card_le_alpha_mul_of_coloring [Fintype V] [DecidableEq V] {G : SimpleGraph V} {α c : ℕ}
    (hα : AlphaLe G α) (f : G.Coloring (Fin c)) :
    Fintype.card V ≤ α * c := by
  have hcov : (Finset.univ : Finset V) =
      (Finset.univ : Finset (Fin c)).biUnion (fun i => Finset.univ.filter (fun v => f v = i)) := by
    ext v
    simp
  have hcard_eq : Fintype.card V =
      ((Finset.univ : Finset (Fin c)).biUnion
        (fun i => Finset.univ.filter (fun v => f v = i))).card :=
    congrArg Finset.card hcov
  calc Fintype.card V
      = ((Finset.univ : Finset (Fin c)).biUnion
          (fun i => Finset.univ.filter (fun v => f v = i))).card := hcard_eq
    _ ≤ ∑ i : Fin c, (Finset.univ.filter (fun v => f v = i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin c, α := by
      apply Finset.sum_le_sum
      intro i _
      apply hα
      intro u hu v hv _ hadj
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hu hv
      exact f.valid hadj (hu.trans hv.symm)
    _ = c * α := by simp
    _ = α * c := Nat.mul_comm c α

/-- Contrapositive: if `α(G) ≤ α` and `α * c < |V|`, then `G` is not `c`-colorable. -/
lemma not_colorable_of_alpha_mul_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V} {α c : ℕ}
    (hα : AlphaLe G α) (hlt : α * c < Fintype.card V) :
    ¬ Nonempty (G.Coloring (Fin c)) := by
  rintro ⟨f⟩
  have hle := card_le_alpha_mul_of_coloring hα f
  omega

/-- `AlphaLe` is hereditary on induced subgraphs. -/
lemma alphaLe_induce {G : SimpleGraph V} {α : ℕ} (hα : AlphaLe G α) (T : Finset V) :
    AlphaLe (G.induce (T : Set V)) α := by
  intro S hS
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcard : S.card = S'.card := (Finset.card_map _).symm
  rw [hcard]
  apply hα S'
  intro x hx y hy hxy hadj
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨⟨x', hx'⟩, hxS, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨⟨y', hy'⟩, hyS, rfl⟩
  have hne : (⟨x', hx'⟩ : (T : Set V)) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
  exact hS hxS hyS hne hadj

/-- Passing from an induced subgraph back to `G` preserves cliques. -/
lemma hasClique_of_induce {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (h : HasClique (G.induce (A : Set V)) k) : HasClique G k := by
  rcases h with ⟨S, hcl, hcard⟩
  refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, by simp [hcard]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨⟨x', hx'⟩, hxS, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨⟨y', hy'⟩, hyS, rfl⟩
  have hne : (⟨x', hx'⟩ : (A : Set V)) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
  exact hcl hxS hyS hne

/-- Passing from an induced subgraph back to `G` preserves independent sets. -/
lemma hasIndep_of_induce {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (h : HasIndep (G.induce (A : Set V)) k) : HasIndep G k := by
  rcases h with ⟨S, hind, hcard⟩
  refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, by simp [hcard]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨⟨x', hx'⟩, hxS, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨⟨y', hy'⟩, hyS, rfl⟩
  have hne : (⟨x', hx'⟩ : (A : Set V)) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
  exact hind hxS hyS hne

/-- A clique of size `k` inside `N(v)` extends with `v` to a clique of size `k + 1` in `G`. -/
lemma hasClique_succ_of_neighbor [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {k : ℕ}
    (h : HasClique (G.induce (G.neighborFinset v : Set V)) k) : HasClique G (k + 1) := by
  rcases h with ⟨S, hcl, hcard⟩
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not : v ∉ S' := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨⟨x, hx⟩, _, hxv⟩
    dsimp at hxv
    subst hxv
    exact G.loopless.irrefl x ((SimpleGraph.mem_neighborFinset G x x).mp (Finset.mem_coe.mp hx))
  refine ⟨insert v S', ?_, by rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hcard]⟩
  intro x hx y hy hxy
  rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact absurd rfl hxy
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨⟨y', hy'⟩, _, rfl⟩
      exact (SimpleGraph.mem_neighborFinset G x y').mp (Finset.mem_coe.mp hy')
  · rcases hy with rfl | hy
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨⟨x', hx'⟩, _, rfl⟩
      exact G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset G y x').mp (Finset.mem_coe.mp hx'))
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨⟨x', hx'⟩, hxS, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨⟨y', hy'⟩, hyS, rfl⟩
      exact hcl hxS hyS (fun h => hxy (congrArg Subtype.val h))

/-- Non-neighbors of `v` (excluding `v`). -/
def nonNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  Finset.univ.filter (fun u => u ≠ v ∧ ¬G.Adj v u)

lemma mem_nonNeighborFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v u : V} : u ∈ nonNeighborFinset G v ↔ u ≠ v ∧ ¬G.Adj v u := by
  simp [nonNeighborFinset]

lemma card_neighbor_add_nonNeighbor [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.neighborFinset v).card + (nonNeighborFinset G v).card + 1 = Fintype.card V := by
  have h1 : Disjoint (G.neighborFinset v) (nonNeighborFinset G v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (mem_nonNeighborFinset.mp hu2).2 ((SimpleGraph.mem_neighborFinset G v u).mp hu1)
  have h2 : v ∉ G.neighborFinset v ∪ nonNeighborFinset G v := by
    simp only [Finset.mem_union, mem_neighborFinset, mem_nonNeighborFinset, not_or]
    exact ⟨G.loopless.irrefl v, fun h => h.1 rfl⟩
  have huniv : insert v (G.neighborFinset v ∪ nonNeighborFinset G v) = Finset.univ := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset, mem_nonNeighborFinset,
      Finset.mem_univ, iff_true]
    by_cases huv : u = v
    · left; exact huv
    · by_cases hadj : G.Adj v u
      · right; left; exact hadj
      · right; right; exact ⟨huv, hadj⟩
  have hc := congrArg Finset.card huniv
  rw [Finset.card_insert_of_notMem h2, Finset.card_union_of_disjoint h1, Finset.card_univ] at hc
  omega

/-- An independent set of size `k` inside `nonNeighborFinset G v` extends with `v` to `k + 1`. -/
lemma hasIndep_succ_of_nonNeighbor [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {k : ℕ}
    (h : HasIndep (G.induce (nonNeighborFinset G v : Set V)) k) : HasIndep G (k + 1) := by
  rcases h with ⟨S, hind, hcard⟩
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not : v ∉ S' := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨⟨x, hx⟩, _, hxv⟩
    dsimp at hxv
    subst hxv
    exact (mem_nonNeighborFinset.mp (Finset.mem_coe.mp hx)).1 rfl
  refine ⟨insert v S', ?_, by rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hcard]⟩
  intro x hx y hy hxy
  rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact absurd rfl hxy
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨⟨y', hy'⟩, _, rfl⟩
      exact (mem_nonNeighborFinset.mp (Finset.mem_coe.mp hy')).2
  · rcases hy with rfl | hy
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨⟨x', hx'⟩, _, rfl⟩
      intro hadj
      exact (mem_nonNeighborFinset.mp (Finset.mem_coe.mp hx')).2 (G.symm.symm _ _ hadj)
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨⟨x', hx'⟩, hxS, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨⟨y', hy'⟩, hyS, rfl⟩
      exact hind hxS hyS (fun h => hxy (congrArg Subtype.val h))

/-- Every graph on `≥ k` vertices either has an edge (`K₂`) or is an independent set (`Iₖ`). -/
lemma ramsey_2_k [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hcard : k ≤ Fintype.card V) :
    HasClique G 2 ∨ HasIndep G k := by
  classical
  by_cases hedge : ∃ u v : V, G.Adj u v
  · rcases hedge with ⟨u, v, hadj⟩
    left
    have huv : u ≠ v := G.ne_of_adj hadj
    refine ⟨{u, v}, ?_, Finset.card_pair huv⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hadj
    · exact G.symm.symm _ _ hadj
    · exact absurd rfl hxy
  · right
    push Not at hedge
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hcard
    refine ⟨S, ?_, hScard⟩
    intro x _ y _ _
    exact hedge x y

/-- Duality: cliques in `Gᶜ` are independent sets in `G`. -/
lemma hasClique_compl_iff_hasIndep (G : SimpleGraph V) (k : ℕ) :
    HasClique Gᶜ k ↔ HasIndep G k := by
  constructor
  · rintro ⟨S, hcl, hc⟩
    refine ⟨S, ?_, hc⟩
    intro x hx y hy hxy
    exact (hcl hx hy hxy).2
  · rintro ⟨S, hind, hc⟩
    refine ⟨S, ?_, hc⟩
    intro x hx y hy hxy
    exact ⟨hxy, hind hx hy hxy⟩

/-- Duality: independent sets in `Gᶜ` are cliques in `G`. -/
lemma hasIndep_compl_iff_hasClique (G : SimpleGraph V) (k : ℕ) :
    HasIndep Gᶜ k ↔ HasClique G k := by
  constructor
  · rintro ⟨S, hind, hc⟩
    refine ⟨S, ?_, hc⟩
    intro x hx y hy hxy
    have hnot := hind hx hy hxy
    simp only [compl_adj, not_and, not_not] at hnot
    exact hnot hxy
  · rintro ⟨S, hcl, hc⟩
    refine ⟨S, ?_, hc⟩
    intro x hx y hy hxy
    simp only [compl_adj, not_and, not_not]
    intro _; exact hcl hx hy hxy

/-- Dual of `ramsey_2_k`: every graph on `≥ k` vertices has a `Kₖ` or an `I₂`. -/
lemma ramsey_k_2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hcard : k ≤ Fintype.card V) :
    HasClique G k ∨ HasIndep G 2 := by
  rcases ramsey_2_k Gᶜ hcard with h | h
  · right; exact (hasClique_compl_iff_hasIndep G 2).mp h
  · left; exact (hasIndep_compl_iff_hasClique G k).mp h

end BasicHelpers

section ClassicalRamsey

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ramsey `R(3, 3) = 6`:** Every graph on `≥ 6` vertices has a `K₃` or an `I₃`. -/
theorem ramsey_3_3 (G : SimpleGraph V) (hcard : 6 ≤ Fintype.card V) :
    HasClique G 3 ∨ HasIndep G 3 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have hsum := card_neighbor_add_nonNeighbor G v
  by_cases hN : 3 ≤ (G.neighborFinset v).card
  · have hsub : 3 ≤ Fintype.card (G.neighborFinset v : Set V) := by
      rw [card_coe_set]; exact hN
    rcases ramsey_2_k (G.induce (G.neighborFinset v : Set V)) hsub with hK2 | hI3
    · left; exact hasClique_succ_of_neighbor hK2
    · right; exact hasIndep_of_induce hI3
  · have hM : 3 ≤ (nonNeighborFinset G v).card := by omega
    have hsub : 3 ≤ Fintype.card (nonNeighborFinset G v : Set V) := by
      rw [card_coe_set]; exact hM
    rcases ramsey_k_2 (G.induce (nonNeighborFinset G v : Set V)) hsub with hK3 | hI2
    · left; exact hasClique_of_induce hK3
    · right; exact hasIndep_succ_of_nonNeighbor hI2

/-- **Ramsey `R(3, 4) = 9`:** Every graph on `≥ 9` vertices has a `K₃` or an `I₄`.
Uses `ramsey_3_3` and the Handshaking Lemma (`∑ deg = 2|E|`, contradicting `9 * 3 = 27`). -/
theorem ramsey_3_4 (G : SimpleGraph V) (hcard : 9 ≤ Fintype.card V) :
    HasClique G 3 ∨ HasIndep G 4 := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnoK3, hnoI4⟩
  have hdeg_le : ∀ v : V, G.degree v ≤ 3 := by
    intro v
    by_contra hgt
    have hge4 : 4 ≤ Fintype.card (G.neighborFinset v : Set V) := by
      rw [card_coe_set, ← SimpleGraph.degree]; omega
    rcases ramsey_2_k (G.induce (G.neighborFinset v : Set V)) hge4 with hK2 | hI4
    · exact hnoK3 (hasClique_succ_of_neighbor hK2)
    · exact hnoI4 (hasIndep_of_induce hI4)
  have hnon_le : ∀ v : V, (nonNeighborFinset G v).card ≤ 5 := by
    intro v
    by_contra hgt
    have hge6 : 6 ≤ Fintype.card (nonNeighborFinset G v : Set V) := by
      rw [card_coe_set]; omega
    rcases ramsey_3_3 (G.induce (nonNeighborFinset G v : Set V)) hge6 with hK3 | hI3
    · exact hnoK3 (hasClique_of_induce hK3)
    · exact hnoI4 (hasIndep_succ_of_nonNeighbor hI3)
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hsum₀ := card_neighbor_add_nonNeighbor G v₀
  have hcard9 : Fintype.card V = 9 := by
    have hd := hdeg_le v₀
    rw [SimpleGraph.degree] at hd
    have hn := hnon_le v₀
    omega
  have hdeg3 : ∀ v : V, G.degree v = 3 := by
    intro v
    have hsumv := card_neighbor_add_nonNeighbor G v
    have hd := hdeg_le v
    rw [SimpleGraph.degree] at hd ⊢
    have hn := hnon_le v
    omega
  have hshake := G.sum_degrees_eq_twice_card_edges
  have h27 : ∑ v : V, G.degree v = 27 := by
    simp [hdeg3, hcard9]
  omega

/-- **Ramsey `R(4, 3) = 9`:** Dual of `ramsey_3_4`. -/
theorem ramsey_4_3 (G : SimpleGraph V) (hcard : 9 ≤ Fintype.card V) :
    HasClique G 4 ∨ HasIndep G 3 := by
  rcases ramsey_3_4 Gᶜ hcard with h | h
  · right; exact (hasClique_compl_iff_hasIndep G 3).mp h
  · left; exact (hasIndep_compl_iff_hasClique G 4).mp h

/-- **Ramsey `R(4, 4) = 18`:** Every graph on `≥ 18` vertices has a `K₄` or an `I₄`. -/
theorem ramsey_4_4 (G : SimpleGraph V) (hcard : 18 ≤ Fintype.card V) :
    HasClique G 4 ∨ HasIndep G 4 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have hsum := card_neighbor_add_nonNeighbor G v
  by_cases hN : 9 ≤ (G.neighborFinset v).card
  · have hsub : 9 ≤ Fintype.card (G.neighborFinset v : Set V) := by
      rw [card_coe_set]; exact hN
    rcases ramsey_3_4 (G.induce (G.neighborFinset v : Set V)) hsub with hK3 | hI4
    · left; exact hasClique_succ_of_neighbor hK3
    · right; exact hasIndep_of_induce hI4
  · have hM : 9 ≤ (nonNeighborFinset G v).card := by omega
    have hsub : 9 ≤ Fintype.card (nonNeighborFinset G v : Set V) := by
      rw [card_coe_set]; exact hM
    rcases ramsey_4_3 (G.induce (nonNeighborFinset G v : Set V)) hsub with hK4 | hI3
    · left; exact hasClique_of_induce hK4
    · right; exact hasIndep_succ_of_nonNeighbor hI3

end ClassicalRamsey

section TihanyAlpha3

variable {V : Type*}

/-- From `AlphaLe G 3` we immediately get `¬ HasIndep G 4`. -/
lemma not_hasIndep4_of_alphaLe3 {G : SimpleGraph V} (hα : AlphaLe G 3) : ¬ HasIndep G 4 := by
  rintro ⟨S, hind, hcard⟩
  have hle := hα S hind
  omega

/-- **Theorem 1 (Unconditional Tihany `(3, t)` for `α(G) ≤ 3`):**
For every `t ≥ 3`, every finite graph with `α(G) ≤ 3` and `|V| ≥ 3 * t + 1` is
`(3, t)`-splittable (in particular `(3, 6)`-splittable for all `|V| ≥ 19`). -/
theorem tihany_3_t_of_alpha_le_3 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    (ht : 3 ≤ t) (hα : AlphaLe G 3) (hcard : 3 * t + 1 ≤ Fintype.card V) :
    IsSplittable G 3 t := by
  have h9 : 9 ≤ Fintype.card V := by omega
  rcases ramsey_3_4 G h9 with ⟨S, hS⟩ | hI4
  · refine ⟨S, Finset.univ \ S, Finset.disjoint_sdiff, ?_, ?_⟩
    · exact not_colorable_induce_of_clique (by omega) hS
    · apply not_colorable_of_alpha_mul_lt (alphaLe_induce hα (Finset.univ \ S))
      have hScard : S.card = 3 := hS.2
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, hScard]
      omega
  · exact absurd hI4 (not_hasIndep4_of_alphaLe3 hα)

/-- **Theorem 2 (Unconditional Tihany `(4, t)` for `α(G) ≤ 3`):**
For every `t ≥ 4`, every finite graph with `α(G) ≤ 3` and `|V| ≥ max 18 (3 * t + 2)` is
`(4, t)`-splittable (in particular `(4, 4)`- and `(4, 5)`-splittable for all `|V| ≥ 18`). -/
theorem tihany_4_t_of_alpha_le_3 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
    (ht : 4 ≤ t) (hα : AlphaLe G 3) (hcard : max 18 (3 * t + 2) ≤ Fintype.card V) :
    IsSplittable G 4 t := by
  have h18 : 18 ≤ Fintype.card V := le_trans (le_max_left _ _) hcard
  have h3t : 3 * t + 2 ≤ Fintype.card V := le_trans (le_max_right _ _) hcard
  rcases ramsey_4_4 G h18 with ⟨S, hS⟩ | hI4
  · refine ⟨S, Finset.univ \ S, Finset.disjoint_sdiff, ?_, ?_⟩
    · exact not_colorable_induce_of_clique (by omega) hS
    · apply not_colorable_of_alpha_mul_lt (alphaLe_induce hα (Finset.univ \ S))
      have hScard : S.card = 4 := hS.2
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, hScard]
      omega
  · exact absurd hI4 (not_hasIndep4_of_alphaLe3 hα)

/-- **Theorem 3 (Sharp `(4, 4)`-Splitting with a `K₄` for `|V| ≥ 14`, `α(G) ≤ 3`):**
Every finite graph with `α(G) ≤ 3`, `|V| ≥ 14`, and a `K₄` is `(4, 4)`-splittable. -/
theorem tihany_4_4_of_has_K4_and_alpha_le_3 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hcard : 14 ≤ Fintype.card V) (hK4 : HasClique G 4) :
    IsSplittable G 4 4 := by
  rcases hK4 with ⟨S, hS⟩
  refine ⟨S, Finset.univ \ S, Finset.disjoint_sdiff, ?_, ?_⟩
  · exact not_colorable_induce_of_clique (by omega) hS
  · apply not_colorable_of_alpha_mul_lt (alphaLe_induce hα (Finset.univ \ S))
    have hScard : S.card = 4 := hS.2
    rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hScard]
    omega

/-- **Theorem 4 (Exact Degree & Order Barrier for Residual `(K₄, I₄)`-Free Graphs):**
Every `K₄`-free graph with `α(G) ≤ 3` has maximum degree `≤ 8`, non-degree `≤ 8`, and order `≤ 17`. -/
theorem k4_free_alpha_le_3_bounds [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) :
    Fintype.card V ≤ 17 ∧ ∀ v : V, G.degree v ≤ 8 ∧ (nonNeighborFinset G v).card ≤ 8 := by
  have hnoI4 := not_hasIndep4_of_alphaLe3 hα
  have h17 : Fintype.card V ≤ 17 := by
    by_contra hgt
    rcases ramsey_4_4 G (by omega) with hK4 | hI4
    · exact hnoK4 hK4
    · exact hnoI4 hI4
  refine ⟨h17, fun v => ⟨?_, ?_⟩⟩
  · by_contra hgt
    have hge9 : 9 ≤ Fintype.card (G.neighborFinset v : Set V) := by
      rw [card_coe_set, ← SimpleGraph.degree]; omega
    rcases ramsey_3_4 (G.induce (G.neighborFinset v : Set V)) hge9 with hK3 | hI4
    · exact hnoK4 (hasClique_succ_of_neighbor hK3)
    · exact hnoI4 (hasIndep_of_induce hI4)
  · by_contra hgt
    have hge9 : 9 ≤ Fintype.card (nonNeighborFinset G v : Set V) := by
      rw [card_coe_set]; omega
    rcases ramsey_4_3 (G.induce (nonNeighborFinset G v : Set V)) hge9 with hK4 | hI3
    · exact hnoK4 (hasClique_of_induce hK4)
    · exact hnoI4 (hasIndep_succ_of_nonNeighbor hI3)

end TihanyAlpha3

end TihanyRamsey

#print axioms TihanyRamsey.ramsey_3_3
#print axioms TihanyRamsey.ramsey_3_4
#print axioms TihanyRamsey.ramsey_4_4
#print axioms TihanyRamsey.tihany_3_t_of_alpha_le_3
#print axioms TihanyRamsey.tihany_4_t_of_alpha_le_3
#print axioms TihanyRamsey.tihany_4_4_of_has_K4_and_alpha_le_3
#print axioms TihanyRamsey.k4_free_alpha_le_3_bounds

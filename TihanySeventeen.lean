import TihanyThirteen

/-!
# TihanySeventeen: Pure Book Proof of 6-Colorability of Every `(K₄, I₄)`-Free Graph on 17 Vertices

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

Proves **unconditionally** (`k4_free_17_six_colorable`, zero computer enumeration, zero `native_decide`,
zero `P₁₇` uniqueness needed!) that every `(K₄, I₄)`-free graph `G` on `17` vertices is `6`-colorable,
immediately closing the `|V| = 17` case of the Erdős–Lovász–Tihany conjecture `(4, 4)` for `α(G) ≤ 3`:

1. **Strongly Regular Structure `srg(17, 8, 3, 4)`:**
   - By `k4_free_alpha_le_3_bounds` (`R(3,4) = R(4,3) = 9`), every vertex has `|N(v)| = |M(v)| = 8`.
   - For every edge `u ~ v`, `N(u) ∩ N(v)` is independent (`≤ 3`); for every non-edge `u ≁ v`,
     `M(u) ∩ M(v)` is a clique (`≤ 3`).
   - Double-counting `e(N(v), M(v))` gives `32 ≤ e(N(v), M(v)) ≤ 32`, forcing equality everywhere:
     `N(v)` is `3`-regular triangle-free on `8` vertices, `M(v)^c` is `3`-regular triangle-free on `8`
     vertices, every `u ∈ N(v)` has `4` non-neighbors `A(u)` in `M(v)`, every `w ∈ M(v)` has `4`
     non-neighbors `S(w)` in `N(v)`, every edge `u ~ u'` in `N(v)` satisfies `|A(u) ∩ A(u')| = 2`,
     and every non-edge `w ≁ w'` in `M(v)` satisfies `S(w) ∩ S(w') = {u, u'}` (an edge of `N(v)`).
2. **`N(v) ≅ V₈ = C₈(1, 4)` (Wagner Graph) in 10 Lines:**
   - Pick `a₀ ∈ N(v)` with neighborhood `{x, y, z}` (`I₃`). The remaining `4` vertices `U` span
     exactly `3` edges (triangle-free), and cannot form `K₁,₃` (else center `+ {x,y,z}` is `I₄`).
     Hence `U` is a `P₄ = u₀ - u₁ - u₂ - u₃`, uniquely fixing all `12` edges of `V₈`!
3. **Edge–Non-Edge Bijection & Spoke-Covering Lemma:**
   - The map `{w, w'} ↦ S(w) ∩ S(w')` is a bijection from the `12` non-edges of `M(v)` to the `12`
     edges of `N(v) ≅ V₈`, with inverse `{u, u'} ↦ A(u) ∩ A(u')`.
   - Hence every `S(w)` spans **exactly `3` edges** of `V₈`, so no `S(w)` can contain two spokes
     (adjacent spokes span `4` edges `C₄`; opposite spokes span `2` edges).
   - Thus the `4` spoke images `A(vᵢ) ∩ A(vᵢ₊₄)` are pairwise disjoint and partition `M(v)`, so
     every `S(w)` contains a spoke of `V₈`.
4. **5-Line `A(v₄) \ A(v₀)` Non-Adjacency Proof & Explicit 6-Coloring:**
   - Let `A(v₀) ∩ A(v₄) = {w₈, w₉}` (a non-edge) and `A(v₄) \ A(v₀) = {w₁₀, w₁₁}`.
   - If `w₁₀ ~ w₁₁`, then `{v₀, w₁₀, w₁₁}` is a `K₃`, forcing `v₁` and `v₇` to each miss one of
     `w₁₀, w₁₁`; neither can miss both (`e(S(w)) = 3`), and missing `v₁` in `w₁₀` forces the
     spoke-free `S(w₁₀) = {v₁, v₂, v₃, v₄}`, while missing `v₇` forces `S(w₁₀) = {v₃, v₄, v₆, v₇}`,
     `S(w₁₁) = {v₁, v₂, v₄, v₅}`, where `{w₈, w₁₁, v₆, v₇}` (`K₄`) vs `{w₈, w₁₀, v₄, v₆/v₇}` (`I₄`)
     yields a 5-line contradiction!
   - Thus `w₁₀ ≁ w₁₁`! Color `{v₀, w₈, w₉}` (color `0`), `{v₄, w₁₀, w₁₁}` (color `1`), `N(v₄) ∩ M(v)`
     (triangle-free of size `4`, hence `2`-colorable into colors `2, 3`, placing `v` in color `2`),
     `{v₁, v₃, v₆}` (color `4`), and `{v₂, v₅, v₇}` (color `5`). Q.E.D.!

All proofs compile in Lean v4.31.0 + Mathlib v4.31.0 with zero `sorry`, zero `native_decide`,
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TihanySeventeen

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyNineAndFifteen
open TihanyJoinSplit TihanySmall TihanyThirteen

/-! ### Pure Finite Facts on the Wagner Graph `V₈ = C₈(1, 4)` (Computable `decide`, Zero Free Vars) -/

section V8Finite

/-- Adjacency predicate of the Wagner graph `V₈ = C₈(1, 4)` on `Fin 8`. -/
private def v8Adj (i j : Fin 8) : Prop :=
  (j.1 + 8 - i.1) % 8 = 1 ∨ (j.1 + 8 - i.1) % 8 = 4 ∨ (j.1 + 8 - i.1) % 8 = 7

private instance : DecidableRel v8Adj := fun i j => by unfold v8Adj; infer_instance

/-- Edges of `V₈` contained in a subset `T ⊆ Fin 8`. -/
private def v8Edges (T : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  (T.powersetCard 2).filter (fun p => ∀ i ∈ p, ∀ j ∈ p, i ≠ j → v8Adj i j)

private lemma v8Adj_symm {i j : Fin 8} (h : v8Adj i j) : v8Adj j i := by
  revert i j h; decide

private lemma mem_v8Edges_pair {T : Finset (Fin 8)} {i j : Fin 8}
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) (hadj : v8Adj i j) :
    ({i, j} : Finset (Fin 8)) ∈ v8Edges T := by
  have hadj' : v8Adj j i := v8Adj_symm hadj
  simp only [v8Edges, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact hadj'
    · exact absurd rfl hab

/-- Helper: every `p ∈ v8Edges T` equals `{i, j}` for some `i, j ∈ T` with `i < j` and `v8Adj i j`. -/
private lemma v8Edges_eq_pair {T : Finset (Fin 8)} {p : Finset (Fin 8)} (hp : p ∈ v8Edges T) :
    ∃ i ∈ T, ∃ j ∈ T, i < j ∧ v8Adj i j ∧ p = {i, j} := by
  have hsub : p ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
  have hcard : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  have hadj : ∀ a ∈ p, ∀ b ∈ p, a ≠ b → v8Adj a b := (Finset.mem_filter.mp hp).2
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, hsub (by simp), b, hsub (by simp), hlt, hadj a (by simp) b (by simp) hab, rfl⟩
  · exact ⟨b, hsub (by simp), a, hsub (by simp), hgt, hadj b (by simp) a (by simp) hab.symm,
      by ext x; simp [or_comm]⟩

/-- Helper: upper bound on `(v8Edges T).card` by listing all ordered adjacent pairs in `T`. -/
private lemma v8Edges_subset_of_pairs {T : Finset (Fin 8)} {L : Finset (Finset (Fin 8))}
    (h : ∀ i ∈ T, ∀ j ∈ T, i < j → v8Adj i j → ({i, j} : Finset (Fin 8)) ∈ L) :
    v8Edges T ⊆ L := by
  intro p hp
  rcases v8Edges_eq_pair hp with ⟨i, hi, j, hj, hij, hadj, rfl⟩
  exact h i hi j hj hij hadj

private lemma v8_spoke_adj (k : Fin 4) : v8Adj ⟨k.1, by omega⟩ ⟨k.1 + 4, by omega⟩ := by
  fin_cases k <;> decide

private lemma v8Adj_irrefl (i : Fin 8) : ¬ v8Adj i i := by revert i; decide

private def v8Nbrs (i : Fin 8) : Finset (Fin 8) := {i + 1, i + 4, i + 7}

private lemma v8Nbrs_card (i : Fin 8) : (v8Nbrs i).card = 3 := by revert i; decide

private lemma mem_v8Nbrs_iff (i k : Fin 8) : k ∈ v8Nbrs i ↔ v8Adj i k := by revert i k; decide

private lemma v8_two_spokes_card4 (a b : Fin 4) (hab : a ≠ b) :
    ({⟨a.1, by omega⟩, ⟨a.1 + 4, by omega⟩, ⟨b.1, by omega⟩, ⟨b.1 + 4, by omega⟩} : Finset (Fin 8)).card = 4 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- Helper: two adjacent spokes `{i, i+4, j, j+4}` with `v8Adj i j` and `v8Adj (i+4) (j+4)` span `≥ 4` edges. -/
private lemma v8_adj_spokes_ge4 {a b c d : Fin 8}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : v8Adj a b) (e2 : v8Adj c d) (e3 : v8Adj a c) (e4 : v8Adj b d)
    (d12 : ({a, b} : Finset (Fin 8)) ≠ {c, d}) (d13 : ({a, b} : Finset (Fin 8)) ≠ {a, c})
    (d14 : ({a, b} : Finset (Fin 8)) ≠ {b, d}) (d23 : ({c, d} : Finset (Fin 8)) ≠ {a, c})
    (d24 : ({c, d} : Finset (Fin 8)) ≠ {b, d}) (d34 : ({a, c} : Finset (Fin 8)) ≠ {b, d}) :
    (v8Edges ({a, b, c, d} : Finset (Fin 8))).card ≠ 3 := by
  have hsub : ({{a, b}, {c, d}, {a, c}, {b, d}} : Finset (Finset (Fin 8))) ⊆ v8Edges {a, b, c, d} := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_v8Edges_pair (by simp) (by simp) hab e1
    · exact mem_v8Edges_pair (by simp) (by simp) hcd e2
    · exact mem_v8Edges_pair (by simp) (by simp) hac e3
    · exact mem_v8Edges_pair (by simp) (by simp) hbd e4
  have hc : ({{a, b}, {c, d}, {a, c}, {b, d}} : Finset (Finset (Fin 8))).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [d12, d13, d14]),
      Finset.card_insert_of_notMem (by simp [d23, d24]),
      Finset.card_insert_of_notMem (by simp [d34]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

private lemma v8Edges_0426_le2 : (v8Edges ({0, 4, 2, 6} : Finset (Fin 8))).card ≤ 2 := by
  calc (v8Edges ({0, 4, 2, 6} : Finset (Fin 8))).card
      ≤ ({{0, 4}, {2, 6}} : Finset (Finset (Fin 8))).card := Finset.card_le_card (v8Edges_subset_of_pairs (by
        intro i hi j hj hij hadj
        fin_cases i <;> fin_cases j <;> simp_all [v8Adj]))
    _ ≤ 2 := by decide

private lemma v8Edges_1537_le2 : (v8Edges ({1, 5, 3, 7} : Finset (Fin 8))).card ≤ 2 := by
  calc (v8Edges ({1, 5, 3, 7} : Finset (Fin 8))).card
      ≤ ({{1, 5}, {3, 7}} : Finset (Finset (Fin 8))).card := Finset.card_le_card (v8Edges_subset_of_pairs (by
        intro i hi j hj hij hadj
        fin_cases i <;> fin_cases j <;> simp_all [v8Adj]))
    _ ≤ 2 := by decide

private lemma v8Edges_3416_le1 : (v8Edges ({3, 4, 1, 6} : Finset (Fin 8))).card ≤ 1 := by
  calc (v8Edges ({3, 4, 1, 6} : Finset (Fin 8))).card
      ≤ ({{3, 4}} : Finset (Finset (Fin 8))).card := Finset.card_le_card (v8Edges_subset_of_pairs (by
        intro i hi j hj hij hadj
        fin_cases i <;> fin_cases j <;> simp_all [v8Adj]))
    _ ≤ 1 := by decide

private lemma v8Edges_3417_le2 : (v8Edges ({3, 4, 1, 7} : Finset (Fin 8))).card ≤ 2 := by
  calc (v8Edges ({3, 4, 1, 7} : Finset (Fin 8))).card
      ≤ ({{3, 4}, {3, 7}} : Finset (Finset (Fin 8))).card := Finset.card_le_card (v8Edges_subset_of_pairs (by
        intro i hi j hj hij hadj
        fin_cases i <;> fin_cases j <;> simp_all [v8Adj]))
    _ ≤ 2 := by decide

private lemma v8Edges_4571_le2 : (v8Edges ({4, 5, 7, 1} : Finset (Fin 8))).card ≤ 2 := by
  calc (v8Edges ({4, 5, 7, 1} : Finset (Fin 8))).card
      ≤ ({{4, 5}, {1, 5}} : Finset (Finset (Fin 8))).card := Finset.card_le_card (v8Edges_subset_of_pairs (by
        intro i hi j hj hij hadj
        fin_cases i <;> fin_cases j <;> simp_all [v8Adj]))
    _ ≤ 2 := by decide

private lemma v8Edges_4572_le1 : (v8Edges ({4, 5, 7, 2} : Finset (Fin 8))).card ≤ 1 := by
  calc (v8Edges ({4, 5, 7, 2} : Finset (Fin 8))).card
      ≤ ({{4, 5}} : Finset (Finset (Fin 8))).card := Finset.card_le_card (v8Edges_subset_of_pairs (by
        intro i hi j hj hij hadj
        fin_cases i <;> fin_cases j <;> simp_all [v8Adj]))
    _ ≤ 1 := by decide

private lemma v8_two_spokes_edges_ne3 (a b : Fin 4) (hab : a ≠ b) :
    (v8Edges ({⟨a.1, by omega⟩, ⟨a.1 + 4, by omega⟩, ⟨b.1, by omega⟩, ⟨b.1 + 4, by omega⟩} : Finset (Fin 8))).card ≠ 3 := by
  have hsym : ∀ x y z w : Fin 8, ({x, y, z, w} : Finset (Fin 8)) = {z, w, x, y} := by
    intro x y z w; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hswap34 : ∀ x y z w : Fin 8, ({x, y, z, w} : Finset (Fin 8)) = {x, y, w, z} := by
    intro x y z w; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  fin_cases a <;> fin_cases b <;> dsimp only
  · exact absurd rfl hab
  · exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change (v8Edges {0, 4, 2, 6}).card ≠ 3; have := v8Edges_0426_le2; omega
  · rw [hswap34]; exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [hsym]; exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd rfl hab
  · exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change (v8Edges {1, 5, 3, 7}).card ≠ 3; have := v8Edges_1537_le2; omega
  · rw [hsym]; change (v8Edges {0, 4, 2, 6}).card ≠ 3; have := v8Edges_0426_le2; omega
  · rw [hsym]; exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd rfl hab
  · exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [hsym, hswap34]; exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [hsym]; change (v8Edges {1, 5, 3, 7}).card ≠ 3; have := v8Edges_1537_le2; omega
  · rw [hsym]; exact v8_adj_spokes_ge4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact absurd rfl hab

private lemma v8_fin34 (T : Finset (Fin 8)) (hT4 : T.card = 4) (hTe3 : (v8Edges T).card = 3)
    (hTsp : ∃ k : Fin 4, ⟨k.1, by omega⟩ ∈ T ∧ ⟨k.1 + 4, by omega⟩ ∈ T)
    (h3 : (3 : Fin 8) ∈ T) (h4 : (4 : Fin 8) ∈ T) (h0 : (0 : Fin 8) ∉ T) (h5 : (5 : Fin 8) ∉ T) :
    (1 : Fin 8) ∉ T ∧ ((7 : Fin 8) ∈ T → T = {3, 4, 2, 7} ∨ T = {3, 4, 6, 7}) := by
  have hsub : T \ {3, 4} ⊆ {1, 2, 6, 7} := by
    intro i hi
    have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
    have hi34 : i ∉ ({3, 4} : Finset (Fin 8)) := (Finset.mem_sdiff.mp hi).2
    fin_cases i
    · exact absurd hiT h0
    · decide
    · decide
    · exact absurd (by decide : (3 : Fin 8) ∈ ({3, 4} : Finset (Fin 8))) hi34
    · exact absurd (by decide : (4 : Fin 8) ∈ ({3, 4} : Finset (Fin 8))) hi34
    · exact absurd hiT h5
    · decide
    · decide
  have hc2 : (T \ {3, 4}).card = 2 := by
    have h34sub : ({3, 4} : Finset (Fin 8)) ⊆ T := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset h34sub, hT4]; decide
  rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hsd⟩
  have hTeq : T = {3, 4, a, b} := by
    ext i; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      by_cases h34 : i = 3 ∨ i = 4
      · rcases h34 with rfl | rfl <;> simp
      · have : i ∈ T \ {3, 4} := Finset.mem_sdiff.mpr ⟨hi, by simp [h34]⟩
        rw [hsd] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact h3
      · exact h4
      · exact (Finset.mem_sdiff.mp (by rw [hsd]; simp)).1
      · exact (Finset.mem_sdiff.mp (by rw [hsd]; simp)).1
  have ha_in : a ∈ ({1, 2, 6, 7} : Finset (Fin 8)) := hsub (by rw [hsd]; simp)
  have hb_in : b ∈ ({1, 2, 6, 7} : Finset (Fin 8)) := hsub (by rw [hsd]; simp)
  have h1_not : (1 : Fin 8) ∉ T := by
    intro h1
    -- One of {a, b} is 1, and the other is in {2, 6, 7}
    have hother : ∃ y ∈ ({2, 6, 7} : Finset (Fin 8)), T = {3, 4, 1, y} := by
      rw [hTeq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | rfl | rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨b, by fin_cases b <;> simp_all, hTeq⟩
      · exact ⟨a, by fin_cases a <;> simp_all, by rw [hTeq]; ext x; simp; tauto⟩
    rcases hother with ⟨y, hy, hTy⟩
    rw [hTy] at hTe3 hTsp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · -- {3, 4, 1, 2} has no spoke
      rcases hTsp with ⟨k, hk1, hk2⟩
      fin_cases k <;> simp at hk1 hk2
    · -- {3, 4, 1, 6} has ≤ 1 edge
      have hle := v8Edges_3416_le1; omega
    · -- {3, 4, 1, 7} has ≤ 2 edges
      have hle := v8Edges_3417_le2; omega
  refine ⟨h1_not, fun h7 => ?_⟩
  have h7ab : a = 7 ∨ b = 7 := by
    rw [hTeq] at h7; simp only [Finset.mem_insert, Finset.mem_singleton] at h7
    rcases h7 with h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have ha1 : a ≠ 1 := fun h => h1_not (by rw [hTeq, h]; simp)
  have hb1 : b ≠ 1 := fun h => h1_not (by rw [hTeq, h]; simp)
  rcases h7ab with rfl | rfl
  · have hb26 : b = 2 ∨ b = 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with rfl | rfl | rfl | rfl
      · exact absurd rfl hb1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hab
    rcases hb26 with rfl | rfl
    · left; rw [hTeq]; ext x; simp; tauto
    · right; rw [hTeq]; ext x; simp; tauto
  · have ha26 : a = 2 ∨ a = 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with rfl | rfl | rfl | rfl
      · exact absurd rfl ha1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hab
    rcases ha26 with rfl | rfl
    · left; exact hTeq
    · right; exact hTeq

private lemma v8_fin45 (T : Finset (Fin 8)) (hT4 : T.card = 4) (hTe3 : (v8Edges T).card = 3)
    (hTsp : ∃ k : Fin 4, ⟨k.1, by omega⟩ ∈ T ∧ ⟨k.1 + 4, by omega⟩ ∈ T)
    (h4 : (4 : Fin 8) ∈ T) (h5 : (5 : Fin 8) ∈ T) (h0 : (0 : Fin 8) ∉ T) (h3 : (3 : Fin 8) ∉ T) :
    (7 : Fin 8) ∉ T ∧ ((1 : Fin 8) ∈ T → T = {4, 5, 1, 2} ∨ T = {4, 5, 1, 6}) := by
  have hsub : T \ {4, 5} ⊆ {1, 2, 6, 7} := by
    intro i hi
    have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
    have hi45 : i ∉ ({4, 5} : Finset (Fin 8)) := (Finset.mem_sdiff.mp hi).2
    fin_cases i
    · exact absurd hiT h0
    · decide
    · decide
    · exact absurd hiT h3
    · exact absurd (by decide : (4 : Fin 8) ∈ ({4, 5} : Finset (Fin 8))) hi45
    · exact absurd (by decide : (5 : Fin 8) ∈ ({4, 5} : Finset (Fin 8))) hi45
    · decide
    · decide
  have hc2 : (T \ {4, 5}).card = 2 := by
    have h45sub : ({4, 5} : Finset (Fin 8)) ⊆ T := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset h45sub, hT4]; decide
  rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hsd⟩
  have hTeq : T = {4, 5, a, b} := by
    ext i; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      by_cases h45 : i = 4 ∨ i = 5
      · rcases h45 with rfl | rfl <;> simp
      · have : i ∈ T \ {4, 5} := Finset.mem_sdiff.mpr ⟨hi, by simp [h45]⟩
        rw [hsd] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact h4
      · exact h5
      · exact (Finset.mem_sdiff.mp (by rw [hsd]; simp)).1
      · exact (Finset.mem_sdiff.mp (by rw [hsd]; simp)).1
  have ha_in : a ∈ ({1, 2, 6, 7} : Finset (Fin 8)) := hsub (by rw [hsd]; simp)
  have hb_in : b ∈ ({1, 2, 6, 7} : Finset (Fin 8)) := hsub (by rw [hsd]; simp)
  have h7_not : (7 : Fin 8) ∉ T := by
    intro h7
    have hother : ∃ y ∈ ({1, 2, 6} : Finset (Fin 8)), T = {4, 5, 7, y} := by
      rw [hTeq] at h7; simp only [Finset.mem_insert, Finset.mem_singleton] at h7
      rcases h7 with h | h | rfl | rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨b, by fin_cases b <;> simp_all, hTeq⟩
      · exact ⟨a, by fin_cases a <;> simp_all, by rw [hTeq]; ext x; simp; tauto⟩
    rcases hother with ⟨y, hy, hTy⟩
    rw [hTy] at hTe3 hTsp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · -- {4, 5, 7, 1} has ≤ 2 edges
      have hle := v8Edges_4571_le2; omega
    · -- {4, 5, 7, 2} has ≤ 1 edge
      have hle := v8Edges_4572_le1; omega
    · -- {4, 5, 7, 6} has no spoke
      rcases hTsp with ⟨k, hk1, hk2⟩
      fin_cases k <;> simp at hk1 hk2
  refine ⟨h7_not, fun h1 => ?_⟩
  have h1ab : a = 1 ∨ b = 1 := by
    rw [hTeq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have ha7 : a ≠ 7 := fun h => h7_not (by rw [hTeq, h]; simp)
  have hb7 : b ≠ 7 := fun h => h7_not (by rw [hTeq, h]; simp)
  rcases h1ab with rfl | rfl
  · have hb26 : b = 2 ∨ b = 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hb7
    rcases hb26 with rfl | rfl
    · left; exact hTeq
    · right; exact hTeq
  · have ha26 : a = 2 ∨ a = 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl ha7
    rcases ha26 with rfl | rfl
    · left; rw [hTeq]; ext x; simp; tauto
    · right; rw [hTeq]; ext x; simp; tauto

end V8Finite

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_coe_set' {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card ↥(S : Set α) = S.card := by simp

/-- Helper: if `f x ≤ g x` on `s` and `∑ x ∈ s, f x = ∑ x ∈ s, g x`, then `f x = g x` on `s`. -/
private lemma eq_of_le_of_sum_eq {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  by_contra hne
  have hlt : f x < g x := Nat.lt_of_le_of_ne (hle x hx) hne
  have hlt_sum : ∑ y ∈ s, f y < ∑ y ∈ s, g y :=
    Finset.sum_lt_sum hle ⟨x, hx, hlt⟩
  omega

omit [Fintype V] in
/-- Helper: a `4`-element independent set contradicts `α(G) ≤ 3`. -/
private lemma absurd_indep4 {G : SimpleGraph V} (hα : AlphaLe G 3) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d)
    (nbc : ¬ G.Adj b c) (nbd : ¬ G.Adj b d) (ncd : ¬ G.Adj c d) : False := by
  have hcard : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hindep : G.IsIndepSet (({a, b, c, d} : Finset V) : Set V) := by
    intro x hx y hy _ hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact G.loopless.irrefl _ hxy
    · exact nab hxy
    · exact nac hxy
    · exact nad hxy
    · exact nab (G.symm.symm _ _ hxy)
    · exact G.loopless.irrefl _ hxy
    · exact nbc hxy
    · exact nbd hxy
    · exact nac (G.symm.symm _ _ hxy)
    · exact nbc (G.symm.symm _ _ hxy)
    · exact G.loopless.irrefl _ hxy
    · exact ncd hxy
    · exact nad (G.symm.symm _ _ hxy)
    · exact nbd (G.symm.symm _ _ hxy)
    · exact ncd (G.symm.symm _ _ hxy)
    · exact G.loopless.irrefl _ hxy
  have hle := hα {a, b, c, d} hindep
  omega

omit [Fintype V] in
/-- Helper: a `4`-clique contradicts `¬ HasClique G 4`. -/
private lemma absurd_clique4 {G : SimpleGraph V} (hnoK4 : ¬ HasClique G 4) {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False :=
  hnoK4 (hasClique4_of_quad hab hac had hbc hbd hcd)

/-! ### Step 1 & 2: Strongly Regular Parameters `srg(17, 8, 3, 4)` -/

section SRG17

private lemma deg_and_nondeg_eq_eight {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 17) (v : V) :
    (G.neighborFinset v).card = 8 ∧ (nonNeighborFinset G v).card = 8 := by
  have hb := (k4_free_alpha_le_3_bounds hα hnoK4).2 v
  have hdeg_le : (G.neighborFinset v).card ≤ 8 := hb.1
  have hnon_le : (nonNeighborFinset G v).card ≤ 8 := hb.2
  have hpart : (G.neighborFinset v).card + (nonNeighborFinset G v).card + 1 = Fintype.card V := by
    have hdisj1 : Disjoint (G.neighborFinset v) (nonNeighborFinset G v) := by
      rw [Finset.disjoint_left]
      intro u huN huM
      have h1 : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp huN
      have h2 : ¬ G.Adj v u := (Finset.mem_filter.mp huM).2.2
      exact h2 h1
    have hv_not : v ∉ G.neighborFinset v ∪ nonNeighborFinset G v := by
      intro hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h1)
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have huniv : insert v (G.neighborFinset v ∪ nonNeighborFinset G v) = Finset.univ := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset,
        nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases huv : u = v
      · exact Or.inl huv
      · by_cases hadj : G.Adj v u
        · exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr ⟨huv, hadj⟩)
    have hc := congrArg Finset.card huniv
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ] at hc
    omega
  omega

private lemma common_neighbors_le_three {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) {u v : V} (huv : G.Adj u v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3 := by
  apply hα
  intro x hx y hy _ hxy
  have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_inter.mp hx).1
  have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp (Finset.mem_inter.mp hx).2
  have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp (Finset.mem_inter.mp hy).1
  have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp (Finset.mem_inter.mp hy).2
  exact absurd_clique4 hnoK4 huv hux huy hvx hvy hxy

private lemma common_nonNeighbors_clique {G : SimpleGraph V}
    (hα : AlphaLe G 3) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.IsClique ((nonNeighborFinset G u ∩ nonNeighborFinset G v : Finset V) : Set V) := by
  intro x hx y hy hxy
  by_contra hno
  have hxu : x ≠ u := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2.1
  have hxv : x ≠ v := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2.1
  have hyu : y ≠ u := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2.1
  have hyv : y ≠ v := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.1
  have hnux : ¬ G.Adj u x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2.2
  have hnvx : ¬ G.Adj v x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2.2
  have hnuy : ¬ G.Adj u y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2.2
  have hnvy : ¬ G.Adj v y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.2
  exact absurd_indep4 hα hne hxu.symm hyu.symm hxv.symm hyv.symm hxy
    hnadj hnux hnuy hnvx hnvy hno

private lemma common_nonNeighbors_le_three {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (nonNeighborFinset G u ∩ nonNeighborFinset G v).card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ (nonNeighborFinset G u ∩ nonNeighborFinset G v).card := by omega
  rcases Finset.exists_subset_card_eq hge4 with ⟨K, hKsub, hKcard⟩
  exact hnoK4 ⟨K, fun x hx y hy hxy => common_nonNeighbors_clique hα hne hnadj (hKsub hx) (hKsub hy) hxy, hKcard⟩

/-- Strongly regular identities at any base vertex `v` in a `(K₄, I₄)`-free `17`-vertex graph. -/
private lemma srg17_local {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 17) (v : V) :
    (∀ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card = 3 ∧
      (nonNeighborFinset G u ∩ nonNeighborFinset G v).card = 4) ∧
    (∀ w ∈ nonNeighborFinset G v, (nonNeighborFinset G w ∩ nonNeighborFinset G v).card = 3 ∧
      (nonNeighborFinset G w ∩ G.neighborFinset v).card = 4) := by
  let N := G.neighborFinset v
  let M := nonNeighborFinset G v
  have hNM_card := deg_and_nondeg_eq_eight hα hnoK4 hcard v
  have hN8 : N.card = 8 := hNM_card.1
  have hM8 : M.card = 8 := hNM_card.2
  -- For each u ∈ N: (N_u ∩ M).card = 7 - (N_u ∩ N).card ≥ 4
  have hu_split : ∀ u ∈ N,
      (G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ M).card + 1 = 8 := by
    intro u hu
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hvu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr (G.symm.symm _ _ huv)
    have hdisj : Disjoint (G.neighborFinset u ∩ N) (G.neighborFinset u ∩ M) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2.2
        ((SimpleGraph.mem_neighborFinset G v x).mp (Finset.mem_inter.mp hx1).2)
    have hv_not : v ∉ (G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ M) := by
      intro hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp (Finset.mem_inter.mp h1).2)
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1 rfl
    have heq : insert v ((G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ M)) = G.neighborFinset u := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, M, N, nonNeighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
        · exact G.symm.symm _ _ huv
        · exact h
        · exact h
      · intro hux
        by_cases hxv : x = v
        · exact Or.inl hxv
        · by_cases hvx : G.Adj v x
          · exact Or.inr (Or.inl ⟨hux, hvx⟩)
          · exact Or.inr (Or.inr ⟨hux, hxv, hvx⟩)
    have hc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj,
      (deg_and_nondeg_eq_eight hα hnoK4 hcard u).1] at hc
    omega
  have hu_ge4 : ∀ u ∈ N, 4 ≤ (G.neighborFinset u ∩ M).card := by
    intro u hu
    have hle3 := common_neighbors_le_three hα hnoK4 ((SimpleGraph.mem_neighborFinset G v u).mp hu)
    have hsp := hu_split u hu
    have hcomm : (G.neighborFinset u ∩ N).card = (G.neighborFinset v ∩ G.neighborFinset u).card := by
      rw [Finset.inter_comm]
    omega
  -- For each w ∈ M: (N_w ∩ N).card + (N_w ∩ M).card = 8 and (N_w ∩ M).card + (M_w ∩ M).card + 1 = 8
  have hw_split_M : ∀ w ∈ M,
      (G.neighborFinset w ∩ M).card + (nonNeighborFinset G w ∩ M).card + 1 = 8 := by
    intro w hw
    have hdisj : Disjoint (G.neighborFinset w ∩ M) (nonNeighborFinset G w ∩ M) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2.2
        ((SimpleGraph.mem_neighborFinset G w x).mp (Finset.mem_inter.mp hx1).1)
    have hw_not : w ∉ (G.neighborFinset w ∩ M) ∪ (nonNeighborFinset G w ∩ M) := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact G.loopless.irrefl w ((SimpleGraph.mem_neighborFinset G w w).mp (Finset.mem_inter.mp h1).1)
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2.1 rfl
    have heq : insert w ((G.neighborFinset w ∩ M) ∪ (nonNeighborFinset G w ∩ M)) = M := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, nonNeighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨_, h⟩ | ⟨_, h⟩)
        · exact hw
        · exact h
        · exact h
      · intro hxM
        by_cases hxw : x = w
        · exact Or.inl hxw
        · by_cases hwx : G.Adj w x
          · exact Or.inr (Or.inl ⟨hwx, hxM⟩)
          · exact Or.inr (Or.inr ⟨⟨hxw, hwx⟩, hxM⟩)
    have hc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, hM8] at hc
    omega
  have hw_split_N : ∀ w ∈ M,
      (G.neighborFinset w ∩ N).card + (G.neighborFinset w ∩ M).card = 8 := by
    intro w hw
    have hdisj : Disjoint (G.neighborFinset w ∩ N) (G.neighborFinset w ∩ M) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2.2
        ((SimpleGraph.mem_neighborFinset G v x).mp (Finset.mem_inter.mp hx1).2)
    have heq : (G.neighborFinset w ∩ N) ∪ (G.neighborFinset w ∩ M) = G.neighborFinset w := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        M, N, nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hwx
        have hxv : x ≠ v := by
          rintro rfl
          exact (Finset.mem_filter.mp hw).2.2 (G.symm.symm _ _ hwx)
        by_cases hvx : G.Adj v x
        · exact Or.inl ⟨hwx, hvx⟩
        · exact Or.inr ⟨hwx, hxv, hvx⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hdisj, (deg_and_nondeg_eq_eight hα hnoK4 hcard w).1] at hc
    exact hc
  have hw_le4 : ∀ w ∈ M, (G.neighborFinset w ∩ N).card ≤ 4 := by
    intro w hw
    have hw_ne : w ≠ v := (Finset.mem_filter.mp hw).2.1
    have hw_nadj : ¬ G.Adj v w := (Finset.mem_filter.mp hw).2.2
    have hle3 := common_nonNeighbors_le_three hα hnoK4 hw_ne (fun h => hw_nadj (G.symm.symm _ _ h))
    have h1 := hw_split_M w hw
    have h2 := hw_split_N w hw
    dsimp only [M, N] at h1 h2 ⊢
    omega
  -- Double counting edges between N and M
  have hdouble : ∑ u ∈ N, (G.neighborFinset u ∩ M).card = ∑ w ∈ M, (G.neighborFinset w ∩ N).card := by
    have hL : ∀ u ∈ N, (G.neighborFinset u ∩ M).card = ∑ w ∈ M, if G.Adj u w then 1 else 0 := by
      intro u _
      rw [← Finset.card_filter]
      congr 1; ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hR : ∀ w ∈ M, (G.neighborFinset w ∩ N).card = ∑ u ∈ N, if G.Adj u w then 1 else 0 := by
      intro w _
      rw [← Finset.card_filter]
      congr 1; ext u
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, G.symm.symm _ _ h1⟩, fun ⟨h1, h2⟩ => ⟨G.symm.symm _ _ h2, h1⟩⟩
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  have hsumL_ge : 32 ≤ ∑ u ∈ N, (G.neighborFinset u ∩ M).card := by
    calc 32 = ∑ _u ∈ N, 4 := by simp [hN8]
      _ ≤ ∑ u ∈ N, (G.neighborFinset u ∩ M).card := Finset.sum_le_sum hu_ge4
  have hsumR_le : ∑ w ∈ M, (G.neighborFinset w ∩ N).card ≤ 32 := by
    calc ∑ w ∈ M, (G.neighborFinset w ∩ N).card ≤ ∑ _w ∈ M, 4 := Finset.sum_le_sum hw_le4
      _ = 32 := by simp [hM8]
  have hsumL_eq : ∑ u ∈ N, (G.neighborFinset u ∩ M).card = ∑ _u ∈ N, 4 := by
    simp only [Finset.sum_const, smul_eq_mul, hN8]; omega
  have hsumR_eq : ∑ w ∈ M, (G.neighborFinset w ∩ N).card = ∑ _w ∈ M, 4 := by
    simp only [Finset.sum_const, smul_eq_mul, hM8]; omega
  have hu_eq4 : ∀ u ∈ N, (G.neighborFinset u ∩ M).card = 4 := by
    intro u hu
    exact (eq_of_le_of_sum_eq hu_ge4 hsumL_eq.symm u hu).symm
  have hw_eq4 : ∀ w ∈ M, (G.neighborFinset w ∩ N).card = 4 :=
    eq_of_le_of_sum_eq hw_le4 hsumR_eq
  refine ⟨?_, ?_⟩
  · intro u hu
    have hsp := hu_split u hu
    have h4 := hu_eq4 u hu
    have hN_M_part : (G.neighborFinset u ∩ M).card + (nonNeighborFinset G u ∩ M).card = 8 := by
      have hdisj : Disjoint (G.neighborFinset u ∩ M) (nonNeighborFinset G u ∩ M) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2.2
          ((SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_inter.mp hx1).1)
      have heq : (G.neighborFinset u ∩ M) ∪ (nonNeighborFinset G u ∩ M) = M := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hxM
          have hxu : x ≠ u := by
            rintro rfl
            exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hu)
          by_cases hux : G.Adj u x
          · exact Or.inl ⟨hux, hxM⟩
          · exact Or.inr ⟨⟨hxu, hux⟩, hxM⟩
      have hc := congrArg Finset.card heq
      rw [Finset.card_union_of_disjoint hdisj, hM8] at hc
      exact hc
    dsimp only [N, M] at hsp h4 hN_M_part
    exact ⟨by omega, by omega⟩
  · intro w hw
    have h1 := hw_split_M w hw
    have h2 := hw_split_N w hw
    have h4 := hw_eq4 w hw
    have hM_N_part : (G.neighborFinset w ∩ N).card + (nonNeighborFinset G w ∩ N).card = 8 := by
      have hdisj : Disjoint (G.neighborFinset w ∩ N) (nonNeighborFinset G w ∩ N) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2.2
          ((SimpleGraph.mem_neighborFinset G w x).mp (Finset.mem_inter.mp hx1).1)
      have heq : (G.neighborFinset w ∩ N) ∪ (nonNeighborFinset G w ∩ N) = N := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hxN
          have hxw : x ≠ w := by
            rintro rfl
            exact (Finset.mem_filter.mp hw).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hxN)
          by_cases hwx : G.Adj w x
          · exact Or.inl ⟨hwx, hxN⟩
          · exact Or.inr ⟨⟨hxw, hwx⟩, hxN⟩
      have hc := congrArg Finset.card heq
      rw [Finset.card_union_of_disjoint hdisj, hN8] at hc
      exact hc
    dsimp only [N, M] at h1 h2 h4 hM_N_part
    exact ⟨by omega, by omega⟩

end SRG17

/-! ### Step 3: Every `3`-Regular Triangle-Free `8`-Vertex Graph with `α ≤ 3` is `V₈ = C₈(1, 4)` -/

section WagnerV8

set_option maxHeartbeats 800000 in
/-- **10-Line Wagner Graph Characterization:**
If `N ⊆ V` has `|N| = 8`, `G[N]` is `3`-regular and triangle-free, and `α(G) ≤ 3`, then there
exists an injection `f : Fin 8 → V` enumerating `N` such that `G.Adj (f i) (f j) ↔ v8Adj i j`. -/
private lemma exists_v8_labeling {G : SimpleGraph V}
    (hα : AlphaLe G 3) {N : Finset V} (hN8 : N.card = 8)
    (hnoK3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hreg3 : ∀ u ∈ N, (G.neighborFinset u ∩ N).card = 3) :
    ∃ f : Fin 8 → V, Function.Injective f ∧
      (∀ i, f i ∈ N) ∧ (∀ u ∈ N, ∃ i, f i = u) ∧
      (∀ i j, G.Adj (f i) (f j) ↔ v8Adj i j) := by
  -- Pick a₀ ∈ N and its 3 neighbors {x, y, z} ⊆ N
  have hN_ne : N.Nonempty := Finset.card_pos.mp (by omega)
  rcases hN_ne with ⟨a₀, ha₀N⟩
  let Na := G.neighborFinset a₀ ∩ N
  have hNa3 : Na.card = 3 := hreg3 a₀ ha₀N
  rcases Finset.card_eq_three.mp hNa3 with ⟨x, y, z, hxy, hxz, hyz, hNa_eq⟩
  have hxNa : x ∈ Na := by rw [hNa_eq]; simp
  have hyNa : y ∈ Na := by rw [hNa_eq]; simp
  have hzNa : z ∈ Na := by rw [hNa_eq]; simp
  have hxN : x ∈ N := (Finset.mem_inter.mp hxNa).2
  have hyN : y ∈ N := (Finset.mem_inter.mp hyNa).2
  have hzN : z ∈ N := (Finset.mem_inter.mp hzNa).2
  have ha0x : G.Adj a₀ x := (SimpleGraph.mem_neighborFinset G a₀ x).mp (Finset.mem_inter.mp hxNa).1
  have ha0y : G.Adj a₀ y := (SimpleGraph.mem_neighborFinset G a₀ y).mp (Finset.mem_inter.mp hyNa).1
  have ha0z : G.Adj a₀ z := (SimpleGraph.mem_neighborFinset G a₀ z).mp (Finset.mem_inter.mp hzNa).1
  -- {x, y, z} is an independent set (since N is triangle-free)
  have hnxy : ¬ G.Adj x y := fun h => hnoK3 a₀ ha₀N x hxN y hyN ⟨ha0x, ha0y, h⟩
  have hnxz : ¬ G.Adj x z := fun h => hnoK3 a₀ ha₀N x hxN z hzN ⟨ha0x, ha0z, h⟩
  have hnyz : ¬ G.Adj y z := fun h => hnoK3 a₀ ha₀N y hyN z hzN ⟨ha0y, ha0z, h⟩
  -- Let U := N \ ({a₀} ∪ {x, y, z}); |U| = 4
  let U : Finset V := N \ insert a₀ Na
  have ha0_not_Na : a₀ ∉ Na := fun h =>
    G.loopless.irrefl a₀ ((SimpleGraph.mem_neighborFinset G a₀ a₀).mp (Finset.mem_inter.mp h).1)
  have hins_sub : insert a₀ Na ⊆ N := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwNa
    · exact ha₀N
    · exact (Finset.mem_inter.mp hwNa).2
  have hU4 : U.card = 4 := by
    rw [Finset.card_sdiff_of_subset hins_sub, Finset.card_insert_of_notMem ha0_not_Na, hN8, hNa3]
  -- Every u ∈ U is non-adjacent to a₀ and has degree in Na equal to 3 - deg_U(u)
  have hu_nadj_a0 : ∀ u ∈ U, ¬ G.Adj a₀ u := by
    intro u hu hadj
    have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
    have huNa : u ∈ Na := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a₀ u).mpr hadj, huN⟩
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem huNa)
  have hu_split : ∀ u ∈ U, (G.neighborFinset u ∩ Na).card + (G.neighborFinset u ∩ U).card = 3 := by
    intro u hu
    have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
    have hdisj : Disjoint (G.neighborFinset u ∩ Na) (G.neighborFinset u ∩ U) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hw1).2)
    have heq : (G.neighborFinset u ∩ Na) ∪ (G.neighborFinset u ∩ U) = G.neighborFinset u ∩ N := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
        Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h1, (Finset.mem_inter.mp h2).2⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨huw, hwN⟩
        have hwa0 : w ≠ a₀ := by
          rintro rfl; exact hu_nadj_a0 u hu (G.symm.symm _ _ huw)
        by_cases hwNa : w ∈ Na
        · exact Or.inl ⟨huw, hwNa⟩
        · exact Or.inr ⟨huw, hwN, by push Not; exact ⟨hwa0, hwNa⟩⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hdisj, hreg3 u huN] at hc
    exact hc
  -- Every w ∈ Na has (N_w ∩ U).card = 2
  have hw_U2 : ∀ w ∈ Na, (G.neighborFinset w ∩ U).card = 2 := by
    intro w hw
    have hwN : w ∈ N := (Finset.mem_inter.mp hw).2
    have hwa0 : G.Adj a₀ w := (SimpleGraph.mem_neighborFinset G a₀ w).mp (Finset.mem_inter.mp hw).1
    have hsub : insert a₀ (G.neighborFinset w ∩ U) = G.neighborFinset w ∩ N := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset, U,
        Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨h1, h2, _⟩)
        · exact ⟨G.symm.symm _ _ hwa0, ha₀N⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨hwt, htN⟩
        by_cases hta0 : t = a₀
        · exact Or.inl hta0
        · right
          refine ⟨hwt, htN, ?_⟩
          intro htins
          rcases htins with rfl | htNa
          · exact hta0 rfl
          · exact hnoK3 a₀ ha₀N w hwN t htN
              ⟨hwa0, (SimpleGraph.mem_neighborFinset G a₀ t).mp (Finset.mem_inter.mp htNa).1, hwt⟩
    have ha0_not : a₀ ∉ G.neighborFinset w ∩ U := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_insert_self a₀ Na)
    have hc := congrArg Finset.card hsub
    rw [Finset.card_insert_of_notMem ha0_not, hreg3 w hwN] at hc
    omega
  -- Sum of degrees inside U is 6, and no vertex in U has degree 3 in U (else I₄ with {x,y,z}!)
  have hsum_U : ∑ u ∈ U, (G.neighborFinset u ∩ U).card = 6 := by
    have hdouble : ∑ u ∈ U, (G.neighborFinset u ∩ Na).card = ∑ w ∈ Na, (G.neighborFinset w ∩ U).card := by
      have hL : ∀ u ∈ U, (G.neighborFinset u ∩ Na).card = ∑ w ∈ Na, if G.Adj u w then 1 else 0 := by
        intro u _; rw [← Finset.card_filter]; congr 1; ext w
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      have hR : ∀ w ∈ Na, (G.neighborFinset w ∩ U).card = ∑ u ∈ U, if G.Adj u w then 1 else 0 := by
        intro w _; rw [← Finset.card_filter]; congr 1; ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, G.symm.symm _ _ h1⟩, fun ⟨h1, h2⟩ => ⟨G.symm.symm _ _ h2, h1⟩⟩
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    have hNa_sum : ∑ w ∈ Na, (G.neighborFinset w ∩ U).card = 6 := by
      rw [Finset.sum_congr rfl hw_U2]; simp [hNa3]
    have htot : ∑ u ∈ U, ((G.neighborFinset u ∩ Na).card + (G.neighborFinset u ∩ U).card) = 12 := by
      rw [Finset.sum_congr rfl hu_split]; simp [hU4]
    rw [Finset.sum_add_distrib, hdouble, hNa_sum] at htot
    omega
  have hU_deg_le2 : ∀ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 2 := by
    intro u hu
    by_contra hgt
    have hsp := hu_split u hu
    have h0 : (G.neighborFinset u ∩ Na).card = 0 := by omega
    have hux_ne : u ≠ x := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem (h ▸ hxNa))
    have huy_ne : u ≠ y := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem (h ▸ hyNa))
    have huz_ne : u ≠ z := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem (h ▸ hzNa))
    have hno_Na : ∀ w ∈ Na, ¬ G.Adj u w := by
      intro w hw hadj
      have hmem : w ∈ G.neighborFinset u ∩ Na :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hadj, hw⟩
      have hpos := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    exact absurd_indep4 hα hux_ne huy_ne huz_ne hxy hxz hyz
      (hno_Na x hxNa) (hno_Na y hyNa) (hno_Na z hzNa) hnxy hnxz hnyz
  -- Since |U| = 4, sum deg_U = 6, every deg_U ≤ 2, and no K₃ in U:
  -- There exists a vertex u₁ ∈ U with deg_U = 2 (sum ≤ 4 if all ≤ 1!), its 2 neighbors u₀, u₂ ∈ U
  -- are non-adjacent, and the 4th vertex u₃ ∈ U must be adjacent to one of {u₀, u₂} (giving P₄)!
  have hex_deg2 : ∃ p ∈ U, (G.neighborFinset p ∩ U).card = 2 := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 1 := fun u hu => by
      have := hU_deg_le2 u hu; have := hall u hu; omega
    have hle4 : ∑ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 4 :=
      calc ∑ u ∈ U, (G.neighborFinset u ∩ U).card ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum hle1
        _ = 4 := by simp [hU4]
    omega
  rcases hex_deg2 with ⟨p, hpU, hp2⟩
  rcases Finset.card_eq_two.mp hp2 with ⟨q, r, hqr, hpeq⟩
  have hq_in : q ∈ G.neighborFinset p ∩ U := by rw [hpeq]; simp
  have hr_in : r ∈ G.neighborFinset p ∩ U := by rw [hpeq]; simp
  have hqU : q ∈ U := (Finset.mem_inter.mp hq_in).2
  have hrU : r ∈ U := (Finset.mem_inter.mp hr_in).2
  have hpq : G.Adj p q := (SimpleGraph.mem_neighborFinset G p q).mp (Finset.mem_inter.mp hq_in).1
  have hpr : G.Adj p r := (SimpleGraph.mem_neighborFinset G p r).mp (Finset.mem_inter.mp hr_in).1
  have hnpq : p ≠ q := G.ne_of_adj hpq
  have hnpr : p ≠ r := G.ne_of_adj hpr
  have hnqr : ¬ G.Adj q r := fun h =>
    hnoK3 p (Finset.mem_sdiff.mp hpU).1 q (Finset.mem_sdiff.mp hqU).1 r (Finset.mem_sdiff.mp hrU).1
      ⟨hpq, hpr, h⟩
  -- Extract the 4th vertex s of U \ {p, q, r}
  have h3sub : ({p, q, r} : Finset V) ⊆ U := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h3card : ({p, q, r} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hnpq, hnpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  have hs_card : (U \ {p, q, r}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h3sub, hU4, h3card]
  rcases Finset.card_eq_one.mp hs_card with ⟨s, hseq⟩
  have hs_in : s ∈ U \ {p, q, r} := by rw [hseq]; simp
  have hsU : s ∈ U := (Finset.mem_sdiff.mp hs_in).1
  have hs_not : s ∉ ({p, q, r} : Finset V) := (Finset.mem_sdiff.mp hs_in).2
  have hsp_ne : s ≠ p := fun h => hs_not (by simp [h])
  have hsq_ne : s ≠ q := fun h => hs_not (by simp [h])
  have hsr_ne : s ≠ r := fun h => hs_not (by simp [h])
  have hU_eq : U = {p, q, r, s} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases h3 : w ∈ ({p, q, r} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl <;> simp
      · have : w ∈ U \ {p, q, r} := Finset.mem_sdiff.mpr ⟨hw, h3⟩
        rw [hseq, Finset.mem_singleton] at this; simp [this]
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hnps : ¬ G.Adj p s := by
    intro h
    have : s ∈ G.neighborFinset p ∩ U := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G p s).mpr h, hsU⟩
    rw [hpeq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hsq_ne rfl
    · exact hsr_ne rfl
  -- Compute degrees of q, r, s in U: sum = 6, deg(p) = 2, so deg(q)+deg(r)+deg(s) = 4
  have hdeg_qrs : (G.neighborFinset q ∩ U).card + (G.neighborFinset r ∩ U).card +
      (G.neighborFinset s ∩ U).card = 4 := by
    rw [hU_eq, Finset.sum_insert (by simp [hnpq, hnpr, hsp_ne.symm]),
      Finset.sum_insert (by simp [hqr, hsq_ne.symm]),
      Finset.sum_insert (by simp [hsr_ne.symm]), Finset.sum_singleton] at hsum_U
    rw [← hU_eq] at hsum_U
    omega
  -- s has deg_U(s) ≤ 2 and neighbors only among {q, r}
  have hs_pos : 1 ≤ (G.neighborFinset s ∩ U).card := by
    have hq_le := hU_deg_le2 q hqU
    have hr_le := hU_deg_le2 r hrU
    by_contra h0
    have hs0 : (G.neighborFinset s ∩ U).card = 0 := by omega
    -- Wait: if deg(s) = 0, then deg(q) + deg(r) = 4, impossible since q !~ r and q !~ s so deg(q) = 1!
    have hq_sub : G.neighborFinset q ∩ U ⊆ {p} := by
      intro w hw
      have hwu : w ∈ U := (Finset.mem_inter.mp hw).2
      have hqw : G.Adj q w := (SimpleGraph.mem_neighborFinset G q w).mp (Finset.mem_inter.mp hw).1
      rw [hU_eq] at hwu; simp only [Finset.mem_insert, Finset.mem_singleton] at hwu
      rcases hwu with rfl | rfl | rfl | rfl
      · simp
      · exact absurd hqw (G.loopless.irrefl _)
      · exact absurd hqw hnqr
      · have : q ∈ G.neighborFinset w ∩ U :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w q).mpr (G.symm.symm _ _ hqw), hqU⟩
        have := Finset.card_pos.mpr ⟨q, this⟩; omega
    have hq1 : (G.neighborFinset q ∩ U).card ≤ 1 := by
      calc (G.neighborFinset q ∩ U).card ≤ ({p} : Finset V).card := Finset.card_le_card hq_sub
        _ = 1 := Finset.card_singleton p
    omega
  -- In fact deg_U(s) = 1 (if s ~ q and s ~ r then deg(q)=deg(r)=deg(s)=2 => sum 6 ≠ 4!)
  have hs_eq1 : (G.neighborFinset s ∩ U).card = 1 := by
    have hle2 := hU_deg_le2 s hsU
    by_contra hne1
    have hs2 : (G.neighborFinset s ∩ U).card = 2 := by omega
    have hs_sub : G.neighborFinset s ∩ U ⊆ {q, r} := by
      intro w hw
      have hwu : w ∈ U := (Finset.mem_inter.mp hw).2
      have hsw : G.Adj s w := (SimpleGraph.mem_neighborFinset G s w).mp (Finset.mem_inter.mp hw).1
      rw [hU_eq] at hwu; simp only [Finset.mem_insert, Finset.mem_singleton] at hwu
      rcases hwu with rfl | rfl | rfl | rfl
      · exact absurd (G.symm.symm _ _ hsw) hnps
      · simp
      · simp
      · exact absurd hsw (G.loopless.irrefl _)
    have hqr_card : ({q, r} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
    have hs_eq : G.neighborFinset s ∩ U = {q, r} := Finset.eq_of_subset_of_card_le hs_sub (by omega)
    have hsq : G.Adj s q := (SimpleGraph.mem_neighborFinset G s q).mp
      (Finset.mem_inter.mp (by rw [hs_eq]; simp)).1
    have hsr : G.Adj s r := (SimpleGraph.mem_neighborFinset G s r).mp
      (Finset.mem_inter.mp (by rw [hs_eq]; simp)).1
    have hq2 : 2 ≤ (G.neighborFinset q ∩ U).card := by
      have hsub : ({p, s} : Finset V) ⊆ G.neighborFinset q ∩ U := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G q w).mpr (G.symm.symm _ _ hpq), hpU⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G q w).mpr (G.symm.symm _ _ hsq), hsU⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hsp_ne.symm]), Finset.card_singleton] at this
      exact this
    have hr2 : 2 ≤ (G.neighborFinset r ∩ U).card := by
      have hsub : ({p, s} : Finset V) ⊆ G.neighborFinset r ∩ U := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G r w).mpr (G.symm.symm _ _ hpr), hpU⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G r w).mpr (G.symm.symm _ _ hsr), hsU⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hsp_ne.symm]), Finset.card_singleton] at this
      exact this
    omega
  -- Thus U is a P₄: u₀ - u₁ - u₂ - u₃!
  have hP4 : ∃ u₀ u₁ u₂ u₃ : V,
      u₀ ∈ U ∧ u₁ ∈ U ∧ u₂ ∈ U ∧ u₃ ∈ U ∧
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      U = {u₀, u₁, u₂, u₃} ∧
      G.Adj u₀ u₁ ∧ G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧
      ¬ G.Adj u₀ u₂ ∧ ¬ G.Adj u₀ u₃ ∧ ¬ G.Adj u₁ u₃ ∧
      (G.neighborFinset u₀ ∩ Na).card = 2 ∧ (G.neighborFinset u₁ ∩ Na).card = 1 ∧
      (G.neighborFinset u₂ ∩ Na).card = 1 ∧ (G.neighborFinset u₃ ∩ Na).card = 2 := by
    rcases Finset.card_eq_one.mp hs_eq1 with ⟨t, hteq⟩
    have ht_in : t ∈ G.neighborFinset s ∩ U := by rw [hteq]; simp
    have hst : G.Adj s t := (SimpleGraph.mem_neighborFinset G s t).mp (Finset.mem_inter.mp ht_in).1
    have htU : t ∈ U := (Finset.mem_inter.mp ht_in).2
    rw [hU_eq] at htU; simp only [Finset.mem_insert, Finset.mem_singleton] at htU
    -- Helper to compute (N_u ∩ Na).card from exact U-neighbors
    have mk_P4 : ∀ a b c d : V,
        a ∈ U → b ∈ U → c ∈ U → d ∈ U →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        U = {a, b, c, d} →
        G.Adj a b → G.Adj b c → G.Adj c d →
        ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b d →
        (G.neighborFinset a ∩ Na).card = 2 ∧ (G.neighborFinset b ∩ Na).card = 1 ∧
        (G.neighborFinset c ∩ Na).card = 1 ∧ (G.neighborFinset d ∩ Na).card = 2 := by
      intro a b c d ha hb hc hd hab hac had hbc hbd hcd hU4' eab ebc ecd nac nad nbd
      have hdeg_a : (G.neighborFinset a ∩ U).card = 1 := by
        have : G.neighborFinset a ∩ U = {b} := by
          ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨haw, hwU⟩; rw [hU4'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl | rfl
            · exact absurd haw (G.loopless.irrefl _)
            · rfl
            · exact absurd haw nac
            · exact absurd haw nad
          · rintro rfl; exact ⟨eab, hb⟩
        rw [this, Finset.card_singleton]
      have hdeg_b : (G.neighborFinset b ∩ U).card = 2 := by
        have : G.neighborFinset b ∩ U = {a, c} := by
          ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hbw, hwU⟩; rw [hU4'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hbw (G.loopless.irrefl _)
            · exact Or.inr rfl
            · exact absurd hbw nbd
          · rintro (rfl | rfl)
            · exact ⟨G.symm.symm _ _ eab, ha⟩
            · exact ⟨ebc, hc⟩
        rw [this, Finset.card_insert_of_notMem (by simp [hac]), Finset.card_singleton]
      have hdeg_c : (G.neighborFinset c ∩ U).card = 2 := by
        have : G.neighborFinset c ∩ U = {b, d} := by
          ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hcw, hwU⟩; rw [hU4'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl | rfl
            · exact absurd (G.symm.symm _ _ hcw) nac
            · exact Or.inl rfl
            · exact absurd hcw (G.loopless.irrefl _)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨G.symm.symm _ _ ebc, hb⟩
            · exact ⟨ecd, hd⟩
        rw [this, Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
      have hdeg_d : (G.neighborFinset d ∩ U).card = 1 := by
        have : G.neighborFinset d ∩ U = {c} := by
          ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hdw, hwU⟩; rw [hU4'] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with rfl | rfl | rfl | rfl
            · exact absurd (G.symm.symm _ _ hdw) nad
            · exact absurd (G.symm.symm _ _ hdw) nbd
            · rfl
            · exact absurd hdw (G.loopless.irrefl _)
          · rintro rfl; exact ⟨G.symm.symm _ _ ecd, hc⟩
        rw [this, Finset.card_singleton]
      have ha' := hu_split a ha; have hb' := hu_split b hb
      have hc' := hu_split c hc; have hd' := hu_split d hd
      exact ⟨by omega, by omega, by omega, by omega⟩
    rcases htU with ht | ht | ht | ht
    · subst ht; exact absurd (G.symm.symm _ _ hst) hnps
    · -- t = q, so P₄ is r - p - q - s
      have hnrs : ¬ G.Adj r s := by
        intro h
        have : r ∈ G.neighborFinset s ∩ U := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G s r).mpr (G.symm.symm _ _ h), hrU⟩
        rw [hteq, Finset.mem_singleton] at this; exact hqr (ht ▸ this.symm)
      have hU4' : U = {r, p, q, s} := by
        rw [hU_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hsq' : G.Adj q s := G.symm.symm _ _ (ht ▸ hst)
      have hcards := mk_P4 r p q s hrU hpU hqU hsU hnpr.symm hqr.symm hsr_ne.symm hnpq hsp_ne.symm hsq_ne.symm
        hU4' (G.symm.symm _ _ hpr) hpq hsq' (fun h => hnqr (G.symm.symm _ _ h)) hnrs hnps
      exact ⟨r, p, q, s, hrU, hpU, hqU, hsU, hnpr.symm, hqr.symm, hsr_ne.symm, hnpq, hsp_ne.symm, hsq_ne.symm,
        hU4', G.symm.symm _ _ hpr, hpq, hsq', fun h => hnqr (G.symm.symm _ _ h), hnrs, hnps, hcards⟩
    · -- t = r, so P₄ is q - p - r - s
      have hnqs : ¬ G.Adj q s := by
        intro h
        have : q ∈ G.neighborFinset s ∩ U := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G s q).mpr (G.symm.symm _ _ h), hqU⟩
        rw [hteq, Finset.mem_singleton] at this; exact hqr (ht ▸ this)
      have hU4' : U = {q, p, r, s} := by
        rw [hU_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hsr' : G.Adj r s := G.symm.symm _ _ (ht ▸ hst)
      have hcards := mk_P4 q p r s hqU hpU hrU hsU hnpq.symm hqr hsq_ne.symm hnpr hsp_ne.symm hsr_ne.symm
        hU4' (G.symm.symm _ _ hpq) hpr hsr' hnqr hnqs hnps
      exact ⟨q, p, r, s, hqU, hpU, hrU, hsU, hnpq.symm, hqr, hsq_ne.symm, hnpr, hsp_ne.symm, hsr_ne.symm,
        hU4', G.symm.symm _ _ hpq, hpr, hsr', hnqr, hnqs, hnps, hcards⟩
    · subst ht; exact absurd hst (G.loopless.irrefl _)
  -- Unpack P₄ = u₀ - u₁ - u₂ - u₃ and uniquely determine ALL edges between U and Na!
  rcases hP4 with ⟨u₀, u₁, u₂, u₃, hu0U, hu1U, hu2U, hu3U,
    h01_ne, h02_ne, h03_ne, h12_ne, h13_ne, h23_ne, hU_eq',
    e01, e12, e23, n02, n03, n13, hc0, hc1, hc2, hc3⟩
  rcases Finset.card_eq_one.mp hc1 with ⟨w₁, hw1eq⟩
  rcases Finset.card_eq_one.mp hc2 with ⟨w₂, hw2eq⟩
  have hw1_in : w₁ ∈ G.neighborFinset u₁ ∩ Na := by rw [hw1eq]; simp
  have hw2_in : w₂ ∈ G.neighborFinset u₂ ∩ Na := by rw [hw2eq]; simp
  have hw1Na : w₁ ∈ Na := (Finset.mem_inter.mp hw1_in).2
  have hw2Na : w₂ ∈ Na := (Finset.mem_inter.mp hw2_in).2
  have eu1w1 : G.Adj u₁ w₁ := (SimpleGraph.mem_neighborFinset G u₁ w₁).mp (Finset.mem_inter.mp hw1_in).1
  have eu2w2 : G.Adj u₂ w₂ := (SimpleGraph.mem_neighborFinset G u₂ w₂).mp (Finset.mem_inter.mp hw2_in).1
  have hw12_ne : w₁ ≠ w₂ := by
    rintro rfl
    exact hnoK3 u₁ (Finset.mem_sdiff.mp hu1U).1 u₂ (Finset.mem_sdiff.mp hu2U).1 w₁ (Finset.mem_inter.mp hw1Na).2
      ⟨e12, eu1w1, eu2w2⟩
  -- Pick the 3rd element w₃ of Na \ {w₁, w₂}
  have hw12_sub : ({w₁, w₂} : Finset V) ⊆ Na := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hw3_card : (Na \ {w₁, w₂}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hw12_sub, hNa3,
      Finset.card_insert_of_notMem (by simp [hw12_ne]), Finset.card_singleton]
  rcases Finset.card_eq_one.mp hw3_card with ⟨w₃, hw3eq⟩
  have hw3_in : w₃ ∈ Na \ {w₁, w₂} := by rw [hw3eq]; simp
  have hw3Na : w₃ ∈ Na := (Finset.mem_sdiff.mp hw3_in).1
  have hw3_not : w₃ ∉ ({w₁, w₂} : Finset V) := (Finset.mem_sdiff.mp hw3_in).2
  have hw13_ne : w₁ ≠ w₃ := fun h => hw3_not (by simp [h])
  have hw23_ne : w₂ ≠ w₃ := fun h => hw3_not (by simp [h])
  have hNa_eq' : Na = {w₁, w₂, w₃} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases h12 : w ∈ ({w₁, w₂} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h12
        rcases h12 with rfl | rfl <;> simp
      · have : w ∈ Na \ {w₁, w₂} := Finset.mem_sdiff.mpr ⟨hw, h12⟩
        rw [hw3eq, Finset.mem_singleton] at this; simp [this]
    · rintro (rfl | rfl | rfl) <;> assumption
  -- Helper: non-adjacencies inside Na and adjacencies from a₀
  have ea0w1 : G.Adj a₀ w₁ := (SimpleGraph.mem_neighborFinset G a₀ w₁).mp (Finset.mem_inter.mp hw1Na).1
  have ea0w2 : G.Adj a₀ w₂ := (SimpleGraph.mem_neighborFinset G a₀ w₂).mp (Finset.mem_inter.mp hw2Na).1
  have ea0w3 : G.Adj a₀ w₃ := (SimpleGraph.mem_neighborFinset G a₀ w₃).mp (Finset.mem_inter.mp hw3Na).1
  have nw1w2 : ¬ G.Adj w₁ w₂ := fun h => hnoK3 a₀ ha₀N w₁ (Finset.mem_inter.mp hw1Na).2 w₂ (Finset.mem_inter.mp hw2Na).2 ⟨ea0w1, ea0w2, h⟩
  have nw1w3 : ¬ G.Adj w₁ w₃ := fun h => hnoK3 a₀ ha₀N w₁ (Finset.mem_inter.mp hw1Na).2 w₃ (Finset.mem_inter.mp hw3Na).2 ⟨ea0w1, ea0w3, h⟩
  have nw2w3 : ¬ G.Adj w₂ w₃ := fun h => hnoK3 a₀ ha₀N w₂ (Finset.mem_inter.mp hw2Na).2 w₃ (Finset.mem_inter.mp hw3Na).2 ⟨ea0w2, ea0w3, h⟩
  -- u₀ cannot be adj to w₁ (triangle u₀-u₁-w₁), so N(u₀) ∩ Na = {w₂, w₃}!
  have nu0w1 : ¬ G.Adj u₀ w₁ := fun h =>
    hnoK3 u₀ (Finset.mem_sdiff.mp hu0U).1 u₁ (Finset.mem_sdiff.mp hu1U).1 w₁ (Finset.mem_inter.mp hw1Na).2 ⟨e01, h, eu1w1⟩
  have hu0_Na : G.neighborFinset u₀ ∩ Na = {w₂, w₃} := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      have hwNa' : w ∈ Na := (Finset.mem_inter.mp hw).2
      have hu0w : G.Adj u₀ w := (SimpleGraph.mem_neighborFinset G u₀ w).mp (Finset.mem_inter.mp hw).1
      rw [hNa_eq'] at hwNa'; simp only [Finset.mem_insert, Finset.mem_singleton] at hwNa'
      rcases hwNa' with rfl | rfl | rfl
      · exact absurd hu0w nu0w1
      · simp
      · simp
    · rw [Finset.card_insert_of_notMem (by simp [hw23_ne]), Finset.card_singleton]; omega
  -- u₃ cannot be adj to w₂ (triangle u₂-u₃-w₂), so N(u₃) ∩ Na = {w₁, w₃}!
  have nu3w2 : ¬ G.Adj u₃ w₂ := fun h =>
    hnoK3 u₂ (Finset.mem_sdiff.mp hu2U).1 u₃ (Finset.mem_sdiff.mp hu3U).1 w₂ (Finset.mem_inter.mp hw2Na).2 ⟨e23, eu2w2, h⟩
  have hu3_Na : G.neighborFinset u₃ ∩ Na = {w₁, w₃} := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      have hwNa' : w ∈ Na := (Finset.mem_inter.mp hw).2
      have hu3w : G.Adj u₃ w := (SimpleGraph.mem_neighborFinset G u₃ w).mp (Finset.mem_inter.mp hw).1
      rw [hNa_eq'] at hwNa'; simp only [Finset.mem_insert, Finset.mem_singleton] at hwNa'
      rcases hwNa' with rfl | rfl | rfl
      · simp
      · exact absurd hu3w nu3w2
      · simp
    · rw [Finset.card_insert_of_notMem (by simp [hw13_ne]), Finset.card_singleton]; omega
  have eu0w2 : G.Adj u₀ w₂ := (SimpleGraph.mem_neighborFinset G u₀ w₂).mp (Finset.mem_inter.mp (by rw [hu0_Na]; simp)).1
  have eu0w3 : G.Adj u₀ w₃ := (SimpleGraph.mem_neighborFinset G u₀ w₃).mp (Finset.mem_inter.mp (by rw [hu0_Na]; simp)).1
  have eu3w1 : G.Adj u₃ w₁ := (SimpleGraph.mem_neighborFinset G u₃ w₁).mp (Finset.mem_inter.mp (by rw [hu3_Na]; simp)).1
  have eu3w3 : G.Adj u₃ w₃ := (SimpleGraph.mem_neighborFinset G u₃ w₃).mp (Finset.mem_inter.mp (by rw [hu3_Na]; simp)).1
  have nu1w2 : ¬ G.Adj u₁ w₂ := fun h => by
    have : w₂ ∈ G.neighborFinset u₁ ∩ Na := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₁ w₂).mpr h, hw2Na⟩
    rw [hw1eq, Finset.mem_singleton] at this; exact hw12_ne this.symm
  have nu1w3 : ¬ G.Adj u₁ w₃ := fun h => by
    have : w₃ ∈ G.neighborFinset u₁ ∩ Na := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₁ w₃).mpr h, hw3Na⟩
    rw [hw1eq, Finset.mem_singleton] at this; exact hw13_ne this.symm
  have nu2w1 : ¬ G.Adj u₂ w₁ := fun h => by
    have : w₁ ∈ G.neighborFinset u₂ ∩ Na := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₂ w₁).mpr h, hw1Na⟩
    rw [hw2eq, Finset.mem_singleton] at this; exact hw12_ne this
  have nu2w3 : ¬ G.Adj u₂ w₃ := fun h => by
    have : w₃ ∈ G.neighborFinset u₂ ∩ Na := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₂ w₃).mpr h, hw3Na⟩
    rw [hw2eq, Finset.mem_singleton] at this; exact hw23_ne this.symm
  -- Define f : Fin 8 → V as: 0↦a₀, 1↦w₁, 2↦u₁, 3↦u₀, 4↦w₃, 5↦u₃, 6↦u₂, 7↦w₂
  let f : Fin 8 → V := fun i =>
    match i.1 with
    | 0 => a₀ | 1 => w₁ | 2 => u₁ | 3 => u₀ | 4 => w₃ | 5 => u₃ | 6 => u₂ | _ => w₂
  have hf_mem : ∀ i : Fin 8, f i ∈ N := by
    intro i; fin_cases i
    · exact ha₀N
    · exact (Finset.mem_inter.mp hw1Na).2
    · exact (Finset.mem_sdiff.mp hu1U).1
    · exact (Finset.mem_sdiff.mp hu0U).1
    · exact (Finset.mem_inter.mp hw3Na).2
    · exact (Finset.mem_sdiff.mp hu3U).1
    · exact (Finset.mem_sdiff.mp hu2U).1
    · exact (Finset.mem_inter.mp hw2Na).2
  have hf_surj : ∀ u ∈ N, ∃ i : Fin 8, f i = u := by
    intro u hu
    by_cases h1 : u = a₀
    · exact ⟨0, h1.symm⟩
    · by_cases h2 : u ∈ Na
      · rw [hNa_eq'] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨4, rfl⟩
      · have huU' : u ∈ U := Finset.mem_sdiff.mpr ⟨hu, by simp [h1, h2]⟩
        rw [hU_eq'] at huU'; simp only [Finset.mem_insert, Finset.mem_singleton] at huU'
        rcases huU' with rfl | rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨5, rfl⟩
  have hf_inj : Function.Injective f := by
    have himg : (Finset.univ : Finset (Fin 8)).image f = N := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ hf_mem i, hf_surj u⟩
    have hcard_img : ((Finset.univ : Finset (Fin 8)).image f).card = (Finset.univ : Finset (Fin 8)).card := by
      rw [himg, hN8, Finset.card_univ, Fintype.card_fin]
    have hinjOn := Finset.injOn_of_card_image_eq hcard_img
    intro i j hij
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hf_adj_of_v8 : ∀ i j : Fin 8, v8Adj i j → G.Adj (f i) (f j) := by
    have hlt : ∀ i j : Fin 8, i.1 < j.1 → v8Adj i j → G.Adj (f i) (f j) := by
      intro i j hij hadj
      fin_cases i <;> fin_cases j <;> dsimp only [f] at *
      all_goals first
        | exact absurd hij (by decide)
        | exact absurd hadj (by decide)
        | exact ea0w1 | exact ea0w2 | exact ea0w3
        | exact G.symm.symm _ _ eu1w1 | exact G.symm.symm _ _ eu3w1
        | exact G.symm.symm _ _ e01 | exact e12
        | exact eu0w3 | exact eu0w2
        | exact G.symm.symm _ _ eu3w3 | exact G.symm.symm _ _ e23 | exact eu2w2
    intro i j hadj
    by_cases h1 : i.1 < j.1
    · exact hlt i j h1 hadj
    · by_cases h2 : j.1 < i.1
      · exact G.symm.symm _ _ (hlt j i h2 (v8Adj_symm hadj))
      · have heq : i = j := Fin.ext (by omega)
        subst heq; exact absurd hadj (v8Adj_irrefl i)
  have hf_adj : ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ v8Adj i j := by
    intro i j
    refine ⟨fun hadj => ?_, hf_adj_of_v8 i j⟩
    have hsub : (v8Nbrs i).image f ⊆ G.neighborFinset (f i) ∩ N := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
        (hf_adj_of_v8 i k ((mem_v8Nbrs_iff i k).mp hk)), hf_mem k⟩
    have heq : (v8Nbrs i).image f = G.neighborFinset (f i) ∩ N :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injective _ hf_inj, v8Nbrs_card i, hreg3 (f i) (hf_mem i)])
    have hmem : f j ∈ (v8Nbrs i).image f := by
      rw [heq]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hf_mem j⟩
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkj⟩
    exact (mem_v8Nbrs_iff i j).mp ((hf_inj hkj) ▸ hk)
  exact ⟨f, hf_inj, hf_mem, hf_surj, hf_adj⟩

end WagnerV8

/-! ### Step 4 & 5: Edge–Non-Edge Bijection, Spoke-Covering, and Explicit 6-Coloring -/

section Color17

set_option maxHeartbeats 800000 in
/-- **Main Theorem (`k4_free_17_six_colorable`):**
Every `(K₄, I₄)`-free graph on `17` vertices is `6`-colorable. -/
theorem k4_free_17_six_colorable {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 17) :
    Nonempty (G.Coloring (Fin 6)) := by
  -- Pick base vertex v : V
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hneV with ⟨v⟩
  let N : Finset V := G.neighborFinset v
  let M : Finset V := nonNeighborFinset G v
  have hNM8 := deg_and_nondeg_eq_eight hα hnoK4 hcard v
  have hN8 : N.card = 8 := hNM8.1
  have hM8 : M.card = 8 := hNM8.2
  have hsrg := srg17_local hα hnoK4 hcard v
  have hN_reg3 : ∀ u ∈ N, (G.neighborFinset u ∩ N).card = 3 := fun u hu => (hsrg.1 u hu).1
  have hA_card4 : ∀ u ∈ N, (nonNeighborFinset G u ∩ M).card = 4 := fun u hu => (hsrg.1 u hu).2
  have hM_nondeg3 : ∀ w ∈ M, (nonNeighborFinset G w ∩ M).card = 3 := fun w hw => (hsrg.2 w hw).1
  have hS_card4 : ∀ w ∈ M, (nonNeighborFinset G w ∩ N).card = 4 := fun w hw => (hsrg.2 w hw).2
  -- Notation A u = M \ N(u) and S w = N \ N(w)
  let A : V → Finset V := fun u => nonNeighborFinset G u ∩ M
  let S : V → Finset V := fun w => nonNeighborFinset G w ∩ N
  have hnoK3_N : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    intro a ha b hb c hc ⟨hab, hac, hbc⟩
    exact absurd_clique4 hnoK4
      ((SimpleGraph.mem_neighborFinset G v a).mp ha)
      ((SimpleGraph.mem_neighborFinset G v b).mp hb)
      ((SimpleGraph.mem_neighborFinset G v c).mp hc) hab hac hbc
  have hnoI3_M : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M,
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
    intro a ha b hb c hc hab hac hbc
    by_contra hno; push Not at hno
    exact absurd_indep4 hα
      (Finset.mem_filter.mp ha).2.1.symm (Finset.mem_filter.mp hb).2.1.symm
      (Finset.mem_filter.mp hc).2.1.symm hab hac hbc
      (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2
      (Finset.mem_filter.mp hc).2.2 hno.1 hno.2.1 hno.2.2
  -- For every edge u ~ u' in N: |A u ∩ A u'| = 2
  have hA_inter_card2 : ∀ u ∈ N, ∀ u' ∈ N, G.Adj u u' → (A u ∩ A u').card = 2 := by
    intro u hu u' hu' huu'
    -- |N(u) ∩ N(u')| = 3 (apply srg17_local at u!)
    have hcomm3 : (G.neighborFinset u' ∩ G.neighborFinset u).card = 3 :=
      ((srg17_local hα hnoK4 hcard u).1 u' ((SimpleGraph.mem_neighborFinset G u u').mpr huu')).1
    -- Split N(u') ∩ N(u) into {v}, (∩ N) = ∅, and (∩ M)
    have hdisj_N : (G.neighborFinset u' ∩ G.neighborFinset u) ∩ N = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxN : x ∈ N := (Finset.mem_inter.mp hx).2
      have hxu' : G.Adj u' x := (SimpleGraph.mem_neighborFinset G u' x).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
      have hxu : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
      exact hnoK3_N u hu u' hu' x hxN ⟨huu', hxu, hxu'⟩
    have hv_not : v ∉ G.neighborFinset u' ∩ G.neighborFinset u ∩ M := fun h =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2.1 rfl
    have heq_comm : insert v (G.neighborFinset u' ∩ G.neighborFinset u ∩ M) =
        G.neighborFinset u' ∩ G.neighborFinset u := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        M, nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hxv | ⟨⟨h1, h2⟩, _⟩)
        · rw [hxv]
          exact ⟨G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset G v u').mp hu'),
                 G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset G v u).mp hu)⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          refine ⟨⟨h1, h2⟩, hxv, ?_⟩
          intro hvx
          have : x ∈ (G.neighborFinset u' ∩ G.neighborFinset u) ∩ N :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G u' x).mpr h1,
               (SimpleGraph.mem_neighborFinset G u x).mpr h2⟩,
              (SimpleGraph.mem_neighborFinset G v x).mpr hvx⟩
          rw [hdisj_N] at this; exact Finset.notMem_empty x this
    have hM_inter2 : (G.neighborFinset u ∩ M ∩ (G.neighborFinset u' ∩ M)).card = 2 := by
      have hc := congrArg Finset.card heq_comm
      rw [Finset.card_insert_of_notMem hv_not, hcomm3] at hc
      have hset : G.neighborFinset u ∩ M ∩ (G.neighborFinset u' ∩ M) =
          G.neighborFinset u' ∩ G.neighborFinset u ∩ M := by
        ext x; simp only [Finset.mem_inter]; tauto
      rw [hset]; omega
    -- Inclusion-exclusion in M (size 8): (N_u ∩ M) and (N_{u'} ∩ M) each have size 4, intersection 2
    have hNu4 : (G.neighborFinset u ∩ M).card = 4 := by
      have hdisj : Disjoint (G.neighborFinset u ∩ M) (A u) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2.2
          ((SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_inter.mp hx1).1)
      have hun : (G.neighborFinset u ∩ M) ∪ A u = M := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          A, nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hxM
          have hxu : x ≠ u := by rintro rfl; exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hu)
          by_cases hux : G.Adj u x
          · exact Or.inl ⟨hux, hxM⟩
          · exact Or.inr ⟨⟨hxu, hux⟩, hxM⟩
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, hA_card4 u hu, hM8] at hc; omega
    have hNu'4 : (G.neighborFinset u' ∩ M).card = 4 := by
      have hdisj : Disjoint (G.neighborFinset u' ∩ M) (A u') := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2.2
          ((SimpleGraph.mem_neighborFinset G u' x).mp (Finset.mem_inter.mp hx1).1)
      have hun : (G.neighborFinset u' ∩ M) ∪ A u' = M := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          A, nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hxM
          have hxu : x ≠ u' := by rintro rfl; exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hu')
          by_cases hux : G.Adj u' x
          · exact Or.inl ⟨hux, hxM⟩
          · exact Or.inr ⟨⟨hxu, hux⟩, hxM⟩
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, hA_card4 u' hu', hM8] at hc; omega
    have hunion6 : ((G.neighborFinset u ∩ M) ∪ (G.neighborFinset u' ∩ M)).card = 6 := by
      have := Finset.card_union_add_card_inter (G.neighborFinset u ∩ M) (G.neighborFinset u' ∩ M)
      omega
    have hcompl : A u ∩ A u' = M \ ((G.neighborFinset u ∩ M) ∪ (G.neighborFinset u' ∩ M)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, A,
        SimpleGraph.mem_neighborFinset, nonNeighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨_, h1⟩, hxM⟩, ⟨⟨_, h2⟩, _⟩⟩
        exact ⟨hxM, by rintro (⟨h, _⟩ | ⟨h, _⟩); exact h1 h; exact h2 h⟩
      · rintro ⟨hxM, hnot⟩
        have h1 : ¬ G.Adj u x := fun h => hnot (Or.inl ⟨h, hxM⟩)
        have h2 : ¬ G.Adj u' x := fun h => hnot (Or.inr ⟨h, hxM⟩)
        have hxu : x ≠ u := by rintro rfl; exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hu)
        have hxu' : x ≠ u' := by rintro rfl; exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hu')
        exact ⟨⟨⟨hxu, h1⟩, hxM⟩, ⟨⟨hxu', h2⟩, hxM⟩⟩
    have hsubM : (G.neighborFinset u ∩ M) ∪ (G.neighborFinset u' ∩ M) ⊆ M :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    rw [hcompl, Finset.card_sdiff_of_subset hsubM, hM8, hunion6]
  -- For every non-edge w ≠ w' in M: S w ∩ S w' has card 2 and its 2 vertices are adjacent in N!
  have hS_inter_edge : ∀ w ∈ M, ∀ w' ∈ M, w ≠ w' → ¬ G.Adj w w' →
      (S w ∩ S w').card = 2 ∧ ∀ u ∈ S w ∩ S w', ∀ u' ∈ S w ∩ S w', u ≠ u' → G.Adj u u' := by
    intro w hw w' hw' hne hnadj
    have hcomm3 : (nonNeighborFinset G w' ∩ nonNeighborFinset G w).card = 3 :=
      ((srg17_local hα hnoK4 hcard w).2 w'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w', hne.symm, hnadj⟩)).1
    have hclq := common_nonNeighbors_clique hα hne.symm (fun h => hnadj (G.symm.symm _ _ h))
    have hv_in : v ∈ nonNeighborFinset G w' ∩ nonNeighborFinset G w := by
      simp only [Finset.mem_inter, nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨(Finset.mem_filter.mp hw').2.1.symm, fun h => (Finset.mem_filter.mp hw').2.2 (G.symm.symm _ _ h)⟩,
             ⟨(Finset.mem_filter.mp hw).2.1.symm, fun h => (Finset.mem_filter.mp hw).2.2 (G.symm.symm _ _ h)⟩⟩
    have heq : insert v (S w ∩ S w') = nonNeighborFinset G w' ∩ nonNeighborFinset G w := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_inter, S, N, SimpleGraph.mem_neighborFinset,
        nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩)
        · exact ⟨⟨(Finset.mem_filter.mp hw').2.1.symm, fun h => (Finset.mem_filter.mp hw').2.2 (G.symm.symm _ _ h)⟩,
                 ⟨(Finset.mem_filter.mp hw).2.1.symm, fun h => (Finset.mem_filter.mp hw).2.2 (G.symm.symm _ _ h)⟩⟩
        · exact ⟨h2, h1⟩
      · rintro ⟨hxw', hxw⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          have hvx : G.Adj v x := hclq hv_in (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxw'⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxw⟩⟩) (Ne.symm hxv)
          exact ⟨⟨hxw, hvx⟩, ⟨hxw', hvx⟩⟩
    have hv_not : v ∉ S w ∩ S w' := fun h =>
      G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2)
    have hc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hv_not, hcomm3] at hc
    refine ⟨by omega, ?_⟩
    intro u hu u' hu' huu'
    have hu_in : u ∈ nonNeighborFinset G w' ∩ nonNeighborFinset G w := by
      rw [← heq]; exact Finset.mem_insert_of_mem hu
    have hu'_in : u' ∈ nonNeighborFinset G w' ∩ nonNeighborFinset G w := by
      rw [← heq]; exact Finset.mem_insert_of_mem hu'
    exact hclq hu_in hu'_in huu'
  -- Step 4a: Bijection between the 12 non-edges NE_M of M and the 12 edges E_N of N!
  let E_N : Finset (Finset V) :=
    (N.powersetCard 2).filter (fun e => ∀ u ∈ e, ∀ u' ∈ e, u ≠ u' → G.Adj u u')
  let NE_M : Finset (Finset V) :=
    (M.powersetCard 2).filter (fun e => ∀ w ∈ e, ∀ w' ∈ e, w ≠ w' → ¬ G.Adj w w')
  let commonS : Finset V → Finset V := fun e => N.filter (fun u => ∀ w ∈ e, ¬ G.Adj w u)
  -- Helper: cardinality of unordered pairs inside a regular relation on a Finset
  have hEN_deg : ∀ u ∈ N, (E_N.filter (fun e => u ∈ e)).card = 3 := by
    intro u hu
    rw [← hN_reg3 u hu]
    symm
    refine Finset.card_bij (fun u' _ => ({u, u'} : Finset V)) ?_ ?_ ?_
    · intro u' hu'
      have hu'N : u' ∈ N := (Finset.mem_inter.mp hu').2
      have huu' : G.Adj u u' := (SimpleGraph.mem_neighborFinset G u u').mp (Finset.mem_inter.mp hu').1
      have hne : u ≠ u' := G.ne_of_adj huu'
      simp only [E_N, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simp⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact huu'
        · exact G.symm.symm _ _ huu'
        · exact absurd rfl hab
    · intro u₁ hu₁ u₂ hu₂ heq
      have hne₁ : u ≠ u₁ := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u u₁).mp (Finset.mem_inter.mp hu₁).1)
      have hmem : u₁ ∈ ({u, u₂} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl hne₁
      · rfl
    · intro e he
      have heEN : e ∈ E_N := (Finset.mem_filter.mp he).1
      have hue : u ∈ e := (Finset.mem_filter.mp he).2
      have hesub : e ⊆ N := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heEN).1).1
      have hecard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heEN).1).2
      have hadj : ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b := (Finset.mem_filter.mp heEN).2
      have herase1 : (e.erase u).card = 1 := by rw [Finset.card_erase_of_mem hue, hecard]
      rcases Finset.card_eq_one.mp herase1 with ⟨u', hu'eq⟩
      have hu'_in : u' ∈ e.erase u := by rw [hu'eq]; simp
      have hne : u' ≠ u := (Finset.mem_erase.mp hu'_in).1
      have hu'e : u' ∈ e := (Finset.mem_erase.mp hu'_in).2
      refine ⟨u', Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G u u').mpr (hadj u hue u' hu'e hne.symm), hesub hu'e⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> assumption
      · intro hxe
        by_cases hxu : x = u
        · exact Or.inl hxu
        · right
          have : x ∈ e.erase u := Finset.mem_erase.mpr ⟨hxu, hxe⟩
          rw [hu'eq, Finset.mem_singleton] at this; exact this
  have hNEM_deg : ∀ w ∈ M, (NE_M.filter (fun e => w ∈ e)).card = 3 := by
    intro w hw
    rw [← hM_nondeg3 w hw]
    symm
    refine Finset.card_bij (fun w' _ => ({w, w'} : Finset V)) ?_ ?_ ?_
    · intro w' hw'
      have hw'M : w' ∈ M := (Finset.mem_inter.mp hw').2
      have hne : w' ≠ w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw').1).2.1
      have hnadj : ¬ G.Adj w w' := (Finset.mem_filter.mp (Finset.mem_inter.mp hw').1).2.2
      simp only [NE_M, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simp⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hne.symm]), Finset.card_singleton]
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hnadj
        · exact fun h => hnadj (G.symm.symm _ _ h)
        · exact absurd rfl hab
    · intro w₁ hw₁ w₂ hw₂ heq
      have hne₁ : w₁ ≠ w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw₁).1).2.1
      have hmem : w₁ ∈ ({w, w₂} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl hne₁
      · rfl
    · intro e he
      have heNE : e ∈ NE_M := (Finset.mem_filter.mp he).1
      have hwe : w ∈ e := (Finset.mem_filter.mp he).2
      have hesub : e ⊆ M := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heNE).1).1
      have hecard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heNE).1).2
      have hnadj : ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ¬ G.Adj a b := (Finset.mem_filter.mp heNE).2
      have herase1 : (e.erase w).card = 1 := by rw [Finset.card_erase_of_mem hwe, hecard]
      rcases Finset.card_eq_one.mp herase1 with ⟨w', hw'eq⟩
      have hw'_in : w' ∈ e.erase w := by rw [hw'eq]; simp
      have hne : w' ≠ w := (Finset.mem_erase.mp hw'_in).1
      have hw'e : w' ∈ e := (Finset.mem_erase.mp hw'_in).2
      refine ⟨w', Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w', hne, hnadj w hwe w' hw'e hne.symm⟩, hesub hw'e⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> assumption
      · intro hxe
        by_cases hxw : x = w
        · exact Or.inl hxw
        · right
          have : x ∈ e.erase w := Finset.mem_erase.mpr ⟨hxw, hxe⟩
          rw [hw'eq, Finset.mem_singleton] at this; exact this
  have hEN_card : E_N.card = 12 := by
    have h2 : 2 * E_N.card = ∑ u ∈ N, (E_N.filter (fun e => u ∈ e)).card := by
      have hL : 2 * E_N.card = ∑ e ∈ E_N, e.card := by
        rw [Finset.sum_congr rfl (fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hL]
      have h1 : ∑ e ∈ E_N, e.card = ∑ e ∈ E_N, ∑ u ∈ N, if u ∈ e then 1 else 0 := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        rw [← Finset.card_filter]
        have hsub : e ⊆ N := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
        congr 1; ext u; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl hEN_deg] at h2
    simp only [Finset.sum_const, smul_eq_mul, hN8] at h2
    omega
  have hNEM_card : NE_M.card = 12 := by
    have h2 : 2 * NE_M.card = ∑ w ∈ M, (NE_M.filter (fun e => w ∈ e)).card := by
      have hL : 2 * NE_M.card = ∑ e ∈ NE_M, e.card := by
        rw [Finset.sum_congr rfl (fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hL]
      have h1 : ∑ e ∈ NE_M, e.card = ∑ e ∈ NE_M, ∑ w ∈ M, if w ∈ e then 1 else 0 := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        rw [← Finset.card_filter]
        have hsub : e ⊆ M := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
        congr 1; ext w; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl hNEM_deg] at h2
    simp only [Finset.sum_const, smul_eq_mul, hM8] at h2
    omega
  -- commonS maps NE_M bijectively to E_N!
  have hcommonS_mem : ∀ e ∈ NE_M, commonS e ∈ E_N := by
    intro e he
    have hesub : e ⊆ M := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
    have hecard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have hnadj : ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ¬ G.Adj a b := (Finset.mem_filter.mp he).2
    rcases Finset.card_eq_two.mp hecard with ⟨w, w', hww', heq⟩
    have hwM : w ∈ M := hesub (by rw [heq]; simp)
    have hw'M : w' ∈ M := hesub (by rw [heq]; simp)
    have hnw : ¬ G.Adj w w' := hnadj w (by rw [heq]; simp) w' (by rw [heq]; simp) hww'
    have hcs : commonS e = S w ∩ S w' := by
      ext u
      simp only [commonS, S, Finset.mem_filter, Finset.mem_inter, nonNeighborFinset,
        Finset.mem_univ, true_and, heq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨huN, hall⟩
        have huw : u ≠ w := by rintro rfl; exact (Finset.mem_filter.mp hwM).2.2 ((SimpleGraph.mem_neighborFinset G v u).mp huN)
        have huw' : u ≠ w' := by rintro rfl; exact (Finset.mem_filter.mp hw'M).2.2 ((SimpleGraph.mem_neighborFinset G v u).mp huN)
        exact ⟨⟨⟨huw, hall w (Or.inl rfl)⟩, huN⟩, ⟨⟨huw', hall w' (Or.inr rfl)⟩, huN⟩⟩
      · rintro ⟨⟨⟨_, h1⟩, huN⟩, ⟨⟨_, h2⟩, _⟩⟩
        refine ⟨huN, ?_⟩
        rintro x (rfl | rfl) <;> assumption
    have hse := hS_inter_edge w hwM w' hw'M hww' hnw
    rw [hcs]
    simp only [E_N, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨fun u hu => (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2, hse.1⟩, hse.2⟩
  have hcommonS_sub_A : ∀ e ∈ NE_M, ∀ u ∈ commonS e, e ⊆ A u := by
    intro e he u hu w hw
    have hesub : e ⊆ M := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
    have huN : u ∈ N := (Finset.mem_filter.mp hu).1
    have hnadj : ¬ G.Adj w u := (Finset.mem_filter.mp hu).2 w hw
    have hwM : w ∈ M := hesub hw
    have hwu : w ≠ u := by rintro rfl; exact (Finset.mem_filter.mp hwM).2.2 ((SimpleGraph.mem_neighborFinset G v w).mp huN)
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, fun h => hnadj (G.symm.symm _ _ h)⟩, hwM⟩
  have hcommonS_inj : Set.InjOn commonS (NE_M : Set (Finset V)) := by
    intro e₁ he₁ e₂ he₂ heq
    have hcs1 : commonS e₁ ∈ E_N := hcommonS_mem e₁ he₁
    have hcard_cs : (commonS e₁).card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hcs1).1).2
    have hsub_cs : commonS e₁ ⊆ N := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hcs1).1).1
    have hadj_cs : ∀ a ∈ commonS e₁, ∀ b ∈ commonS e₁, a ≠ b → G.Adj a b := (Finset.mem_filter.mp hcs1).2
    rcases Finset.card_eq_two.mp hcard_cs with ⟨u, u', huu', hcs_eq⟩
    have hu_cs : u ∈ commonS e₁ := by rw [hcs_eq]; simp
    have hu'_cs : u' ∈ commonS e₁ := by rw [hcs_eq]; simp
    have hA2 : (A u ∩ A u').card = 2 :=
      hA_inter_card2 u (hsub_cs hu_cs) u' (hsub_cs hu'_cs) (hadj_cs u hu_cs u' hu'_cs huu')
    have h1_sub : e₁ ⊆ A u ∩ A u' := Finset.subset_inter
      (hcommonS_sub_A e₁ he₁ u hu_cs) (hcommonS_sub_A e₁ he₁ u' hu'_cs)
    have h2_sub : e₂ ⊆ A u ∩ A u' := Finset.subset_inter
      (hcommonS_sub_A e₂ he₂ u (heq ▸ hu_cs)) (hcommonS_sub_A e₂ he₂ u' (heq ▸ hu'_cs))
    have hc1 : e₁.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he₁).1).2
    have hc2 : e₂.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he₂).1).2
    have he1_eq : e₁ = A u ∩ A u' := Finset.eq_of_subset_of_card_le h1_sub (by omega)
    have he2_eq : e₂ = A u ∩ A u' := Finset.eq_of_subset_of_card_le h2_sub (by omega)
    exact he1_eq.trans he2_eq.symm
  have hcommonS_surj : NE_M.image commonS = E_N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      exact hcommonS_mem e he
    · rw [Finset.card_image_of_injOn hcommonS_inj, hNEM_card, hEN_card]
  -- Corollary 1: For every edge u ~ u' in N, A u ∩ A u' ∈ NE_M and commonS (A u ∩ A u') = {u, u'}
  have hA_inter_NE : ∀ u ∈ N, ∀ u' ∈ N, G.Adj u u' →
      A u ∩ A u' ∈ NE_M ∧ commonS (A u ∩ A u') = {u, u'} := by
    intro u hu u' hu' huu'
    have hne : u ≠ u' := G.ne_of_adj huu'
    have hpair_EN : ({u, u'} : Finset V) ∈ E_N := by
      simp only [E_N, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact huu'
        · exact G.symm.symm _ _ huu'
        · exact absurd rfl hab
    rw [← hcommonS_surj] at hpair_EN
    rcases Finset.mem_image.mp hpair_EN with ⟨e, he, hcs_eq⟩
    have hsub : e ⊆ A u ∩ A u' := Finset.subset_inter
      (hcommonS_sub_A e he u (by rw [hcs_eq]; simp))
      (hcommonS_sub_A e he u' (by rw [hcs_eq]; simp))
    have hc_e : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have hc_A : (A u ∩ A u').card = 2 := hA_inter_card2 u hu u' hu' huu'
    have heq : e = A u ∩ A u' := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq]
    exact ⟨he, hcs_eq⟩
  -- Corollary 2: For every w ∈ M, S w spans EXACTLY 3 edges of E_N!
  have hS_edges3 : ∀ w ∈ M, (E_N.filter (fun e => e ⊆ S w)).card = 3 := by
    intro w hw
    rw [← hNEM_deg w hw]
    symm
    refine Finset.card_bij (fun e _ => commonS e) ?_ ?_ ?_
    · intro e he
      have heNE : e ∈ NE_M := (Finset.mem_filter.mp he).1
      have hwe : w ∈ e := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨hcommonS_mem e heNE, ?_⟩
      intro u hu
      have huN : u ∈ N := (Finset.mem_filter.mp hu).1
      have hnadj : ¬ G.Adj w u := (Finset.mem_filter.mp hu).2 w hwe
      have huw : u ≠ w := by rintro rfl; exact (Finset.mem_filter.mp hw).2.2 ((SimpleGraph.mem_neighborFinset G v u).mp huN)
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw, hnadj⟩, huN⟩
    · intro e₁ he₁ e₂ he₂ heq
      exact hcommonS_inj (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 heq
    · intro e he
      have heEN : e ∈ E_N := (Finset.mem_filter.mp he).1
      have hesub : e ⊆ S w := (Finset.mem_filter.mp he).2
      have hcard_e : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heEN).1).2
      have hsub_e : e ⊆ N := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heEN).1).1
      have hadj_e : ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b := (Finset.mem_filter.mp heEN).2
      rcases Finset.card_eq_two.mp hcard_e with ⟨u, u', huu', he_eq⟩
      have huN : u ∈ N := hsub_e (by rw [he_eq]; simp)
      have hu'N : u' ∈ N := hsub_e (by rw [he_eq]; simp)
      have huu'_adj : G.Adj u u' := hadj_e u (by rw [he_eq]; simp) u' (by rw [he_eq]; simp) huu'
      have hA_ne := hA_inter_NE u huN u' hu'N huu'_adj
      have hwAu : w ∈ A u := by
        have huS : u ∈ S w := hesub (by rw [he_eq]; simp)
        have h1 : u ≠ w := (Finset.mem_filter.mp (Finset.mem_inter.mp huS).1).2.1
        have h2 : ¬ G.Adj w u := (Finset.mem_filter.mp (Finset.mem_inter.mp huS).1).2.2
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1.symm, fun h => h2 (G.symm.symm _ _ h)⟩, hw⟩
      have hwAu' : w ∈ A u' := by
        have hu'S : u' ∈ S w := hesub (by rw [he_eq]; simp)
        have h1 : u' ≠ w := (Finset.mem_filter.mp (Finset.mem_inter.mp hu'S).1).2.1
        have h2 : ¬ G.Adj w u' := (Finset.mem_filter.mp (Finset.mem_inter.mp hu'S).1).2.2
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1.symm, fun h => h2 (G.symm.symm _ _ h)⟩, hw⟩
      refine ⟨A u ∩ A u', Finset.mem_filter.mpr ⟨hA_ne.1, Finset.mem_inter.mpr ⟨hwAu, hwAu'⟩⟩, ?_⟩
      rw [hA_ne.2, he_eq]
  -- Step 4b: Label N ≅ V₈ via exists_v8_labeling!
  rcases exists_v8_labeling hα hN8 hnoK3_N hN_reg3 with ⟨f, hf_inj, hf_mem, hf_surj, hf_adj⟩
  -- For each w ∈ M, let I w ⊆ Fin 8 be the preimage of S w under f
  let I : V → Finset (Fin 8) := fun w => Finset.univ.filter (fun i => f i ∈ S w)
  have hI_mem : ∀ w ∈ M, ∀ i : Fin 8, i ∈ I w ↔ ¬ G.Adj w (f i) := by
    intro w hw i
    simp only [I, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      nonNeighborFinset, hf_mem i, and_true]
    have hne : f i ≠ w := by
      rintro heq
      exact (Finset.mem_filter.mp hw).2.2 (heq ▸ (SimpleGraph.mem_neighborFinset G v (f i)).mp (hf_mem i))
    exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  have hI_card4 : ∀ w ∈ M, (I w).card = 4 := by
    intro w hw
    have himg : (I w).image f = S w := by
      ext u
      simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro huS
        have huN : u ∈ N := (Finset.mem_inter.mp huS).2
        rcases hf_surj u huN with ⟨i, rfl⟩
        exact ⟨i, huS, rfl⟩
    have hS4' : (S w).card = 4 := hS_card4 w hw
    rw [← hS4', ← himg, Finset.card_image_of_injective _ hf_inj]
  -- Count V₈-edges inside I w = 3!
  have hI_edges3 : ∀ w ∈ M, (v8Edges (I w)).card = 3 := by
    intro w hw
    rw [← hS_edges3 w hw]
    refine Finset.card_bij (fun p _ => p.image f) ?_ ?_ ?_
    · intro p hp
      have hpsub : p ⊆ I w := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
      have hpcard : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
      have hpadj : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → v8Adj i j := (Finset.mem_filter.mp hp).2
      simp only [E_N, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hf_mem i
      · rw [Finset.card_image_of_injective _ hf_inj, hpcard]
      · intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
        exact (hf_adj i j).mpr (hpadj i hi j hj (fun h => hab (congrArg f h)))
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp (hpsub hi)).2
    · intro p₁ _ p₂ _ heq
      ext i
      constructor
      · intro hi
        have : f i ∈ p₂.image f := heq ▸ Finset.mem_image_of_mem f hi
        rcases Finset.mem_image.mp this with ⟨j, hj, hji⟩
        exact (hf_inj hji) ▸ hj
      · intro hi
        have : f i ∈ p₁.image f := heq.symm ▸ Finset.mem_image_of_mem f hi
        rcases Finset.mem_image.mp this with ⟨j, hj, hji⟩
        exact (hf_inj hji) ▸ hj
    · intro e he
      have heEN : e ∈ E_N := (Finset.mem_filter.mp he).1
      have hesubS : e ⊆ S w := (Finset.mem_filter.mp he).2
      have hesubN : e ⊆ N := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heEN).1).1
      have hecard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heEN).1).2
      have headj : ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b := (Finset.mem_filter.mp heEN).2
      let p : Finset (Fin 8) := Finset.univ.filter (fun i => f i ∈ e)
      have hpimg : p.image f = e := by
        ext u; simp only [Finset.mem_image, p, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hue; rcases hf_surj u (hesubN hue) with ⟨i, rfl⟩; exact ⟨i, hue, rfl⟩
      have hpcard : p.card = 2 := by
        rw [← hecard, ← hpimg, Finset.card_image_of_injective _ hf_inj]
      refine ⟨p, ?_, hpimg⟩
      simp only [v8Edges, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, hpcard⟩, ?_⟩
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hesubS (Finset.mem_filter.mp hi).2⟩
      · intro i hi j hj hij
        exact (hf_adj i j).mp (headj (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2
          (fun h => hij (hf_inj h)))
  -- Step 4c: Spoke-Covering Lemma — EVERY w ∈ M has a spoke {k, k+4} ⊆ I w!
  let spokeA (k : Fin 4) : Finset V := A (f ⟨k.1, by omega⟩) ∩ A (f ⟨k.1 + 4, by omega⟩)
  have hspoke_card2 : ∀ k : Fin 4, (spokeA k).card = 2 := by
    intro k
    exact hA_inter_card2 _ (hf_mem _) _ (hf_mem _) ((hf_adj _ _).mpr (v8_spoke_adj k))
  have hspoke_disj : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → Disjoint (spokeA k₁) (spokeA k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwM : w ∈ M := (Finset.mem_inter.mp (Finset.mem_inter.mp hw1).1).2
    let Q4 : Finset (Fin 8) := {⟨k₁.1, by omega⟩, ⟨k₁.1 + 4, by omega⟩, ⟨k₂.1, by omega⟩, ⟨k₂.1 + 4, by omega⟩}
    have hQ4_sub : Q4 ⊆ I w := by
      intro i hi
      simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [hI_mem w hwM i]
      rcases hi with rfl | rfl | rfl | rfl
      · exact fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw1).1).1).2.2 (G.symm.symm _ _ h)
      · exact fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw1).2).1).2.2 (G.symm.symm _ _ h)
      · exact fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw2).1).1).2.2 (G.symm.symm _ _ h)
      · exact fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw2).2).1).2.2 (G.symm.symm _ _ h)
    have hQ4_card : Q4.card = 4 := v8_two_spokes_card4 k₁ k₂ hne
    have hIw_eq : I w = Q4 := (Finset.eq_of_subset_of_card_le hQ4_sub (by rw [hI_card4 w hwM, hQ4_card])).symm
    have he3 := hI_edges3 w hwM
    rw [hIw_eq] at he3
    exact v8_two_spokes_edges_ne3 k₁ k₂ hne he3
  have hspoke_cover : ∀ w ∈ M, ∃ k : Fin 4, ⟨k.1, by omega⟩ ∈ I w ∧ ⟨k.1 + 4, by omega⟩ ∈ I w := by
    have hunion_sub : (Finset.univ : Finset (Fin 4)).biUnion spokeA ⊆ M := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨k, _, hwk⟩
      exact (Finset.mem_inter.mp (Finset.mem_inter.mp hwk).1).2
    have hunion_card : ((Finset.univ : Finset (Fin 4)).biUnion spokeA).card = 8 := by
      rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne => hspoke_disj k₁ k₂ hne)]
      rw [Finset.sum_congr rfl (fun k _ => hspoke_card2 k)]
      simp
    have hunion_eq : (Finset.univ : Finset (Fin 4)).biUnion spokeA = M :=
      Finset.eq_of_subset_of_card_le hunion_sub (by omega)
    intro w hwM
    have hwU : w ∈ (Finset.univ : Finset (Fin 4)).biUnion spokeA := hunion_eq.symm ▸ hwM
    rcases Finset.mem_biUnion.mp hwU with ⟨k, _, hwk⟩
    refine ⟨k, ?_, ?_⟩
    · rw [hI_mem w hwM]
      exact fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hwk).1).1).2.2 (G.symm.symm _ _ h)
    · rw [hI_mem w hwM]
      exact fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hwk).2).1).2.2 (G.symm.symm _ _ h)
  -- Step 4d: Split A (f 4) = {w₈, w₉} ⊔ {w₁₀, w₁₁} where {w₈, w₉} = A (f 0) ∩ A (f 4)
  have h04_adj : G.Adj (f 0) (f 4) := (hf_adj 0 4).mpr (by decide)
  have hA04_card : (A (f 0) ∩ A (f 4)).card = 2 := hA_inter_card2 (f 0) (hf_mem 0) (f 4) (hf_mem 4) h04_adj
  have hA04_NE : A (f 0) ∩ A (f 4) ∈ NE_M := (hA_inter_NE (f 0) (hf_mem 0) (f 4) (hf_mem 4) h04_adj).1
  rcases Finset.card_eq_two.mp hA04_card with ⟨w₈, w₉, hw89_ne, hA04_eq⟩
  have hw8_04 : w₈ ∈ A (f 0) ∩ A (f 4) := by rw [hA04_eq]; simp
  have hw9_04 : w₉ ∈ A (f 0) ∩ A (f 4) := by rw [hA04_eq]; simp
  have hw8M : w₈ ∈ M := (Finset.mem_inter.mp (Finset.mem_inter.mp hw8_04).1).2
  have hw9M : w₉ ∈ M := (Finset.mem_inter.mp (Finset.mem_inter.mp hw9_04).1).2
  have hw89_nadj : ¬ G.Adj w₈ w₉ :=
    (Finset.mem_filter.mp hA04_NE).2 w₈ hw8_04 w₉ hw9_04 hw89_ne
  have hA4_sdiff_card : (A (f 4) \ (A (f 0) ∩ A (f 4))).card = 2 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hA_card4 (f 4) (hf_mem 4), hA04_card]
  rcases Finset.card_eq_two.mp hA4_sdiff_card with ⟨w₁₀, w₁₁, hw1011_ne, hA4_sdiff_eq⟩
  have hw10_sd : w₁₀ ∈ A (f 4) \ (A (f 0) ∩ A (f 4)) := by rw [hA4_sdiff_eq]; simp
  have hw11_sd : w₁₁ ∈ A (f 4) \ (A (f 0) ∩ A (f 4)) := by rw [hA4_sdiff_eq]; simp
  have hw10_A4 : w₁₀ ∈ A (f 4) := (Finset.mem_sdiff.mp hw10_sd).1
  have hw11_A4 : w₁₁ ∈ A (f 4) := (Finset.mem_sdiff.mp hw11_sd).1
  have hw10M : w₁₀ ∈ M := (Finset.mem_inter.mp hw10_A4).2
  have hw11M : w₁₁ ∈ M := (Finset.mem_inter.mp hw11_A4).2
  have hA4_eq : A (f 4) = {w₈, w₉, w₁₀, w₁₁} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hx0 : x ∈ A (f 0) ∩ A (f 4)
      · rw [hA04_eq] at hx0; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
        rcases hx0 with rfl | rfl <;> simp
      · have : x ∈ A (f 4) \ (A (f 0) ∩ A (f 4)) := Finset.mem_sdiff.mpr ⟨hx, hx0⟩
        rw [hA4_sdiff_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact (Finset.mem_inter.mp hw8_04).2
      · exact (Finset.mem_inter.mp hw9_04).2
      · exact hw10_A4
      · exact hw11_A4
  have hw10_not0 : w₁₀ ∉ A (f 0) := fun h => (Finset.mem_sdiff.mp hw10_sd).2 (Finset.mem_inter.mpr ⟨h, hw10_A4⟩)
  have hw11_not0 : w₁₁ ∉ A (f 0) := fun h => (Finset.mem_sdiff.mp hw11_sd).2 (Finset.mem_inter.mpr ⟨h, hw11_A4⟩)
  have hw8_ne10 : w₈ ≠ w₁₀ := fun h => hw10_not0 (h ▸ (Finset.mem_inter.mp hw8_04).1)
  have hw8_ne11 : w₈ ≠ w₁₁ := fun h => hw11_not0 (h ▸ (Finset.mem_inter.mp hw8_04).1)
  have hw9_ne10 : w₉ ≠ w₁₀ := fun h => hw10_not0 (h ▸ (Finset.mem_inter.mp hw9_04).1)
  have hw9_ne11 : w₉ ≠ w₁₁ := fun h => hw11_not0 (h ▸ (Finset.mem_inter.mp hw9_04).1)
  have h0_adj10 : G.Adj (f 0) w₁₀ := by
    by_contra hno
    have hne : w₁₀ ≠ f 0 := by rintro rfl; exact (Finset.mem_filter.mp hw10M).2.2 ((SimpleGraph.mem_neighborFinset G v (f 0)).mp (hf_mem 0))
    exact hw10_not0 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w₁₀, hne, hno⟩, hw10M⟩)
  have h0_adj11 : G.Adj (f 0) w₁₁ := by
    by_contra hno
    have hne : w₁₁ ≠ f 0 := by rintro rfl; exact (Finset.mem_filter.mp hw11M).2.2 ((SimpleGraph.mem_neighborFinset G v (f 0)).mp (hf_mem 0))
    exact hw11_not0 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w₁₁, hne, hno⟩, hw11M⟩)
  -- Step 4e: 5-Line Refutation of `G.Adj w₁₀ w₁₁`!
  have hw1011_nadj : ¬ G.Adj w₁₀ w₁₁ := by
    intro hadj1011
    -- Helper: core contradiction once we have (a, b) = (w₈, w₉) or (w₉, w₈) and (x, y) = (w₁₀, w₁₁) or (w₁₁, w₁₀)
    -- with A(f 4) ∩ A(f 3) = {a, x} and A(f 4) ∩ A(f 5) = {b, y}!
    have hcontra_core : ∀ (a b x y : V),
        a ∈ M → b ∈ M → x ∈ M → y ∈ M →
        a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
        ¬ G.Adj a b → G.Adj x y →
        G.Adj (f 0) x → G.Adj (f 0) y →
        A (f 4) ∩ A (f 3) = {a, x} → A (f 4) ∩ A (f 5) = {b, y} →
        A (f 4) ∩ A (f 3) ∈ NE_M → A (f 4) ∩ A (f 5) ∈ NE_M →
        False := by
      intro a b x y haM hbM hxM hyM hab hax hay hbx hby hxy nab exy e0x e0y hA43 hA45 hNE43 hNE45
      have nax : ¬ G.Adj a x := (Finset.mem_filter.mp hNE43).2 a (by rw [hA43]; simp) x (by rw [hA43]; simp) hax
      have nby : ¬ G.Adj b y := (Finset.mem_filter.mp hNE45).2 b (by rw [hA45]; simp) y (by rw [hA45]; simp) hby
      have eay : G.Adj a y := by
        rcases hnoI3_M a haM b hbM y hyM hab hay hby with h | h | h
        · exact absurd h nab
        · exact h
        · exact absurd h nby
      -- Membership of {0, 3, 4, 5} in I x and I y
      have hx_in43 : x ∈ A (f 4) ∩ A (f 3) := by rw [hA43]; simp
      have hy_in45 : y ∈ A (f 4) ∩ A (f 5) := by rw [hA45]; simp
      have ha_in43 : a ∈ A (f 4) ∩ A (f 3) := by rw [hA43]; simp
      have hx4 : (4 : Fin 8) ∈ I x := (hI_mem x hxM 4).mpr (fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx_in43).1).1).2.2 (G.symm.symm _ _ h))
      have hx3 : (3 : Fin 8) ∈ I x := (hI_mem x hxM 3).mpr (fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx_in43).2).1).2.2 (G.symm.symm _ _ h))
      have hx0 : (0 : Fin 8) ∉ I x := fun h => (hI_mem x hxM 0).mp h (G.symm.symm _ _ e0x)
      have hx5 : (5 : Fin 8) ∉ I x := by
        intro h
        have hxA5 : x ∈ A (f 5) := by
          have hne : x ≠ f 5 := by rintro rfl; exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v (f 5)).mp (hf_mem 5))
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne, fun h' => (hI_mem x hxM 5).mp h (G.symm.symm _ _ h')⟩, hxM⟩
        have hx45 : x ∈ A (f 4) ∩ A (f 5) := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx_in43).1, hxA5⟩
        rw [hA45] at hx45; simp only [Finset.mem_insert, Finset.mem_singleton] at hx45
        rcases hx45 with rfl | rfl
        · exact hbx rfl
        · exact hxy rfl
      have hy4 : (4 : Fin 8) ∈ I y := (hI_mem y hyM 4).mpr (fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy_in45).1).1).2.2 (G.symm.symm _ _ h))
      have hy5 : (5 : Fin 8) ∈ I y := (hI_mem y hyM 5).mpr (fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy_in45).2).1).2.2 (G.symm.symm _ _ h))
      have hy0 : (0 : Fin 8) ∉ I y := fun h => (hI_mem y hyM 0).mp h (G.symm.symm _ _ e0y)
      have hy3 : (3 : Fin 8) ∉ I y := by
        intro h
        have hyA3 : y ∈ A (f 3) := by
          have hne : y ≠ f 3 := by rintro rfl; exact (Finset.mem_filter.mp hyM).2.2 ((SimpleGraph.mem_neighborFinset G v (f 3)).mp (hf_mem 3))
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne, fun h' => (hI_mem y hyM 3).mp h (G.symm.symm _ _ h')⟩, hyM⟩
        have hy43 : y ∈ A (f 4) ∩ A (f 3) := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy_in45).1, hyA3⟩
        rw [hA43] at hy43; simp only [Finset.mem_insert, Finset.mem_singleton] at hy43
        rcases hy43 with rfl | rfl
        · exact hay rfl
        · exact hxy rfl
      have hfx := v8_fin34 (I x) (hI_card4 x hxM) (hI_edges3 x hxM) (hspoke_cover x hxM) hx3 hx4 hx0 hx5
      have hfy := v8_fin45 (I y) (hI_card4 y hyM) (hI_edges3 y hyM) (hspoke_cover y hyM) hy4 hy5 hy0 hy3
      -- Since {f 0, x, y} is a K₃ and f 0 ~ f 1, f 0 ~ f 7: 1 ∈ I x ∪ I y and 7 ∈ I x ∪ I y!
      have h1_in_y : (1 : Fin 8) ∈ I y := by
        by_contra h1ny
        have e1x : G.Adj (f 1) x := by
          by_contra hn; exact hfx.1 ((hI_mem x hxM 1).mpr (fun h => hn (G.symm.symm _ _ h)))
        have e1y : G.Adj (f 1) y := by
          by_contra hn; exact h1ny ((hI_mem y hyM 1).mpr (fun h => hn (G.symm.symm _ _ h)))
        exact absurd_clique4 hnoK4 ((hf_adj 0 1).mpr (by decide)) e0x e0y e1x e1y exy
      have h7_in_x : (7 : Fin 8) ∈ I x := by
        by_contra h7nx
        have e7x : G.Adj (f 7) x := by
          by_contra hn; exact h7nx ((hI_mem x hxM 7).mpr (fun h => hn (G.symm.symm _ _ h)))
        have e7y : G.Adj (f 7) y := by
          by_contra hn; exact hfy.1 ((hI_mem y hyM 7).mpr (fun h => hn (G.symm.symm _ _ h)))
        exact absurd_clique4 hnoK4 ((hf_adj 0 7).mpr (by decide)) e0x e0y e7x e7y exy
      -- Pin down I x = {3, 4, 6, 7} and I y = {4, 5, 1, 2}!
      have hIx_eq : I x = {3, 4, 6, 7} := by
        rcases hfx.2 h7_in_x with hbad | hok
        · -- I x = {3, 4, 2, 7} gives I₄ = {x, f 2, f 4, f 7}!
          have h2 : ¬ G.Adj x (f 2) := (hI_mem x hxM 2).mp (by rw [hbad]; simp)
          have h4' : ¬ G.Adj x (f 4) := (hI_mem x hxM 4).mp (by rw [hbad]; simp)
          have h7' : ¬ G.Adj x (f 7) := (hI_mem x hxM 7).mp (by rw [hbad]; simp)
          have hne_x : ∀ i : Fin 8, x ≠ f i := fun i heq =>
            (Finset.mem_filter.mp hxM).2.2 (heq ▸ (SimpleGraph.mem_neighborFinset G v (f i)).mp (hf_mem i))
          exact (absurd_indep4 hα (hne_x 2) (hne_x 4) (hne_x 7)
            (fun h => by have := hf_inj h; omega) (fun h => by have := hf_inj h; omega)
            (fun h => by have := hf_inj h; omega)
            h2 h4' h7'
            (fun h => by have := (hf_adj 2 4).mp h; revert this; decide)
            (fun h => by have := (hf_adj 2 7).mp h; revert this; decide)
            (fun h => by have := (hf_adj 4 7).mp h; revert this; decide)).elim
        · exact hok
      have hIy_eq : I y = {4, 5, 1, 2} := by
        rcases hfy.2 h1_in_y with hok | hbad
        · exact hok
        · -- I y = {4, 5, 1, 6} gives I₄ = {y, f 1, f 4, f 6}!
          have h1' : ¬ G.Adj y (f 1) := (hI_mem y hyM 1).mp (by rw [hbad]; simp)
          have h4' : ¬ G.Adj y (f 4) := (hI_mem y hyM 4).mp (by rw [hbad]; simp)
          have h6' : ¬ G.Adj y (f 6) := (hI_mem y hyM 6).mp (by rw [hbad]; simp)
          have hne_y : ∀ i : Fin 8, y ≠ f i := fun i heq =>
            (Finset.mem_filter.mp hyM).2.2 (heq ▸ (SimpleGraph.mem_neighborFinset G v (f i)).mp (hf_mem i))
          exact (absurd_indep4 hα (hne_y 1) (hne_y 4) (hne_y 6)
            (fun h => by have := hf_inj h; omega) (fun h => by have := hf_inj h; omega)
            (fun h => by have := hf_inj h; omega)
            h1' h4' h6'
            (fun h => by have := (hf_adj 1 4).mp h; revert this; decide)
            (fun h => by have := (hf_adj 1 6).mp h; revert this; decide)
            (fun h => by have := (hf_adj 4 6).mp h; revert this; decide)).elim
      -- FINAL 5 LINES: y ~ f 6, y ~ f 7, a ~ y, f 6 ~ f 7 => a ≁ f 6 ∨ a ≁ f 7 => I₄ = {a, x, f 4, f 6/7}!
      have ey6 : G.Adj y (f 6) := by
        by_contra hn
        have h6I : (6 : Fin 8) ∈ I y := (hI_mem y hyM 6).mpr hn
        rw [hIy_eq] at h6I; revert h6I; decide
      have ey7 : G.Adj y (f 7) := by
        by_contra hn
        have h7I : (7 : Fin 8) ∈ I y := (hI_mem y hyM 7).mpr hn
        rw [hIy_eq] at h7I; revert h7I; decide
      have h67 : G.Adj (f 6) (f 7) := (hf_adj 6 7).mpr (by decide)
      have ha4 : ¬ G.Adj a (f 4) := fun h =>
        (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha_in43).1).1).2.2 (G.symm.symm _ _ h)
      have hx4' : ¬ G.Adj x (f 4) := (hI_mem x hxM 4).mp hx4
      have hx6' : ¬ G.Adj x (f 6) := (hI_mem x hxM 6).mp (by rw [hIx_eq]; simp)
      have hx7' : ¬ G.Adj x (f 7) := (hI_mem x hxM 7).mp (by rw [hIx_eq]; simp)
      have hne_a : ∀ i : Fin 8, a ≠ f i := fun i heq =>
        (Finset.mem_filter.mp haM).2.2 (heq ▸ (SimpleGraph.mem_neighborFinset G v (f i)).mp (hf_mem i))
      have hne_x : ∀ i : Fin 8, x ≠ f i := fun i heq =>
        (Finset.mem_filter.mp hxM).2.2 (heq ▸ (SimpleGraph.mem_neighborFinset G v (f i)).mp (hf_mem i))
      by_cases ea6 : G.Adj a (f 6)
      · by_cases ea7 : G.Adj a (f 7)
        · exact absurd_clique4 hnoK4 eay ea6 ea7 ey6 ey7 h67
        · exact absurd_indep4 hα hax (hne_a 4) (hne_a 7) (hne_x 4) (hne_x 7)
            (fun h => by have := hf_inj h; omega)
            nax ha4 ea7 hx4' hx7'
            (fun h => by have := (hf_adj 4 7).mp h; revert this; decide)
      · exact absurd_indep4 hα hax (hne_a 4) (hne_a 6) (hne_x 4) (hne_x 6)
          (fun h => by have := hf_inj h; omega)
          nax ha4 ea6 hx4' hx6'
          (fun h => by have := (hf_adj 4 6).mp h; revert this; decide)
    -- Now pin down A(f 4) ∩ A(f 3) and A(f 4) ∩ A(f 5) as disjoint non-edges matching {w₈, w₉} to {w₁₀, w₁₁}!
    have h43_adj : G.Adj (f 4) (f 3) := (hf_adj 4 3).mpr (by decide)
    have h45_adj : G.Adj (f 4) (f 5) := (hf_adj 4 5).mpr (by decide)
    have hA43_NE := hA_inter_NE (f 4) (hf_mem 4) (f 3) (hf_mem 3) h43_adj
    have hA45_NE := hA_inter_NE (f 4) (hf_mem 4) (f 5) (hf_mem 5) h45_adj
    have hA43_c2 : (A (f 4) ∩ A (f 3)).card = 2 := hA_inter_card2 (f 4) (hf_mem 4) (f 3) (hf_mem 3) h43_adj
    have hA45_c2 : (A (f 4) ∩ A (f 5)).card = 2 := hA_inter_card2 (f 4) (hf_mem 4) (f 5) (hf_mem 5) h45_adj
    -- Neither A(f 4) ∩ A(f 3) nor A(f 4) ∩ A(f 5) can be {w₈, w₉} (different commonS!) or {w₁₀, w₁₁} (w₁₀ ~ w₁₁!)
    have hne_04_43 : A (f 4) ∩ A (f 3) ≠ A (f 0) ∩ A (f 4) := by
      intro heq
      have h1 := (hA_inter_NE (f 0) (hf_mem 0) (f 4) (hf_mem 4) h04_adj).2
      have h2 := hA43_NE.2
      rw [heq, h1] at h2
      have h3m : f 3 ∈ ({f 0, f 4} : Finset V) := by rw [h2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3m
      rcases h3m with h | h <;> (have := hf_inj h; omega)
    have hne_04_45 : A (f 4) ∩ A (f 5) ≠ A (f 0) ∩ A (f 4) := by
      intro heq
      have h1 := (hA_inter_NE (f 0) (hf_mem 0) (f 4) (hf_mem 4) h04_adj).2
      have h2 := hA45_NE.2
      rw [heq, h1] at h2
      have h5m : f 5 ∈ ({f 0, f 4} : Finset V) := by rw [h2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5m
      rcases h5m with h | h <;> (have := hf_inj h; omega)
    -- No vertex w ∈ A(f 4) can lie in ALL THREE of A(f 0), A(f 3), A(f 5) (else I₄ = {w, f 0, f 3, f 5}!)
    have hno_triple : ∀ w ∈ A (f 0) ∩ A (f 4), ¬ (w ∈ A (f 3) ∧ w ∈ A (f 5)) := by
      intro w hw ⟨hw3, hw5⟩
      have hwM : w ∈ M := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).2
      have hne_w : ∀ i : Fin 8, w ≠ f i := fun i heq =>
        (Finset.mem_filter.mp hwM).2.2 (heq ▸ (SimpleGraph.mem_neighborFinset G v (f i)).mp (hf_mem i))
      have nw0 : ¬ G.Adj w (f 0) := fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1).2.2 (G.symm.symm _ _ h)
      have nw3 : ¬ G.Adj w (f 3) := fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp hw3).1).2.2 (G.symm.symm _ _ h)
      have nw5 : ¬ G.Adj w (f 5) := fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp hw5).1).2.2 (G.symm.symm _ _ h)
      exact absurd_indep4 hα (hne_w 0) (hne_w 3) (hne_w 5)
        (fun h => by have := hf_inj h; omega) (fun h => by have := hf_inj h; omega)
        (fun h => by have := hf_inj h; omega)
        nw0 nw3 nw5
        (fun h => by have := (hf_adj 0 3).mp h; revert this; decide)
        (fun h => by have := (hf_adj 0 5).mp h; revert this; decide)
        (fun h => by have := (hf_adj 3 5).mp h; revert this; decide)
    -- Helper: any 2-element subset e ⊆ A(f 4) in NE_M other than {w₈, w₉} must match one of {w₈, w₉} to one of {w₁₀, w₁₁}
    have hpair_form : ∀ e : Finset V, e ⊆ A (f 4) → e.card = 2 → e ∈ NE_M → e ≠ A (f 0) ∩ A (f 4) →
        e = {w₈, w₁₀} ∨ e = {w₈, w₁₁} ∨ e = {w₉, w₁₀} ∨ e = {w₉, w₁₁} := by
      intro e hesub he2 heNE hene04
      rcases Finset.card_eq_two.mp he2 with ⟨p, q, hpq, rfl⟩
      have hp4 : p ∈ A (f 4) := hesub (by simp)
      have hq4 : q ∈ A (f 4) := hesub (by simp)
      have npq : ¬ G.Adj p q := (Finset.mem_filter.mp heNE).2 p (by simp) q (by simp) hpq
      rw [hA4_eq] at hp4 hq4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp4 hq4
      rcases hp4 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact absurd hA04_eq.symm hene04
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; apply hene04; rw [hA04_eq]; ext z; simp [or_comm]
      · exact absurd rfl hpq
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (by ext z; simp [or_comm])
      · exact Or.inr (Or.inr (Or.inl (by ext z; simp [or_comm])))
      · exact absurd rfl hpq
      · exact absurd hadj1011 npq
      · exact Or.inr (Or.inl (by ext z; simp [or_comm]))
      · exact Or.inr (Or.inr (Or.inr (by ext z; simp [or_comm])))
      · exact absurd (G.symm.symm _ _ hadj1011) npq
      · exact absurd rfl hpq
    have h43_form := hpair_form (A (f 4) ∩ A (f 3)) Finset.inter_subset_left hA43_c2 hA43_NE.1 hne_04_43
    have h45_form := hpair_form (A (f 4) ∩ A (f 5)) Finset.inter_subset_left hA45_c2 hA45_NE.1 hne_04_45
    -- Helper: if w₁₀ (or w₁₁) is non-adj to BOTH w₈ and w₉, then {w₈, w₉, w₁₀} is an I₃ in M!
    have hno_both89 : ∀ x ∈ M, x ≠ w₈ → x ≠ w₉ → ¬ (¬ G.Adj w₈ x ∧ ¬ G.Adj w₉ x) := by
      intro x hxM hx8 hx9 ⟨n8, n9⟩
      rcases hnoI3_M w₈ hw8M w₉ hw9M x hxM hw89_ne hx8.symm hx9.symm with h | h | h
      · exact hw89_nadj h
      · exact n8 h
      · exact n9 h
    rcases h43_form with h43 | h43 | h43 | h43 <;> rcases h45_form with h45 | h45 | h45 | h45
    · exact hno_triple w₈ hw8_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
    · exact hno_triple w₈ hw8_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
    · exact hno_both89 w₁₀ hw10M hw8_ne10.symm hw9_ne10.symm
        ⟨(Finset.mem_filter.mp hA43_NE.1).2 w₈ (by rw [h43]; simp) w₁₀ (by rw [h43]; simp) hw8_ne10,
         (Finset.mem_filter.mp hA45_NE.1).2 w₉ (by rw [h45]; simp) w₁₀ (by rw [h45]; simp) hw9_ne10⟩
    · exact hcontra_core w₈ w₉ w₁₀ w₁₁ hw8M hw9M hw10M hw11M
        hw89_ne hw8_ne10 hw8_ne11 hw9_ne10 hw9_ne11 hw1011_ne
        hw89_nadj hadj1011 h0_adj10 h0_adj11 h43 h45 hA43_NE.1 hA45_NE.1
    · exact hno_triple w₈ hw8_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
    · exact hno_triple w₈ hw8_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
    · exact hcontra_core w₈ w₉ w₁₁ w₁₀ hw8M hw9M hw11M hw10M
        hw89_ne hw8_ne11 hw8_ne10 hw9_ne11 hw9_ne10 hw1011_ne.symm
        hw89_nadj (G.symm.symm _ _ hadj1011) h0_adj11 h0_adj10 h43 h45 hA43_NE.1 hA45_NE.1
    · exact hno_both89 w₁₁ hw11M hw8_ne11.symm hw9_ne11.symm
        ⟨(Finset.mem_filter.mp hA43_NE.1).2 w₈ (by rw [h43]; simp) w₁₁ (by rw [h43]; simp) hw8_ne11,
         (Finset.mem_filter.mp hA45_NE.1).2 w₉ (by rw [h45]; simp) w₁₁ (by rw [h45]; simp) hw9_ne11⟩
    · exact hno_both89 w₁₀ hw10M hw8_ne10.symm hw9_ne10.symm
        ⟨(Finset.mem_filter.mp hA45_NE.1).2 w₈ (by rw [h45]; simp) w₁₀ (by rw [h45]; simp) hw8_ne10,
         (Finset.mem_filter.mp hA43_NE.1).2 w₉ (by rw [h43]; simp) w₁₀ (by rw [h43]; simp) hw9_ne10⟩
    · exact hcontra_core w₉ w₈ w₁₀ w₁₁ hw9M hw8M hw10M hw11M
        hw89_ne.symm hw9_ne10 hw9_ne11 hw8_ne10 hw8_ne11 hw1011_ne
        (fun h => hw89_nadj (G.symm.symm _ _ h)) hadj1011 h0_adj10 h0_adj11 h43 h45 hA43_NE.1 hA45_NE.1
    · exact hno_triple w₉ hw9_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
    · exact hno_triple w₉ hw9_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
    · exact hcontra_core w₉ w₈ w₁₁ w₁₀ hw9M hw8M hw11M hw10M
        hw89_ne.symm hw9_ne11 hw9_ne10 hw8_ne11 hw8_ne10 hw1011_ne.symm
        (fun h => hw89_nadj (G.symm.symm _ _ h)) (G.symm.symm _ _ hadj1011) h0_adj11 h0_adj10 h43 h45 hA43_NE.1 hA45_NE.1
    · exact hno_both89 w₁₁ hw11M hw8_ne11.symm hw9_ne11.symm
        ⟨(Finset.mem_filter.mp hA45_NE.1).2 w₈ (by rw [h45]; simp) w₁₁ (by rw [h45]; simp) hw8_ne11,
         (Finset.mem_filter.mp hA43_NE.1).2 w₉ (by rw [h43]; simp) w₁₁ (by rw [h43]; simp) hw9_ne11⟩
    · exact hno_triple w₉ hw9_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
    · exact hno_triple w₉ hw9_04 ⟨(Finset.mem_inter.mp (by rw [h43]; simp)).2, (Finset.mem_inter.mp (by rw [h45]; simp)).2⟩
  -- Step 5: Explicit 6-Coloring of G!
  -- R := M \ A(f 4) = N(f 4) ∩ M has card 4 and is triangle-free => 2-colorable!
  let R : Finset V := M \ A (f 4)
  have hR_card4 : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hM8, hA_card4 (f 4) (hf_mem 4)]
  have hR_adj4 : ∀ w ∈ R, G.Adj (f 4) w := by
    intro w hw
    have hwM : w ∈ M := (Finset.mem_sdiff.mp hw).1
    have hw_notA4 : w ∉ A (f 4) := (Finset.mem_sdiff.mp hw).2
    by_contra hno
    have hne : w ≠ f 4 := by rintro rfl; exact (Finset.mem_filter.mp hwM).2.2 ((SimpleGraph.mem_neighborFinset G v (f 4)).mp (hf_mem 4))
    exact hw_notA4 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne, hno⟩, hwM⟩)
  have hR_noK3 : ¬ HasClique (G.induce (R : Set V)) 3 := by
    rintro ⟨K, hKclq, hKcard⟩
    rcases Finset.card_eq_three.mp hKcard with ⟨a, b, c, hab, hac, hbc, hKeq⟩
    have haK : a ∈ K := by rw [hKeq]; simp
    have hbK : b ∈ K := by rw [hKeq]; simp
    have hcK : c ∈ K := by rw [hKeq]; simp
    exact absurd_clique4 hnoK4
      (hR_adj4 a.1 a.2) (hR_adj4 b.1 b.2) (hR_adj4 c.1 c.2)
      (hKclq haK hbK hab) (hKclq haK hcK hac) (hKclq hbK hcK hbc)
  have hR_2col : Nonempty ((G.induce (R : Set V)).Coloring (Fin 2)) :=
    triangle_free_le_4_two_colorable hR_noK3 (by rw [card_coe_set', hR_card4])
  rcases hR_2col with ⟨cR⟩
  -- Define the 6-coloring on all 17 vertices:
  -- 0: {f 0, w₈, w₉}
  -- 1: {f 4, w₁₀, w₁₁}
  -- 2: {v} ∪ {w ∈ R | cR w = 0}
  -- 3: {w ∈ R | cR w = 1}
  -- 4: {f 1, f 3, f 6}
  -- 5: {f 2, f 5, f 7}
  let col : V → Fin 6 := fun x =>
    if x = f 0 ∨ x = w₈ ∨ x = w₉ then 0
    else if x = f 4 ∨ x = w₁₀ ∨ x = w₁₁ then 1
    else if hxR : x ∈ R then if cR ⟨x, hxR⟩ = 0 then 2 else 3
    else if x = v then 2
    else if x = f 1 ∨ x = f 3 ∨ x = f 6 then 4
    else 5
  have hcol_def : ∀ x, col x =
      if x = f 0 ∨ x = w₈ ∨ x = w₉ then 0
      else if x = f 4 ∨ x = w₁₀ ∨ x = w₁₁ then 1
      else if hxR : x ∈ R then if cR ⟨x, hxR⟩ = 0 then 2 else 3
      else if x = v then 2
      else if x = f 1 ∨ x = f 3 ∨ x = f 6 then 4
      else 5 := fun _ => rfl
  -- Helper: classify every vertex x with col x = i
  have h0_indep : ∀ x y : V, (x = f 0 ∨ x = w₈ ∨ x = w₉) → (y = f 0 ∨ y = w₈ ∨ y = w₉) → ¬ G.Adj x y := by
    intro x y hx hy hadj
    have n08 : ¬ G.Adj (f 0) w₈ := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw8_04).1).1).2.2
    have n09 : ¬ G.Adj (f 0) w₉ := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw9_04).1).1).2.2
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact n08 hadj
    · exact n09 hadj
    · exact n08 (G.symm.symm _ _ hadj)
    · exact G.loopless.irrefl _ hadj
    · exact hw89_nadj hadj
    · exact n09 (G.symm.symm _ _ hadj)
    · exact hw89_nadj (G.symm.symm _ _ hadj)
    · exact G.loopless.irrefl _ hadj
  have h1_indep : ∀ x y : V, (x = f 4 ∨ x = w₁₀ ∨ x = w₁₁) → (y = f 4 ∨ y = w₁₀ ∨ y = w₁₁) → ¬ G.Adj x y := by
    intro x y hx hy hadj
    have n410 : ¬ G.Adj (f 4) w₁₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw10_A4).1).2.2
    have n411 : ¬ G.Adj (f 4) w₁₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw11_A4).1).2.2
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact n410 hadj
    · exact n411 hadj
    · exact n410 (G.symm.symm _ _ hadj)
    · exact G.loopless.irrefl _ hadj
    · exact hw1011_nadj hadj
    · exact n411 (G.symm.symm _ _ hadj)
    · exact hw1011_nadj (G.symm.symm _ _ hadj)
    · exact G.loopless.irrefl _ hadj
  have h4_indep : ∀ x y : V, (x = f 1 ∨ x = f 3 ∨ x = f 6) → (y = f 1 ∨ y = f 3 ∨ y = f 6) → ¬ G.Adj x y := by
    intro x y hx hy hadj
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      (have := (hf_adj _ _).mp hadj; revert this; decide)
  have h5_mem : ∀ x : V, col x = 5 → x = f 2 ∨ x = f 5 ∨ x = f 7 := by
    intro x hx5
    rw [hcol_def] at hx5
    by_cases h0 : x = f 0 ∨ x = w₈ ∨ x = w₉
    · simp only [h0, ↓reduceIte] at hx5; contradiction
    by_cases h1 : x = f 4 ∨ x = w₁₀ ∨ x = w₁₁
    · simp only [h0, h1, ↓reduceIte] at hx5; contradiction
    by_cases hR : x ∈ R
    · simp only [h0, h1, hR, ↓reduceIte, ↓reduceDIte] at hx5
      by_cases hc0 : cR ⟨x, hR⟩ = 0
      · simp only [hc0, ↓reduceIte] at hx5; contradiction
      · simp only [hc0, ↓reduceIte] at hx5; contradiction
    by_cases hv : x = v
    · simp only [h0, h1, hR, ↓reduceIte, ↓reduceDIte] at hx5
      simp only [hv, ↓reduceIte] at hx5; contradiction
    by_cases h4 : x = f 1 ∨ x = f 3 ∨ x = f 6
    · simp only [h0, h1, hR, hv, h4, ↓reduceIte, ↓reduceDIte] at hx5; contradiction
    -- Since x ≠ v and x ∉ M (as M = A(f 4) ∪ R = {w₈,w₉,w₁₀,w₁₁} ∪ R), x ∈ N!
    have hxN : x ∈ N := by
      by_contra hnN
      have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv,
        fun h => hnN ((SimpleGraph.mem_neighborFinset G v x).mpr h)⟩
      by_cases hxA4 : x ∈ A (f 4)
      · rw [hA4_eq] at hxA4; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA4
        rcases hxA4 with rfl | rfl | rfl | rfl
        · exact h0 (Or.inr (Or.inl rfl))
        · exact h0 (Or.inr (Or.inr rfl))
        · exact h1 (Or.inr (Or.inl rfl))
        · exact h1 (Or.inr (Or.inr rfl))
      · exact hR (Finset.mem_sdiff.mpr ⟨hxM, hxA4⟩)
    rcases hf_surj x hxN with ⟨i, rfl⟩
    fin_cases i
    · exact absurd (Or.inl rfl) h0
    · exact absurd (Or.inl rfl) h4
    · exact Or.inl rfl
    · exact absurd (Or.inr (Or.inl rfl)) h4
    · exact absurd (Or.inl rfl) h1
    · exact Or.inr (Or.inl rfl)
    · exact absurd (Or.inr (Or.inr rfl)) h4
    · exact Or.inr (Or.inr rfl)
  have h5_indep : ∀ x y : V, (x = f 2 ∨ x = f 5 ∨ x = f 7) → (y = f 2 ∨ y = f 5 ∨ y = f 7) → ¬ G.Adj x y := by
    intro x y hx hy hadj
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      (have := (hf_adj _ _).mp hadj; revert this; decide)
  -- Fast classification helper (avoids slow `split_ifs` on 6 nested `if`s!)
  have hcol_ne0 : ∀ z : V, ¬ (z = f 0 ∨ z = w₈ ∨ z = w₉) → col z ≠ 0 := by
    intro z h0 hcz; rw [hcol_def] at hcz; simp only [h0, ↓reduceIte] at hcz
    by_cases h1 : z = f 4 ∨ z = w₁₀ ∨ z = w₁₁; · simp only [h1, ↓reduceIte] at hcz; contradiction
    by_cases hR : z ∈ R
    · simp only [h1, hR, ↓reduceIte, ↓reduceDIte] at hcz
      by_cases hc : cR ⟨z, hR⟩ = 0 <;> simp only [hc, ↓reduceIte] at hcz <;> contradiction
    by_cases hv : z = v
    · simp only [h1, hR, ↓reduceIte, ↓reduceDIte] at hcz
      simp only [hv, ↓reduceIte] at hcz; contradiction
    by_cases h4 : z = f 1 ∨ z = f 3 ∨ z = f 6 <;> simp only [h1, hR, hv, h4, ↓reduceIte, ↓reduceDIte] at hcz <;> contradiction
  have hcol_ne1 : ∀ z : V, ¬ (z = f 4 ∨ z = w₁₀ ∨ z = w₁₁) → col z ≠ 1 := by
    intro z h1 hcz; rw [hcol_def] at hcz
    by_cases h0 : z = f 0 ∨ z = w₈ ∨ z = w₉; · simp only [h0, ↓reduceIte] at hcz; contradiction
    simp only [h0, h1, ↓reduceIte] at hcz
    by_cases hR : z ∈ R
    · simp only [hR, ↓reduceDIte] at hcz
      by_cases hc : cR ⟨z, hR⟩ = 0 <;> simp only [hc, ↓reduceIte] at hcz <;> contradiction
    by_cases hv : z = v
    · simp only [hR, ↓reduceDIte] at hcz
      simp only [hv, ↓reduceIte] at hcz; contradiction
    by_cases h4 : z = f 1 ∨ z = f 3 ∨ z = f 6 <;> simp only [hR, hv, h4, ↓reduceIte, ↓reduceDIte] at hcz <;> contradiction
  have h2_cls : ∀ z : V, col z = 2 → z = v ∨ ∃ hz : z ∈ R, cR ⟨z, hz⟩ = 0 := by
    intro z hcz; rw [hcol_def] at hcz
    by_cases h0 : z = f 0 ∨ z = w₈ ∨ z = w₉; · simp only [h0, ↓reduceIte] at hcz; contradiction
    by_cases h1 : z = f 4 ∨ z = w₁₀ ∨ z = w₁₁; · simp only [h0, h1, ↓reduceIte] at hcz; contradiction
    by_cases hR : z ∈ R
    · simp only [h0, h1, hR, ↓reduceIte, ↓reduceDIte] at hcz
      by_cases hc0 : cR ⟨z, hR⟩ = 0
      · exact Or.inr ⟨hR, hc0⟩
      · simp only [hc0, ↓reduceIte] at hcz; contradiction
    by_cases hv : z = v; · exact Or.inl hv
    by_cases h4 : z = f 1 ∨ z = f 3 ∨ z = f 6 <;> simp only [h0, h1, hR, hv, h4, ↓reduceIte, ↓reduceDIte] at hcz <;> contradiction
  have h3_cls : ∀ z : V, col z = 3 → ∃ hz : z ∈ R, cR ⟨z, hz⟩ ≠ 0 := by
    intro z hcz; rw [hcol_def] at hcz
    by_cases h0 : z = f 0 ∨ z = w₈ ∨ z = w₉; · simp only [h0, ↓reduceIte] at hcz; contradiction
    by_cases h1 : z = f 4 ∨ z = w₁₀ ∨ z = w₁₁; · simp only [h0, h1, ↓reduceIte] at hcz; contradiction
    by_cases hR : z ∈ R
    · simp only [h0, h1, hR, ↓reduceIte, ↓reduceDIte] at hcz
      by_cases hc0 : cR ⟨z, hR⟩ = 0
      · simp only [hc0, ↓reduceIte] at hcz; contradiction
      · exact ⟨hR, hc0⟩
    by_cases hv : z = v
    · simp only [h0, h1, hR, ↓reduceIte, ↓reduceDIte] at hcz
      simp only [hv, ↓reduceIte] at hcz; contradiction
    by_cases h4 : z = f 1 ∨ z = f 3 ∨ z = f 6 <;> simp only [h0, h1, hR, hv, h4, ↓reduceIte, ↓reduceDIte] at hcz <;> contradiction
  have h4_cls : ∀ z : V, col z = 4 → z = f 1 ∨ z = f 3 ∨ z = f 6 := by
    intro z hcz; by_contra h4; rw [hcol_def] at hcz
    by_cases h0 : z = f 0 ∨ z = w₈ ∨ z = w₉; · simp only [h0, ↓reduceIte] at hcz; contradiction
    by_cases h1 : z = f 4 ∨ z = w₁₀ ∨ z = w₁₁; · simp only [h0, h1, ↓reduceIte] at hcz; contradiction
    by_cases hR : z ∈ R
    · simp only [h0, h1, hR, ↓reduceIte, ↓reduceDIte] at hcz
      by_cases hc0 : cR ⟨z, hR⟩ = 0 <;> simp only [hc0, ↓reduceIte] at hcz <;> contradiction
    by_cases hv : z = v
    · simp only [h0, h1, hR, ↓reduceIte, ↓reduceDIte] at hcz
      simp only [hv, ↓reduceIte] at hcz; contradiction
    simp only [h0, h1, hR, hv, h4, ↓reduceIte, ↓reduceDIte] at hcz; contradiction
  refine ⟨mkColoring col ?_⟩
  intro x y hadj heq
  have hcval : ∃ k : Fin 6, col x = k ∧ col y = k := ⟨col x, rfl, heq.symm⟩
  rcases hcval with ⟨k, hcx, hcy⟩
  fin_cases k
  · exact h0_indep x y (by_contra fun h => hcol_ne0 x h hcx) (by_contra fun h => hcol_ne0 y h hcy) hadj
  · exact h1_indep x y (by_contra fun h => hcol_ne1 x h hcx) (by_contra fun h => hcol_ne1 y h hcy) hadj
  · rcases h2_cls x hcx with rfl | ⟨hxR, hcx0⟩ <;> rcases h2_cls y hcy with rfl | ⟨hyR, hcy0⟩
    · exact G.loopless.irrefl _ hadj
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyR).1).2.2 hadj
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR).1).2.2 (G.symm.symm _ _ hadj)
    · exact cR.valid (v := ⟨x, hxR⟩) (w := ⟨y, hyR⟩) hadj (hcx0.trans hcy0.symm)
  · rcases h3_cls x hcx with ⟨hxR, hcxne⟩
    rcases h3_cls y hcy with ⟨hyR, hcyne⟩
    have hcx1 : cR ⟨x, hxR⟩ = 1 := by
      generalize hc : cR ⟨x, hxR⟩ = c0 at hcxne ⊢
      fin_cases c0
      · exact absurd rfl hcxne
      · rfl
    have hcy1 : cR ⟨y, hyR⟩ = 1 := by
      generalize hc : cR ⟨y, hyR⟩ = c0 at hcyne ⊢
      fin_cases c0
      · exact absurd rfl hcyne
      · rfl
    exact cR.valid (v := ⟨x, hxR⟩) (w := ⟨y, hyR⟩) hadj (hcx1.trans hcy1.symm)
  · exact h4_indep x y (h4_cls x hcx) (h4_cls y hcy) hadj
  · exact h5_indep x y (h5_mem x hcx) (h5_mem y hcy) hadj

/-- **Unified Milestone (`tihany_4_4_alpha_le_3_except_16`):**
Every finite graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 6`, `χ(G) ≥ 7`, and `|V| ≠ 16` is `(4, 4)`-splittable!
(Only a single finite order `|V| = 16`, `K₄`-free, remains!) -/
theorem tihany_4_4_alpha_le_3_except_16 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7)
    (hchi7 : ¬ Nonempty (G.Coloring (Fin 6)))
    (hne16 : Fintype.card V ≠ 16) :
    IsSplittable G 4 4 := by
  by_cases h17 : Fintype.card V = 17
  · by_cases hK4 : HasClique G 4
    · exact tihany_4_4_of_has_K4_and_alpha_le_3 hα (by omega) hK4
    · exact absurd (k4_free_17_six_colorable hα hK4 h17) hchi7
  · exact tihany_4_4_alpha_le_3_except_16_17 hα hnoK7 hchi7 (by omega)

end Color17

end TihanySeventeen

#print axioms TihanySeventeen.k4_free_17_six_colorable
#print axioms TihanySeventeen.tihany_4_4_alpha_le_3_except_16


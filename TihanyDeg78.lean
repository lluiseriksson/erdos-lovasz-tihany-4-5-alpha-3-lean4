import TihanyTen


/-!
# TihanySixteen: Complete Unconditional Proof of Erdős–Lovász–Tihany `(4, 4)` for `α(G) ≤ 3`

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

Closes the **final** remaining finite order `|V| = 16` via a pure Erdős Book proof of
`k4_free_10_alpha_le_3_four_colorable` (degree cases `Δ ∈ {4, 5, 6, 7, 8}`), which immediately
implies `k4_free_13_alpha_le_3_five_colorable` and `k4_free_16_alpha_le_3_six_colorable`
(5 lines each via `ramsey_4_3`).

Combined with `TihanySeventeen.tihany_4_4_alpha_le_3_except_16`, this establishes the
**100% unconditional open theorem `tihany_4_4_of_alpha_le_3`:**
> Every finite simple graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 6`, and `χ(G) ≥ 7` is `(4, 4)`-splittable
> (ZERO forbidden-hole assumptions, ZERO order exceptions, ZERO `sorry`, ZERO `native_decide`,
> strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace TihanyDeg78

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyNineAndFifteen
open TihanyJoinSplit TihanySmall TihanyThirteen TihanyTen

/-! ### Decidable `Fin 5` Lemmas for `C₅` (Outside `Classical`) -/

section C5FinLemmas

lemma c5_rot_iff (k i j : Fin 5) : c5Adj (k + i) (k + j) ↔ c5Adj i j := by
  revert k i j; decide

lemma c5_no_I3 (a b c : Fin 5) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (n1 : ¬ c5Adj a b) (n2 : ¬ c5Adj a c) (n3 : ¬ c5Adj b c) : False := by
  revert a b c h1 h2 h3 n1 n2 n3; decide

lemma c5_adj_pair_leaves_q_nbrs (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (eadj : c5Adj a b)
    (hother : ∀ x y : Fin 5, x ≠ a → x ≠ b → x ≠ c → y ≠ a → y ≠ b → y ≠ c → ¬ c5Adj x y) :
    (c + 1 ≠ a ∧ c + 1 ≠ b ∧ c + 1 ≠ c) ∧ (c + 4 ≠ a ∧ c + 4 ≠ b ∧ c + 4 ≠ c) := by
  have hcases : (b = a + 1 ∧ (c = a + 2 ∨ c = a + 3 ∨ c = a + 4)) ∨
      (b = a + 4 ∧ (c = a + 1 ∨ c = a + 2 ∨ c = a + 3)) := by
    revert a b c hab hac hbc eadj; decide
  rcases hcases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · exfalso; exact hother (a + 3) (a + 4) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
  · clear hother hab hac hbc eadj; revert a; decide
  · exfalso; exact hother (a + 2) (a + 3) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
  · exfalso; exact hother (a + 2) (a + 3) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
  · clear hother hab hac hbc eadj; revert a; decide
  · exfalso; exact hother (a + 1) (a + 2) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)
      (by clear hother hab hac hbc eadj; revert a; decide) (by clear hother hab hac hbc eadj; revert a; decide)

lemma c5_adj_succ1 (i : Fin 5) : c5Adj i (i + 1) := by revert i; decide
lemma c5_adj_succ4 (i : Fin 5) : c5Adj i (i + 4) := by revert i; decide
lemma c5_adj_3_4 (i : Fin 5) : c5Adj (i + 3) (i + 4) := by revert i; decide
lemma c5_succ1_ne_succ4 (i : Fin 5) : i + 1 ≠ i + 4 := by revert i; decide
lemma c5_nadj_add2 (i : Fin 5) : ¬ c5Adj i (i + 2) := by revert i; decide
lemma c5_nadj_add2_rev (i : Fin 5) : ¬ c5Adj (i + 2) i := by revert i; decide
lemma c5_nadj_1_3 (i : Fin 5) : ¬ c5Adj (i + 1) (i + 3) := by revert i; decide
lemma c5_nadj_3_1 (i : Fin 5) : ¬ c5Adj (i + 3) (i + 1) := by revert i; decide
lemma c5_nadj_2_4 (i : Fin 5) : ¬ c5Adj (i + 2) (i + 4) := by revert i; decide
lemma c5_nadj_4_2 (i : Fin 5) : ¬ c5Adj (i + 4) (i + 2) := by revert i; decide

lemma c5_rem_24 (i j : Fin 5) (h0 : j ≠ i) (h1 : j ≠ i + 1) (h3 : j ≠ i + 3) :
    j = i + 2 ∨ j = i + 4 := by revert i j h0 h1 h3; decide

lemma c5_add_ne_self (i : Fin 5) :
    i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 3 ≠ i ∧ i + 4 ≠ i ∧
    i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 1 ≠ i + 4 ∧
    i + 2 ≠ i + 3 ∧ i + 2 ≠ i + 4 ∧ i + 3 ≠ i + 4 := by revert i; decide

lemma c5_rem_of_i_i1_i3 (i a b : Fin 5)
    (ha1 : a ≠ i) (ha2 : a ≠ i + 1) (ha3 : a ≠ i + 3)
    (hb1 : b ≠ i) (hb2 : b ≠ i + 1) (hb3 : b ≠ i + 3) : ¬ c5Adj a b := by
  revert i a b ha1 ha2 ha3 hb1 hb2 hb3; decide

lemma c5_pick_i0_pair (i₁ i₂ : Fin 5) (hne : i₁ ≠ i₂) :
    ∃ i₀ j₁ j₂ : Fin 5, (i₀ = i₁ ∨ i₀ = i₂) ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
      j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ ∧ ¬ c5Adj j₁ j₂ ∧
      (∀ a b : Fin 5, a ≠ i₀ → a ≠ j₁ → a ≠ j₂ → b ≠ i₀ → b ≠ j₁ → b ≠ j₂ → ¬ c5Adj a b) := by
  have hdiff : i₂ = i₁ + 1 ∨ i₂ = i₁ + 2 ∨ i₂ = i₁ + 3 ∨ i₂ = i₁ + 4 := by
    revert i₁ i₂ hne; decide
  rcases hdiff with rfl | rfl | rfl | rfl
  · refine ⟨i₁, i₁ + 2, i₁ + 4, Or.inl rfl, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, ?_⟩
    intro a b h1 h2 h3 h4 h5 h6; revert i₁ a b h1 h2 h3 h4 h5 h6; decide
  · refine ⟨i₁, i₁ + 1, i₁ + 3, Or.inl rfl, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, ?_⟩
    intro a b h1 h2 h3 h4 h5 h6; revert i₁ a b h1 h2 h3 h4 h5 h6; decide
  · refine ⟨i₁ + 3, i₁ + 4, i₁ + 1, Or.inr rfl, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, ?_⟩
    intro a b h1 h2 h3 h4 h5 h6; revert i₁ a b h1 h2 h3 h4 h5 h6; decide
  · refine ⟨i₁ + 4, i₁ + 1, i₁ + 3, Or.inr rfl, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, by revert i₁; decide, by revert i₁; decide,
      by revert i₁; decide, by revert i₁; decide, ?_⟩
    intro a b h1 h2 h3 h4 h5 h6; revert i₁ a b h1 h2 h3 h4 h5 h6; decide

lemma c5_arith_aux (i : Fin 5) :
    i + 2 + 2 = i + 4 ∧ i = (i + 2) + 3 ∧ i + 1 = (i + 2) + 4 ∧
    i + 3 + 2 = i ∧ i + 1 = (i + 3) + 3 ∧ i + 2 = (i + 3) + 4 ∧
    i + 2 = (i + 1) + 1 := by revert i; decide

lemma c5_rem_of_a_a2_b (a b p q : Fin 5) (hb : b = a + 3 ∨ b = a + 4)
    (hp1 : p ≠ a) (hp2 : p ≠ a + 2) (hp3 : p ≠ b)
    (hq1 : q ≠ a) (hq2 : q ≠ a + 2) (hq3 : q ≠ b) : ¬ c5Adj p q := by
  revert a b p q hb hp1 hp2 hp3 hq1 hq2 hq3; decide

lemma c5_card_sum5 (S : Finset (Fin 5)) :
    S.card = (if (0 : Fin 5) ∈ S then 1 else 0) + (if (1 : Fin 5) ∈ S then 1 else 0) +
      (if (2 : Fin 5) ∈ S then 1 else 0) + (if (3 : Fin 5) ∈ S then 1 else 0) +
      (if (4 : Fin 5) ∈ S then 1 else 0) := by
  have h1 : S = Finset.univ.filter (· ∈ S) := by ext x; simp
  conv_lhs => rw [h1, Finset.card_filter, Fin.sum_univ_five]

lemma c5_miss_nonadj_of_le2 (S : Finset (Fin 5)) (hS : S.card ≤ 2) :
    ∃ i : Fin 5, i ∉ S ∧ i + 2 ∉ S := by
  have hsum := c5_card_sum5 S
  by_cases b0 : (0 : Fin 5) ∈ S <;> by_cases b1 : (1 : Fin 5) ∈ S <;>
    by_cases b2 : (2 : Fin 5) ∈ S <;> by_cases b3 : (3 : Fin 5) ∈ S <;>
    by_cases b4 : (4 : Fin 5) ∈ S <;> simp only [b0, b1, b2, b3, b4, ↓reduceIte] at hsum
  all_goals first
    | omega
    | exact ⟨0, b0, b2⟩ | exact ⟨1, b1, b3⟩ | exact ⟨2, b2, b4⟩
    | exact ⟨3, b3, b0⟩ | exact ⟨4, b4, b1⟩

lemma c5_consec3_of_le3 (T : Finset (Fin 5)) (hT : T.card ≤ 3)
    (hno : ∀ i : Fin 5, i ∈ T ∨ i + 2 ∈ T) :
    ∃ i : Fin 5, i ∈ T ∧ i + 1 ∈ T ∧ i + 2 ∈ T ∧ i + 3 ∉ T ∧ i + 4 ∉ T := by
  have hsum := c5_card_sum5 T
  have h0 : (0 : Fin 5) ∈ T ∨ (2 : Fin 5) ∈ T := hno 0
  have h1 : (1 : Fin 5) ∈ T ∨ (3 : Fin 5) ∈ T := hno 1
  have h2 : (2 : Fin 5) ∈ T ∨ (4 : Fin 5) ∈ T := hno 2
  have h3 : (3 : Fin 5) ∈ T ∨ (0 : Fin 5) ∈ T := hno 3
  have h4 : (4 : Fin 5) ∈ T ∨ (1 : Fin 5) ∈ T := hno 4
  by_cases b0 : (0 : Fin 5) ∈ T <;> by_cases b1 : (1 : Fin 5) ∈ T <;>
    by_cases b2 : (2 : Fin 5) ∈ T <;> by_cases b3 : (3 : Fin 5) ∈ T <;>
    by_cases b4 : (4 : Fin 5) ∈ T <;> simp only [b0, b1, b2, b3, b4, ↓reduceIte] at hsum
  all_goals first
    | omega
    | exact (h0.elim b0 b2).elim | exact (h1.elim b1 b3).elim
    | exact (h2.elim b2 b4).elim | exact (h3.elim b3 b0).elim
    | exact (h4.elim b4 b1).elim
    | exact ⟨0, b0, b1, b2, b3, b4⟩ | exact ⟨1, b1, b2, b3, b4, b0⟩
    | exact ⟨2, b2, b3, b4, b0, b1⟩ | exact ⟨3, b3, b4, b0, b1, b2⟩
    | exact ⟨4, b4, b0, b1, b2, b3⟩

lemma c5_no_shared_edge_hits_34 (a b : Fin 5)
    (h1 : ¬ ((a = b ∨ a = b + 1 ∨ a = b + 2) ∧ (a + 1 = b ∨ a + 1 = b + 1 ∨ a + 1 = b + 2)))
    (h2 : ¬ ((a + 1 = b ∨ a + 1 = b + 1 ∨ a + 1 = b + 2) ∧ (a + 2 = b ∨ a + 2 = b + 1 ∨ a + 2 = b + 2))) :
    (a + 3 = b ∨ a + 3 = b + 1 ∨ a + 3 = b + 2) ∧ (a + 4 = b ∨ a + 4 = b + 1 ∨ a + 4 = b + 2) := by
  revert a b h1 h2; decide

end C5FinLemmas

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_coe_set' {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card ↥(S : Set α) = S.card := by simp

lemma no_triangle_of_no_k4_neighbor {G : SimpleGraph V} {v : V} (hnoK4 : ¬ HasClique G 4) :
    ¬ HasClique (G.induce ((G.neighborFinset v : Finset V) : Set V)) 3 := by
  rintro ⟨T, hT, hT3⟩
  rcases Finset.card_eq_three.mp hT3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact hnoK4 (hasClique4_of_quad
    ((SimpleGraph.mem_neighborFinset G v a.1).mp a.2)
    ((SimpleGraph.mem_neighborFinset G v b.1).mp b.2)
    ((SimpleGraph.mem_neighborFinset G v c.1).mp c.2)
    (hT (by simp) (by simp) hab) (hT (by simp) (by simp) hac) (hT (by simp) (by simp) hbc))

omit [Fintype V] in
lemma absurd_indep4 {G : SimpleGraph V} (hα : AlphaLe G 3) {a b c d : V}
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

/-- Helper: color `G` with `c + 1` colors by putting an independent set `I` in color `c` and
coloring `V \ I` with `Fin c`. -/
lemma colorable_succ_of_indep_sdiff {G : SimpleGraph V} {I : Finset V} {c : ℕ}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hrest : Nonempty ((G.induce ((Finset.univ \ I : Finset V) : Set V)).Coloring (Fin c))) :
    Nonempty (G.Coloring (Fin (c + 1))) := by
  rcases hrest with ⟨f⟩
  refine ⟨mkColoring (fun u =>
    if hu : u ∈ I then ⟨c, Nat.lt_succ_self c⟩
    else ⟨(f ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).1,
      Nat.lt_succ_of_lt (f ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).2⟩) ?_⟩
  intro x y hadj heq
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
  · exact hI x hx y hy hadj
  · simp only [hx, hy, ↓reduceDIte] at heq
    have := Fin.mk.inj heq
    have := (f ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2
    omega
  · simp only [hx, hy, ↓reduceDIte] at heq
    have := Fin.mk.inj heq
    have := (f ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2
    omega
  · simp only [hx, hy, ↓reduceDIte] at heq
    exact f.valid (v := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
      (w := ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩) hadj (Fin.ext (Fin.mk.inj heq))

omit [Fintype V] in
/-- Helper: rotate a `C₅` embedding `f : Fin 5 → S` so that a given element `z ∈ S` becomes `f 0`. -/
lemma c5_rotate_to_zero {G : SimpleGraph V} {S : Finset V} (hS5 : S.card = 5)
    {f : Fin 5 → S} (hf_inj : Function.Injective f)
    (hf_adj : ∀ i j : Fin 5, G.Adj (f i).1 (f j).1 ↔ c5Adj i j)
    {z : V} (hzS : z ∈ S) :
    ∃ g : Fin 5 → V, Function.Injective g ∧ (∀ i, g i ∈ S) ∧ (∀ u ∈ S, ∃ i, g i = u) ∧
      g 0 = z ∧ ∀ i j : Fin 5, G.Adj (g i) (g j) ↔ c5Adj i j := by
  have hsurj : ∀ u ∈ S, ∃ i : Fin 5, (f i).1 = u := by
    have himg : (Finset.univ : Finset (Fin 5)).image (fun i => (f i).1) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact (f i).2
      · rw [Finset.card_image_of_injective _ (fun i j h => hf_inj (Subtype.ext h)),
          Finset.card_univ, Fintype.card_fin, hS5]
    intro u hu
    rw [← himg] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  rcases hsurj z hzS with ⟨k, hk⟩
  let g : Fin 5 → V := fun i => (f (k + i)).1
  have hg_inj : Function.Injective g := fun i j hij => add_left_cancel (hf_inj (Subtype.ext hij))
  refine ⟨g, hg_inj, fun i => (f (k + i)).2, ?_, by simpa [g] using hk, ?_⟩
  · intro u hu; rcases hsurj u hu with ⟨j, hj⟩; exact ⟨j - k, by simpa [g] using hj⟩
  · intro i j; rw [hf_adj (k + i) (k + j)]; exact c5_rot_iff k i j

/-! ### Helper Lemma 6: `T(7, K₃-free) + u(deg ≤ 4)` with `α(G) ≤ 3` is `3`-Colorable -/

lemma triangle_free_7_plus_one_deg4_three_col {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hcard : Fintype.card V = 8) {u : V}
    (hnoK3 : ¬ HasClique (G.induce ((Finset.univ.erase u : Finset V) : Set V)) 3)
    (hdeg4 : G.degree u ≤ 4) :
    Nonempty (G.Coloring (Fin 3)) := by
  let T : Finset V := Finset.univ.erase u
  have hnoK3_T : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    intro a ha b hb c hc ⟨hab, hac, hbc⟩
    exact hnoK3 (hasClique3_of_triple (G := G.induce (T : Set V))
      (show (G.induce (T : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      (show (G.induce (T : Set V)).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac)
      (show (G.induce (T : Set V)).Adj ⟨b, hb⟩ ⟨c, hc⟩ from hbc))
  by_cases hle2 : G.degree u ≤ 2
  · apply colorable_of_deg_lt (v := u) (by omega)
    apply triangle_free_le_7_three_colorable hnoK3
    rw [card_coe_set', Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
  let N : Finset V := G.neighborFinset u
  let M : Finset V := nonNeighborFinset G u
  have hN_sub_T : N ⊆ T := fun x hx =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u x).mp hx)).symm, Finset.mem_univ x⟩
  have hM_sub_T : M ⊆ T := fun x hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
  have hNM_disj : Disjoint N M := by
    rw [Finset.disjoint_left]; intro x hxN hxM
    exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G u x).mp hxN)
  have hNM_un : N ∪ M = T := by
    ext x; simp only [Finset.mem_union, N, M, T, SimpleGraph.mem_neighborFinset,
      nonNeighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (G.ne_of_adj h).symm
      · exact hne
    · intro hne
      by_cases h : G.Adj u x
      · exact Or.inl h
      · exact Or.inr ⟨hne, h⟩
  have hNM_sum : N.card + M.card = 7 := by
    have hc := congrArg Finset.card hNM_un
    rw [Finset.card_union_of_disjoint hNM_disj, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hcard] at hc; exact hc
  by_cases hdeg_eq4 : N.card = 4
  · -- Case deg(u) = 4, |M| = 3. Since M ⊆ T is triangle-free, M has a non-edge x ≁ y; let M = {x, y, z}.
    have hM3 : M.card = 3 := by omega
    rcases Finset.card_eq_three.mp hM3 with ⟨m1, m2, m3, h12, h13, h23, hMeq⟩
    have hm1M : m1 ∈ M := by rw [hMeq]; simp
    have hm2M : m2 ∈ M := by rw [hMeq]; simp
    have hm3M : m3 ∈ M := by rw [hMeq]; simp
    have hnon_M : ∃ x y z : V, x ∈ M ∧ y ∈ M ∧ z ∈ M ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        M = {x, y, z} ∧ ¬ G.Adj x y := by
      by_cases e12 : G.Adj m1 m2
      · by_cases e13 : G.Adj m1 m3
        · have n23 : ¬ G.Adj m2 m3 := fun h => hnoK3_T m1 (hM_sub_T hm1M) m2 (hM_sub_T hm2M) m3 (hM_sub_T hm3M) ⟨e12, e13, h⟩
          exact ⟨m2, m3, m1, hm2M, hm3M, hm1M, h23, h12.symm, h13.symm, by rw [hMeq]; ext w; simp; tauto, n23⟩
        · exact ⟨m1, m3, m2, hm1M, hm3M, hm2M, h13, h12, h23.symm, by rw [hMeq]; ext w; simp; tauto, e13⟩
      · exact ⟨m1, m2, m3, hm1M, hm2M, hm3M, h12, h13, h23, hMeq, e12⟩
    rcases hnon_M with ⟨x, y, z, hxM, hyM, hzM, hxy, hxz, hyz, hMeq', hnxy⟩
    -- Look at S := insert z N (size 5, subset of T, triangle-free!)
    let S : Finset V := insert z N
    have hz_notN : z ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hzM
    have hS5 : S.card = 5 := by rw [Finset.card_insert_of_notMem hz_notN, hdeg_eq4]
    have hS_sub_T : S ⊆ T := Finset.insert_subset (hM_sub_T hzM) hN_sub_T
    have hS_noK3 : ¬ HasClique (G.induce (S : Set V)) 3 := by
      rintro ⟨K, hKclq, hK3⟩
      rcases Finset.card_eq_three.mp hK3 with ⟨a, b, c, hab, hac, hbc, hKeq⟩
      exact hnoK3_T a.1 (hS_sub_T a.2) b.1 (hS_sub_T b.2) c.1 (hS_sub_T c.2)
        ⟨hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hab,
         hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hac,
         hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hbc⟩
    rcases triangle_free_5_two_col_or_c5 hS_noK3 (by rw [card_coe_set', hS5]) with hS2 | ⟨fS, hfS_inj, hfS_adj⟩
    · rcases hS2 with ⟨cS⟩
      -- S is 2-colorable => put {u, x, y} in color 2!
      have hI_ind : ∀ a ∈ ({u, x, y} : Finset V), ∀ b ∈ ({u, x, y} : Finset V), ¬ G.Adj a b := by
        intro a ha b hb hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact (Finset.mem_filter.mp hxM).2.2 hadj
        · exact (Finset.mem_filter.mp hyM).2.2 hadj
        · exact (Finset.mem_filter.mp hxM).2.2 (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
        · exact hnxy hadj
        · exact (Finset.mem_filter.mp hyM).2.2 (G.symm.symm _ _ hadj)
        · exact hnxy (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
      apply colorable_succ_of_indep_sdiff (I := {u, x, y}) hI_ind
      have hrest_eq : Finset.univ \ ({u, x, y} : Finset V) = S := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or, S]
        constructor
        · rintro ⟨hwu, hwx, hwy⟩
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
          rw [← hNM_un, Finset.mem_union] at hwT
          rcases hwT with hwN | hwM
          · exact Or.inr hwN
          · rw [hMeq'] at hwM; simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with rfl | rfl | rfl
            · exact absurd rfl hwx
            · exact absurd rfl hwy
            · exact Or.inl rfl
        · rintro (rfl | hwN)
          · exact ⟨(Finset.mem_filter.mp hzM).2.1, hxz.symm, hyz.symm⟩
          · refine ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u w).mp hwN)).symm, ?_, ?_⟩
            · rintro rfl; exact Finset.disjoint_left.mp hNM_disj hwN hxM
            · rintro rfl; exact Finset.disjoint_left.mp hNM_disj hwN hyM
      rw [hrest_eq]; exact ⟨cS⟩
    · -- S is C₅! Rotate so g 0 = z!
      rcases c5_rotate_to_zero hS5 hfS_inj hfS_adj (Finset.mem_insert_self z N) with
        ⟨g, hg_inj, hg_mem, hg_surj, hg0, hg_adj⟩
      -- Note: ¬ (z ≁ x ∧ z ≁ y) else {u, x, y, z} is I₄!
      have hnot_both_nadj : G.Adj z x ∨ G.Adj z y := by
        by_contra hno; push Not at hno
        exact absurd_indep4 hα
          (Finset.mem_filter.mp hxM).2.1.symm (Finset.mem_filter.mp hyM).2.1.symm
          (Finset.mem_filter.mp hzM).2.1.symm hxy hxz hyz
          (Finset.mem_filter.mp hxM).2.2 (Finset.mem_filter.mp hyM).2.2
          (Finset.mem_filter.mp hzM).2.2 hnxy (fun h => hno.1 (G.symm.symm _ _ h))
          (fun h => hno.2 (G.symm.symm _ _ h))
      -- Every vertex w ∈ {x, y} fits in Color 0 (if w ≁ z), or Color 1 ({g 1, g 3}) if w ≁ g 3, else Color 2 ({g 2, g 4})!
      have hw_fit : ∀ w ∈ ({x, y} : Finset V), G.Adj z w →
          ¬ G.Adj w (g 1) ∧ ¬ G.Adj w (g 4) ∧ (¬ G.Adj w (g 3) ∨ ¬ G.Adj w (g 2)) := by
        intro w hw ezw
        have hwT : w ∈ T := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact hM_sub_T hxM; exact hM_sub_T hyM
        have ez1 : G.Adj z (g 1) := hg0 ▸ (hg_adj 0 1).mpr (by decide)
        have ez4 : G.Adj z (g 4) := hg0 ▸ (hg_adj 0 4).mpr (by decide)
        have e23 : G.Adj (g 2) (g 3) := (hg_adj 2 3).mpr (by decide)
        refine ⟨fun h => hnoK3_T z (hM_sub_T hzM) w hwT (g 1) (hS_sub_T (hg_mem 1)) ⟨ezw, ez1, h⟩,
                fun h => hnoK3_T z (hM_sub_T hzM) w hwT (g 4) (hS_sub_T (hg_mem 4)) ⟨ezw, ez4, h⟩, ?_⟩
        by_contra hno; push Not at hno
        exact hnoK3_T w hwT (g 2) (hS_sub_T (hg_mem 2)) (g 3) (hS_sub_T (hg_mem 3)) ⟨hno.2, hno.1, e23⟩
      let col : V → Fin 3 := fun w =>
        if w = u ∨ w = z then 0
        else if w = x ∨ w = y then
          if ¬ G.Adj z w then 0
          else if ¬ G.Adj w (g 3) then 1
          else 2
        else if w = g 1 ∨ w = g 3 then 1
        else 2
      have hcol_def : ∀ w, col w =
          if w = u ∨ w = z then 0
          else if w = x ∨ w = y then
            if ¬ G.Adj z w then 0
            else if ¬ G.Adj w (g 3) then 1
            else 2
          else if w = g 1 ∨ w = g 3 then 1
          else 2 := fun _ => rfl
      have hcov : ∀ w : V, w = u ∨ w = z ∨ w = x ∨ w = y ∨ w = g 1 ∨ w = g 2 ∨ w = g 3 ∨ w = g 4 := by
        intro w
        by_cases hwu : w = u; · exact Or.inl hwu
        have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
        rw [← hNM_un, Finset.mem_union] at hwT
        rcases hwT with hwN | hwM
        · rcases hg_surj w (Finset.mem_insert_of_mem hwN) with ⟨i, hi⟩
          fin_cases i
          · exact Or.inr (Or.inl (hi.symm.trans hg0))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi.symm))))))
        · rw [hMeq'] at hwM; simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inl rfl)
      have hx_ne_g : ∀ i : Fin 5, x ≠ g i := by
        intro i heq
        have h1 : x ∈ S := heq ▸ hg_mem i
        rcases Finset.mem_insert.mp h1 with h | h
        · exact hxz h
        · exact Finset.disjoint_left.mp hNM_disj h hxM
      have hy_ne_g : ∀ i : Fin 5, y ≠ g i := by
        intro i heq
        have h1 : y ∈ S := heq ▸ hg_mem i
        rcases Finset.mem_insert.mp h1 with h | h
        · exact hyz h
        · exact Finset.disjoint_left.mp hNM_disj h hyM
      have hu_ne_g : ∀ i : Fin 5, u ≠ g i := fun i heq => (Finset.mem_erase.mp (hS_sub_T (heq ▸ hg_mem i))).1 rfl
      refine ⟨mkColoring col ?_⟩
      intro a b hab heq
      have hc : ∃ k : Fin 3, col a = k ∧ col b = k := ⟨col a, rfl, heq.symm⟩
      rcases hc with ⟨k, hca, hcb⟩
      fin_cases k
      · -- Color 0: {u, z} ∪ {w ∈ {x, y} | ¬ G.Adj z w} (at most 1 of x, y!)
        have h0 : ∀ w : V, col w = 0 → w = u ∨ w = z ∨ ((w = x ∨ w = y) ∧ ¬ G.Adj z w) := by
          intro w hcw; rw [hcol_def] at hcw
          by_cases h1 : w = u ∨ w = z
          · rcases h1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          by_cases h2 : w = x ∨ w = y
          · simp only [h1, h2, ↓reduceIte] at hcw
            by_cases hzw : ¬ G.Adj z w
            · exact Or.inr (Or.inr ⟨h2, hzw⟩)
            · simp only [hzw, ↓reduceIte] at hcw; split_ifs at hcw <;> contradiction
          · simp only [h1, h2, ↓reduceIte] at hcw; split_ifs at hcw <;> contradiction
        rcases h0 a hca with rfl | rfl | ⟨ha_xy, hnaz⟩ <;> rcases h0 b hcb with rfl | rfl | ⟨hb_xy, hnbz⟩
        · exact G.loopless.irrefl _ hab
        · exact (Finset.mem_filter.mp hzM).2.2 hab
        · rcases hb_xy with rfl | rfl; exact (Finset.mem_filter.mp hxM).2.2 hab; exact (Finset.mem_filter.mp hyM).2.2 hab
        · exact (Finset.mem_filter.mp hzM).2.2 (G.symm.symm _ _ hab)
        · exact G.loopless.irrefl _ hab
        · exact hnbz hab
        · rcases ha_xy with rfl | rfl; exact (Finset.mem_filter.mp hxM).2.2 (G.symm.symm _ _ hab); exact (Finset.mem_filter.mp hyM).2.2 (G.symm.symm _ _ hab)
        · exact hnaz (G.symm.symm _ _ hab)
        · rcases ha_xy with rfl | rfl <;> rcases hb_xy with rfl | rfl
          · exact G.loopless.irrefl _ hab
          · exact hnxy hab
          · exact hnxy (G.symm.symm _ _ hab)
          · exact G.loopless.irrefl _ hab
      · -- Color 1: {g 1, g 3} ∪ {w ∈ {x, y} | G.Adj z w ∧ ¬ G.Adj w (g 3)}
        have h1 : ∀ w : V, col w = 1 → w = g 1 ∨ w = g 3 ∨ ((w = x ∨ w = y) ∧ G.Adj z w ∧ ¬ G.Adj w (g 3)) := by
          intro w hcw; rw [hcol_def] at hcw
          by_cases h0 : w = u ∨ w = z; · simp [h0] at hcw
          by_cases hxy' : w = x ∨ w = y
          · simp only [h0, hxy', ↓reduceIte] at hcw
            by_cases hzw : ¬ G.Adj z w; · simp [hzw] at hcw
            by_cases hw3 : ¬ G.Adj w (g 3)
            · exact Or.inr (Or.inr ⟨hxy', not_not.mp hzw, hw3⟩)
            · simp [hzw, hw3] at hcw
          · simp only [h0, hxy', ↓reduceIte] at hcw
            by_cases h13 : w = g 1 ∨ w = g 3
            · rcases h13 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
            · simp [h13] at hcw
        rcases h1 a hca with rfl | rfl | ⟨ha_xy, haz, hna3⟩ <;> rcases h1 b hcb with rfl | rfl | ⟨hb_xy, hbz, hnb3⟩
        · exact G.loopless.irrefl _ hab
        · exact (by decide : ¬ c5Adj 1 3) ((hg_adj 1 3).mp hab)
        · exact (hw_fit b (by simp [hb_xy]) hbz).1 (G.symm.symm _ _ hab)
        · exact (by decide : ¬ c5Adj 3 1) ((hg_adj 3 1).mp hab)
        · exact G.loopless.irrefl _ hab
        · exact hnb3 (G.symm.symm _ _ hab)
        · exact (hw_fit a (by simp [ha_xy]) haz).1 hab
        · exact hna3 hab
        · rcases ha_xy with rfl | rfl <;> rcases hb_xy with rfl | rfl
          · exact G.loopless.irrefl _ hab
          · exact hnxy hab
          · exact hnxy (G.symm.symm _ _ hab)
          · exact G.loopless.irrefl _ hab
      · -- Color 2: {g 2, g 4} ∪ {w ∈ {x, y} | G.Adj z w ∧ G.Adj w (g 3)}
        have h2 : ∀ w : V, col w = 2 → w = g 2 ∨ w = g 4 ∨ ((w = x ∨ w = y) ∧ G.Adj z w ∧ G.Adj w (g 3)) := by
          intro w hcw; rw [hcol_def] at hcw
          by_cases h0 : w = u ∨ w = z; · simp [h0] at hcw
          by_cases hxy' : w = x ∨ w = y
          · simp only [h0, hxy', ↓reduceIte] at hcw
            by_cases hzw : ¬ G.Adj z w; · simp [hzw] at hcw
            by_cases hw3 : ¬ G.Adj w (g 3); · simp [hzw, hw3] at hcw
            exact Or.inr (Or.inr ⟨hxy', not_not.mp hzw, not_not.mp hw3⟩)
          · simp only [h0, hxy', ↓reduceIte] at hcw
            by_cases h13 : w = g 1 ∨ w = g 3; · simp [h13] at hcw
            rcases hcov w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (Or.inl rfl) h0
            · exact absurd (Or.inr rfl) h0
            · exact absurd (Or.inl rfl) hxy'
            · exact absurd (Or.inr rfl) hxy'
            · exact absurd (Or.inl rfl) h13
            · exact Or.inl rfl
            · exact absurd (Or.inr rfl) h13
            · exact Or.inr (Or.inl rfl)
        rcases h2 a hca with rfl | rfl | ⟨ha_xy, haz, ha3⟩ <;> rcases h2 b hcb with rfl | rfl | ⟨hb_xy, hbz, hb3⟩
        · exact G.loopless.irrefl _ hab
        · exact (by decide : ¬ c5Adj 2 4) ((hg_adj 2 4).mp hab)
        · rcases (hw_fit b (by simp [hb_xy]) hbz).2.2 with h | h
          · exact h hb3
          · exact h (G.symm.symm _ _ hab)
        · exact (by decide : ¬ c5Adj 4 2) ((hg_adj 4 2).mp hab)
        · exact G.loopless.irrefl _ hab
        · exact (hw_fit b (by simp [hb_xy]) hbz).2.1 (G.symm.symm _ _ hab)
        · rcases (hw_fit a (by simp [ha_xy]) haz).2.2 with h | h
          · exact h ha3
          · exact h hab
        · exact (hw_fit a (by simp [ha_xy]) haz).2.1 hab
        · rcases ha_xy with rfl | rfl <;> rcases hb_xy with rfl | rfl
          · exact G.loopless.irrefl _ hab
          · exact hnxy hab
          · exact hnxy (G.symm.symm _ _ hab)
          · exact G.loopless.irrefl _ hab
  · -- Case deg(u) = 3, |M| = 4!
    have hN3 : N.card = 3 := by dsimp only [N] at hdeg_eq4 ⊢; rw [SimpleGraph.degree] at hle2 hdeg4; omega
    have hM4 : M.card = 4 := by omega
    by_cases hN_ind : ∀ a ∈ N, ∀ b ∈ N, ¬ G.Adj a b
    · -- N is independent (Color 2); M is triangle-free of card 4 => 2-colorable into {0, 1}, put u in 0!
      apply colorable_succ_of_indep_sdiff (I := N) hN_ind
      have hM_noK3 : ¬ HasClique (G.induce (M : Set V)) 3 := by
        rintro ⟨K, hKclq, hK3⟩
        rcases Finset.card_eq_three.mp hK3 with ⟨a, b, c, hab, hac, hbc, hKeq⟩
        exact hnoK3_T a.1 (hM_sub_T a.2) b.1 (hM_sub_T b.2) c.1 (hM_sub_T c.2)
          ⟨hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hab,
           hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hac,
           hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hbc⟩
      rcases triangle_free_le_4_two_colorable hM_noK3 (by rw [card_coe_set', hM4]) with ⟨cM⟩
      refine ⟨mkColoring (fun z =>
        if hzM : z.1 ∈ M then cM ⟨z.1, hzM⟩ else 0) ?_⟩
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj heq
      dsimp only at hadj heq
      have hx_notN : x ∉ N := (Finset.mem_sdiff.mp hx).2
      have hy_notN : y ∉ N := (Finset.mem_sdiff.mp hy).2
      by_cases hxM : x ∈ M <;> by_cases hyM : y ∈ M
      · simp only [hxM, hyM, ↓reduceDIte] at heq
        exact cM.valid (v := ⟨x, hxM⟩) (w := ⟨y, hyM⟩) hadj heq
      · have hyv : y = u := by
          by_contra hne
          exact hyM (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne, fun h => hy_notN ((SimpleGraph.mem_neighborFinset G u y).mpr h)⟩)
        subst hyv; exact (Finset.mem_filter.mp hxM).2.2 (G.symm.symm _ _ hadj)
      · have hxv : x = u := by
          by_contra hne
          exact hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne, fun h => hx_notN ((SimpleGraph.mem_neighborFinset G u x).mpr h)⟩)
        subst hxv; exact (Finset.mem_filter.mp hyM).2.2 hadj
      · have hxv : x = u := by
          by_contra hne
          exact hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne, fun h => hx_notN ((SimpleGraph.mem_neighborFinset G u x).mpr h)⟩)
        have hyv : y = u := by
          by_contra hne
          exact hyM (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne, fun h => hy_notN ((SimpleGraph.mem_neighborFinset G u y).mpr h)⟩)
        subst hxv; subst hyv; exact G.loopless.irrefl _ hadj
    · -- N has an edge! Pick N = {a, b, c} with a ~ b and b ≁ c!
      push Not at hN_ind
      rcases hN_ind with ⟨n1, hn1N, n2, hn2N, en12⟩
      have hn12 : n1 ≠ n2 := G.ne_of_adj en12
      have hsub12 : ({n1, n2} : Finset V) ⊆ N := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have hc3 : (N \ {n1, n2}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub12, hN3, Finset.card_insert_of_notMem (by simp [hn12]), Finset.card_singleton]
      rcases Finset.card_eq_one.mp hc3 with ⟨n3, hn3eq⟩
      have hn3_in : n3 ∈ N \ {n1, n2} := by rw [hn3eq]; simp
      have hn3N : n3 ∈ N := (Finset.mem_sdiff.mp hn3_in).1
      have hn3_not : n3 ∉ ({n1, n2} : Finset V) := (Finset.mem_sdiff.mp hn3_in).2
      have hn13 : n1 ≠ n3 := fun h => hn3_not (by simp [h])
      have hn23 : n2 ≠ n3 := fun h => hn3_not (by simp [h])
      have hNeq : N = {n1, n2, n3} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; by_cases h12 : z ∈ ({n1, n2} : Finset V)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h12; rcases h12 with rfl | rfl <;> simp
          · have : z ∈ N \ {n1, n2} := Finset.mem_sdiff.mpr ⟨hz, h12⟩
            rw [hn3eq, Finset.mem_singleton] at this; simp [this]
        · rintro (rfl | rfl | rfl) <;> assumption
      -- Since N ⊆ T is triangle-free, n3 misses n1 OR n2 => pick a, b, c with a ~ b, b ≁ c!
      have hpick : ∃ a b c : V, a ∈ N ∧ b ∈ N ∧ c ∈ N ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          N = {a, b, c} ∧ G.Adj a b ∧ ¬ G.Adj b c := by
        by_cases e23 : G.Adj n2 n3
        · have n13 : ¬ G.Adj n1 n3 := fun h => hnoK3_T n1 (hN_sub_T hn1N) n2 (hN_sub_T hn2N) n3 (hN_sub_T hn3N) ⟨en12, h, e23⟩
          exact ⟨n2, n1, n3, hn2N, hn1N, hn3N, hn12.symm, hn23, hn13, by rw [hNeq]; ext z; simp; tauto, G.symm.symm _ _ en12, n13⟩
        · exact ⟨n1, n2, n3, hn1N, hn2N, hn3N, hn12, hn13, hn23, hNeq, en12, e23⟩
      rcases hpick with ⟨a, b, c, haN, hbN, hcN, hab, hac, hbc, hNeq', eab, nbc⟩
      -- Look at S := insert a M (size 5, subset of T, triangle-free!)
      let S : Finset V := insert a M
      have ha_notM : a ∉ M := fun h => Finset.disjoint_left.mp hNM_disj haN h
      have hS5 : S.card = 5 := by rw [Finset.card_insert_of_notMem ha_notM, hM4]
      have hS_sub_T : S ⊆ T := Finset.insert_subset (hN_sub_T haN) hM_sub_T
      have hS_noK3 : ¬ HasClique (G.induce (S : Set V)) 3 := by
        rintro ⟨K, hKclq, hK3⟩
        rcases Finset.card_eq_three.mp hK3 with ⟨p, q, r, hpq, hpr, hqr, hKeq⟩
        exact hnoK3_T p.1 (hS_sub_T p.2) q.1 (hS_sub_T q.2) r.1 (hS_sub_T r.2)
          ⟨hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hpq,
           hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hpr,
           hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hqr⟩
      rcases triangle_free_5_two_col_or_c5 hS_noK3 (by rw [card_coe_set', hS5]) with hS2 | ⟨fS, hfS_inj, hfS_adj⟩
      · rcases hS2 with ⟨cS⟩
        -- S is 2-colorable => put {b, c} in color 2, and put u in the color of Fin 2 opposite to cS a!
        have hI_ind : ∀ p ∈ ({b, c} : Finset V), ∀ q ∈ ({b, c} : Finset V), ¬ G.Adj p q := by
          intro p hp q hq hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact nbc hadj
          · exact nbc (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
        apply colorable_succ_of_indep_sdiff (I := {b, c}) hI_ind
        let colU : Fin 2 := if cS ⟨a, Finset.mem_insert_self a M⟩ = 0 then 1 else 0
        have hcolU_ne : colU ≠ cS ⟨a, Finset.mem_insert_self a M⟩ := by
          dsimp only [colU]; generalize h : cS ⟨a, Finset.mem_insert_self a M⟩ = c0; fin_cases c0 <;> decide
        refine ⟨mkColoring (fun z =>
          if hzS : z.1 ∈ S then cS ⟨z.1, hzS⟩ else colU) ?_⟩
        rintro ⟨p, hp⟩ ⟨q, hq⟩ hadj heq
        dsimp only at hadj heq
        have hnotS_eq_u : ∀ z ∈ Finset.univ \ ({b, c} : Finset V), z ∉ S → z = u := by
          intro z hz hzS
          by_contra hzu
          have hzT : z ∈ T := Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩
          rw [← hNM_un, Finset.mem_union] at hzT
          rcases hzT with hzN | hzM
          · rw [hNeq'] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
            rcases hzN with rfl | rfl | rfl
            · exact hzS (Finset.mem_insert_self z M)
            · exact (Finset.mem_sdiff.mp hz).2 (by simp)
            · exact (Finset.mem_sdiff.mp hz).2 (by simp)
          · exact hzS (Finset.mem_insert_of_mem hzM)
        by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
        · simp only [hpS, hqS, ↓reduceDIte] at heq
          exact cS.valid (v := ⟨p, hpS⟩) (w := ⟨q, hqS⟩) hadj heq
        · simp only [hpS, hqS, ↓reduceDIte] at heq
          have hqu : q = u := hnotS_eq_u q hq hqS
          subst hqu
          rcases Finset.mem_insert.mp hpS with rfl | hpM
          · exact hcolU_ne heq.symm
          · exact (Finset.mem_filter.mp hpM).2.2 (G.symm.symm _ _ hadj)
        · simp only [hpS, hqS, ↓reduceDIte] at heq
          have hpu : p = u := hnotS_eq_u p hp hpS
          subst hpu
          rcases Finset.mem_insert.mp hqS with rfl | hqM
          · exact hcolU_ne heq
          · exact (Finset.mem_filter.mp hqM).2.2 hadj
        · have hpu : p = u := hnotS_eq_u p hp hpS
          have hqu : q = u := hnotS_eq_u q hq hqS
          subst hpu; subst hqu; exact G.loopless.irrefl _ hadj
      · -- S is C₅! Rotate so g 0 = a (so g 1, g 2, g 3, g 4 ∈ M)!
        rcases c5_rotate_to_zero hS5 hfS_inj hfS_adj (Finset.mem_insert_self a M) with
          ⟨g, hg_inj, hg_mem, hg_surj, hg0, hg_adj⟩
        have hg_M : ∀ i : Fin 5, i ≠ 0 → g i ∈ M := by
          intro i hi
          rcases Finset.mem_insert.mp (hg_mem i) with h | h
          · exact absurd (hg_inj (h.trans hg0.symm)) hi
          · exact h
        have nb1 : ¬ G.Adj b (g 1) := fun h => hnoK3_T a (hN_sub_T haN) b (hN_sub_T hbN) (g 1) (hS_sub_T (hg_mem 1))
          ⟨eab, hg0 ▸ (hg_adj 0 1).mpr (by decide), h⟩
        have nb4 : ¬ G.Adj b (g 4) := fun h => hnoK3_T a (hN_sub_T haN) b (hN_sub_T hbN) (g 4) (hS_sub_T (hg_mem 4))
          ⟨eab, hg0 ▸ (hg_adj 0 4).mpr (by decide), h⟩
        -- c CANNOT be adjacent to a = g 0 (else {b, c, g 1, g 4} is an I₄!!)!
        have nac : ¬ G.Adj a c := by
          intro eac
          have nc1 : ¬ G.Adj c (g 1) := fun h => hnoK3_T a (hN_sub_T haN) c (hN_sub_T hcN) (g 1) (hS_sub_T (hg_mem 1))
            ⟨eac, hg0 ▸ (hg_adj 0 1).mpr (by decide), h⟩
          have nc4 : ¬ G.Adj c (g 4) := fun h => hnoK3_T a (hN_sub_T haN) c (hN_sub_T hcN) (g 4) (hS_sub_T (hg_mem 4))
            ⟨eac, hg0 ▸ (hg_adj 0 4).mpr (by decide), h⟩
          have hb_ne1 : b ≠ g 1 := fun h => Finset.disjoint_left.mp hNM_disj hbN (h ▸ hg_M 1 (by decide))
          have hb_ne4 : b ≠ g 4 := fun h => Finset.disjoint_left.mp hNM_disj hbN (h ▸ hg_M 4 (by decide))
          have hc_ne1 : c ≠ g 1 := fun h => Finset.disjoint_left.mp hNM_disj hcN (h ▸ hg_M 1 (by decide))
          have hc_ne4 : c ≠ g 4 := fun h => Finset.disjoint_left.mp hNM_disj hcN (h ▸ hg_M 4 (by decide))
          exact absurd_indep4 hα hbc hb_ne1 hb_ne4 hc_ne1 hc_ne4
            (fun h => by have := hg_inj h; omega)
            nbc nb1 nb4 nc1 nc4 (fun h => (by decide : ¬ c5Adj 1 4) ((hg_adj 1 4).mp h))
        -- b misses g 2 OR g 3 (since g 2 ~ g 3 and T is triangle-free)!
        have hnb23 : ¬ G.Adj b (g 3) ∨ ¬ G.Adj b (g 2) := by
          by_contra hno; push Not at hno
          exact hnoK3_T b (hN_sub_T hbN) (g 2) (hS_sub_T (hg_mem 2)) (g 3) (hS_sub_T (hg_mem 3))
            ⟨hno.2, hno.1, (hg_adj 2 3).mpr (by decide)⟩
        have hcov : ∀ w : V, w = u ∨ w = a ∨ w = b ∨ w = c ∨ w = g 1 ∨ w = g 2 ∨ w = g 3 ∨ w = g 4 := by
          intro w; by_cases hwu : w = u; · exact Or.inl hwu
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
          rw [← hNM_un, Finset.mem_union] at hwT
          rcases hwT with hwN | hwM
          · rw [hNeq'] at hwN; simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
            rcases hwN with rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · rcases hg_surj w (Finset.mem_insert_of_mem hwM) with ⟨i, hi⟩
            fin_cases i
            · exact Or.inr (Or.inl (hi.symm.trans hg0))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi.symm))))))
        rcases hnb23 with nb3 | nb2
        · -- Color 0 = {a, c}, Color 1 = {b, g 1, g 3}, Color 2 = {u, g 2, g 4}!
          refine ⟨mkColoring (fun w => if w = a ∨ w = c then 0 else if w = b ∨ w = g 1 ∨ w = g 3 then 1 else 2) ?_⟩
          intro p q hpq heq
          have h2_mem : ∀ w : V, (if w = a ∨ w = c then (0 : Fin 3) else if w = b ∨ w = g 1 ∨ w = g 3 then 1 else 2) = 2 →
              w = u ∨ w = g 2 ∨ w = g 4 := by
            intro w hw2; rcases hcov w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · simp at hw2
            · simp [hab.symm, hbc] at hw2
            · simp at hw2
            · have h1a : g 1 ≠ a := fun h => by have := hg_inj (h.trans hg0.symm); omega
              have h1c : g 1 ≠ c := fun h => Finset.disjoint_left.mp hNM_disj hcN (h ▸ hg_M 1 (by decide))
              simp [h1a, h1c] at hw2
            · exact Or.inr (Or.inl rfl)
            · have h3a : g 3 ≠ a := fun h => by have := hg_inj (h.trans hg0.symm); omega
              have h3c : g 3 ≠ c := fun h => Finset.disjoint_left.mp hNM_disj hcN (h ▸ hg_M 3 (by decide))
              simp [h3a, h3c] at hw2
            · exact Or.inr (Or.inr rfl)
          by_cases hp0 : p = a ∨ p = c <;> by_cases hq0 : q = a ∨ q = c
          · rcases hp0 with rfl | rfl <;> rcases hq0 with rfl | rfl
            · exact G.loopless.irrefl _ hpq
            · exact nac hpq
            · exact nac (G.symm.symm _ _ hpq)
            · exact G.loopless.irrefl _ hpq
          · simp only [hp0, hq0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
          · simp only [hp0, hq0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
          · by_cases hp1 : p = b ∨ p = g 1 ∨ p = g 3 <;> by_cases hq1 : q = b ∨ q = g 1 ∨ q = g 3
            · rcases hp1 with rfl | rfl | rfl <;> rcases hq1 with rfl | rfl | rfl
              · exact G.loopless.irrefl _ hpq
              · exact nb1 hpq
              · exact nb3 hpq
              · exact nb1 (G.symm.symm _ _ hpq)
              · exact G.loopless.irrefl _ hpq
              · exact (by decide : ¬ c5Adj 1 3) ((hg_adj 1 3).mp hpq)
              · exact nb3 (G.symm.symm _ _ hpq)
              · exact (by decide : ¬ c5Adj 3 1) ((hg_adj 3 1).mp hpq)
              · exact G.loopless.irrefl _ hpq
            · simp only [hp0, hq0, hp1, hq1, ↓reduceIte] at heq; contradiction
            · simp only [hp0, hq0, hp1, hq1, ↓reduceIte] at heq; contradiction
            · rcases h2_mem p (by simp [hp0, hp1]) with rfl | rfl | rfl <;>
                rcases h2_mem q (by simp [hq0, hq1]) with rfl | rfl | rfl
              · exact G.loopless.irrefl _ hpq
              · exact (Finset.mem_filter.mp (hg_M 2 (by decide))).2.2 hpq
              · exact (Finset.mem_filter.mp (hg_M 4 (by decide))).2.2 hpq
              · exact (Finset.mem_filter.mp (hg_M 2 (by decide))).2.2 (G.symm.symm _ _ hpq)
              · exact G.loopless.irrefl _ hpq
              · exact (by decide : ¬ c5Adj 2 4) ((hg_adj 2 4).mp hpq)
              · exact (Finset.mem_filter.mp (hg_M 4 (by decide))).2.2 (G.symm.symm _ _ hpq)
              · exact (by decide : ¬ c5Adj 4 2) ((hg_adj 4 2).mp hpq)
              · exact G.loopless.irrefl _ hpq
        · -- Color 0 = {a, c}, Color 1 = {b, g 2, g 4}, Color 2 = {u, g 1, g 3}!
          refine ⟨mkColoring (fun w => if w = a ∨ w = c then 0 else if w = b ∨ w = g 2 ∨ w = g 4 then 1 else 2) ?_⟩
          intro p q hpq heq
          have h2_mem : ∀ w : V, (if w = a ∨ w = c then (0 : Fin 3) else if w = b ∨ w = g 2 ∨ w = g 4 then 1 else 2) = 2 →
              w = u ∨ w = g 1 ∨ w = g 3 := by
            intro w hw2; rcases hcov w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · simp at hw2
            · simp [hab.symm, hbc] at hw2
            · simp at hw2
            · exact Or.inr (Or.inl rfl)
            · have h2a : g 2 ≠ a := fun h => by have := hg_inj (h.trans hg0.symm); omega
              have h2c : g 2 ≠ c := fun h => Finset.disjoint_left.mp hNM_disj hcN (h ▸ hg_M 2 (by decide))
              simp [h2a, h2c] at hw2
            · exact Or.inr (Or.inr rfl)
            · have h4a : g 4 ≠ a := fun h => by have := hg_inj (h.trans hg0.symm); omega
              have h4c : g 4 ≠ c := fun h => Finset.disjoint_left.mp hNM_disj hcN (h ▸ hg_M 4 (by decide))
              simp [h4a, h4c] at hw2
          by_cases hp0 : p = a ∨ p = c <;> by_cases hq0 : q = a ∨ q = c
          · rcases hp0 with rfl | rfl <;> rcases hq0 with rfl | rfl
            · exact G.loopless.irrefl _ hpq
            · exact nac hpq
            · exact nac (G.symm.symm _ _ hpq)
            · exact G.loopless.irrefl _ hpq
          · simp only [hp0, hq0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
          · simp only [hp0, hq0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
          · by_cases hp1 : p = b ∨ p = g 2 ∨ p = g 4 <;> by_cases hq1 : q = b ∨ q = g 2 ∨ q = g 4
            · rcases hp1 with rfl | rfl | rfl <;> rcases hq1 with rfl | rfl | rfl
              · exact G.loopless.irrefl _ hpq
              · exact nb2 hpq
              · exact nb4 hpq
              · exact nb2 (G.symm.symm _ _ hpq)
              · exact G.loopless.irrefl _ hpq
              · exact (by decide : ¬ c5Adj 2 4) ((hg_adj 2 4).mp hpq)
              · exact nb4 (G.symm.symm _ _ hpq)
              · exact (by decide : ¬ c5Adj 4 2) ((hg_adj 4 2).mp hpq)
              · exact G.loopless.irrefl _ hpq
            · simp only [hp0, hq0, hp1, hq1, ↓reduceIte] at heq; contradiction
            · simp only [hp0, hq0, hp1, hq1, ↓reduceIte] at heq; contradiction
            · rcases h2_mem p (by simp [hp0, hp1]) with rfl | rfl | rfl <;>
                rcases h2_mem q (by simp [hq0, hq1]) with rfl | rfl | rfl
              · exact G.loopless.irrefl _ hpq
              · exact (Finset.mem_filter.mp (hg_M 1 (by decide))).2.2 hpq
              · exact (Finset.mem_filter.mp (hg_M 3 (by decide))).2.2 hpq
              · exact (Finset.mem_filter.mp (hg_M 1 (by decide))).2.2 (G.symm.symm _ _ hpq)
              · exact G.loopless.irrefl _ hpq
              · exact (by decide : ¬ c5Adj 1 3) ((hg_adj 1 3).mp hpq)
              · exact (Finset.mem_filter.mp (hg_M 3 (by decide))).2.2 (G.symm.symm _ _ hpq)
              · exact (by decide : ¬ c5Adj 3 1) ((hg_adj 3 1).mp hpq)
              · exact G.loopless.irrefl _ hpq

/-! ### Degree Cases `Δ = 8` and `Δ = 7` on `10` Vertices -/

/-- **Degree `8` case on `10` vertices:** `N(v)` is triangle-free of size `8` (`3`-colorable) and
`V \ N(v)` is an independent pair `{v, u}` (color `3`). -/
lemma k4_free_10_deg_8 {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 10)
    {v : V} (hdeg8 : G.degree v = 8) :
    Nonempty (G.Coloring (Fin 4)) := by
  let N : Finset V := G.neighborFinset v
  let I : Finset V := Finset.univ \ N
  have hN8 : N.card = 8 := hdeg8
  have hI2 : I.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ, hcard, hN8]
  have hvI : v ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
    fun h => G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h)⟩
  have hI_ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb hadj
    by_cases hav : a = v
    · rw [hav] at hadj; exact (Finset.mem_sdiff.mp hb).2 ((SimpleGraph.mem_neighborFinset G v b).mpr hadj)
    by_cases hbv : b = v
    · rw [hbv] at hadj; exact (Finset.mem_sdiff.mp ha).2 ((SimpleGraph.mem_neighborFinset G v a).mpr (G.symm.symm _ _ hadj))
    have h3sub : ({v, a, b} : Finset V) ⊆ I := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h3card : ({v, a, b} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hav, Ne.symm hbv]),
        Finset.card_insert_of_notMem (by simp [G.ne_of_adj hadj]), Finset.card_singleton]
    have := Finset.card_le_card h3sub; omega
  apply colorable_succ_of_indep_sdiff (I := I) hI_ind
  have hrest : Finset.univ \ I = N := by
    ext x; simp [I]
  rw [hrest]
  exact triangle_free_le_8_three_colorable (no_triangle_of_no_k4_neighbor hnoK4)
    (by rw [card_coe_set', hN8])

/-- **Degree `7` case on `10` vertices:** `|N(v)| = 7` (triangle-free), `|M(v)| = 2` (`{u, w}`). -/
lemma k4_free_10_deg_7 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 10)
    {v : V} (hdeg7 : G.degree v = 7) :
    Nonempty (G.Coloring (Fin 4)) := by
  let N : Finset V := G.neighborFinset v
  let M : Finset V := nonNeighborFinset G v
  have hN7 : N.card = 7 := hdeg7
  have hNM_disj : Disjoint N M := by
    rw [Finset.disjoint_left]; intro x hxN hxM
    exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hxN)
  have hM2 : M.card = 2 := by
    have hv_not : v ∉ N ∪ M := by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h1)
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have huniv : insert v (N ∪ M) = Finset.univ := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, N, M, SimpleGraph.mem_neighborFinset,
        nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hxv : x = v; · exact Or.inl hxv
      by_cases hadj : G.Adj v x; · exact Or.inr (Or.inl hadj)
      exact Or.inr (Or.inr ⟨hxv, hadj⟩)
    have hc := congrArg Finset.card huniv
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hNM_disj,
      Finset.card_univ, hcard, hN7] at hc; omega
  rcases Finset.card_eq_two.mp hM2 with ⟨u, w, huw_ne, hMeq⟩
  have huM : u ∈ M := by rw [hMeq]; simp
  have hwM : w ∈ M := by rw [hMeq]; simp
  have hvu_nadj : ¬ G.Adj v u := (Finset.mem_filter.mp huM).2.2
  have hvw_nadj : ¬ G.Adj v w := (Finset.mem_filter.mp hwM).2.2
  by_cases huw : ¬ G.Adj u w
  · apply colorable_succ_of_indep_sdiff (I := {v, u, w}) (by
      intro a ha b hb hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hvu_nadj hadj
      · exact hvw_nadj hadj
      · exact hvu_nadj (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
      · exact huw hadj
      · exact hvw_nadj (G.symm.symm _ _ hadj)
      · exact huw (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj)
    have hrest : Finset.univ \ ({v, u, w} : Finset V) = N := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hxv, hxu, hxw⟩
        by_contra hnN
        have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv,
          fun h => hnN ((SimpleGraph.mem_neighborFinset G v x).mpr h)⟩
        rw [hMeq] at hxM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
        rcases hxM with rfl | rfl; exact hxu rfl; exact hxw rfl
      · intro hxN
        refine ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v x).mp hxN)).symm, ?_, ?_⟩
        · rintro rfl; exact Finset.disjoint_left.mp hNM_disj hxN huM
        · rintro rfl; exact Finset.disjoint_left.mp hNM_disj hxN hwM
    rw [hrest]
    exact triangle_free_le_7_three_colorable (no_triangle_of_no_k4_neighbor hnoK4)
      (by rw [card_coe_set', hN7])
  push Not at huw
  let Nu : Finset V := G.neighborFinset u ∩ N
  let Nw : Finset V := G.neighborFinset w ∩ N
  have hI3_ind : ∀ p ∈ Nu ∩ Nw, ∀ r ∈ Nu ∩ Nw, ¬ G.Adj p r := fun p hp r hr hpr =>
    hnoK4 (hasClique4_of_quad huw
      ((SimpleGraph.mem_neighborFinset G u p).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp).1).1)
      ((SimpleGraph.mem_neighborFinset G u r).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr).1).1)
      ((SimpleGraph.mem_neighborFinset G w p).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp).2).1)
      ((SimpleGraph.mem_neighborFinset G w r).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr).2).1) hpr)
  have hcommon_le3 : (Nu ∩ Nw).card ≤ 3 := hα (Nu ∩ Nw) (fun a ha b hb _ h => hI3_ind a ha b hb h)
  have hsum_le10 : Nu.card + Nw.card ≤ 10 := by
    have hun := Finset.card_union_add_card_inter Nu Nw
    have hle7 : (Nu ∪ Nw).card ≤ 7 := hN7 ▸ Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    omega
  -- Helper: if x ∈ {u, w} has (N_x ∩ N).card ≤ 4, put {v, y} in color 3 and 3-color N ∪ {x}!
  have hcase_le4 : ∀ x y : V, x ∈ M → y ∈ M → x ≠ y → (G.neighborFinset x ∩ N).card ≤ 4 →
      Nonempty (G.Coloring (Fin 4)) := by
    intro x y hxM' hyM' hxy' hdx4
    have hvy_nadj : ¬ G.Adj v y := (Finset.mem_filter.mp hyM').2.2
    apply colorable_succ_of_indep_sdiff (I := {v, y}) (by
      intro a ha b hb hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hvy_nadj hadj
      · exact hvy_nadj (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj)
    let R : Finset V := Finset.univ \ {v, y}
    have hR8 : Fintype.card ↥(R : Set V) = 8 := by
      have hvy_ne : v ≠ y := (Finset.mem_filter.mp hyM').2.1.symm
      rw [card_coe_set', Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        hcard, Finset.card_insert_of_notMem (by simp [hvy_ne]), Finset.card_singleton]
    have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [(Finset.mem_filter.mp hxM').2.1, hxy']⟩
    have hMxy : M = {x, y} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hxy']), Finset.card_singleton, hM2]
    apply triangle_free_7_plus_one_deg4_three_col (TihanyRamsey.alphaLe_induce hα R) hR8 (u := ⟨x, hxR⟩)
    · rintro ⟨K, hKclq, hK3⟩
      rcases Finset.card_eq_three.mp hK3 with ⟨p, q, r, hpq, hpr, hqr, hKeq⟩
      have hmemN : ∀ z : ↥((Finset.univ.erase (⟨x, hxR⟩ : ↥(R : Set V)) : Finset ↥(R : Set V)) : Set ↥(R : Set V)),
          z.1.1 ∈ N := by
        intro z
        have hzne_x : z.1.1 ≠ x := fun h => (Finset.mem_erase.mp z.2).1 (Subtype.ext h)
        have hz_notvy := (Finset.mem_sdiff.mp z.1.2).2
        by_contra hnN
        have hzM : z.1.1 ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hz_notvy (by simp [h]), fun h => hnN ((SimpleGraph.mem_neighborFinset G v _).mpr h)⟩
        rw [hMxy] at hzM; simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
        rcases hzM with h | h; exact hzne_x h; exact hz_notvy (by simp [h])
      have hpK : p ∈ (K : Set _) := by rw [hKeq, Finset.mem_coe]; exact Finset.mem_insert_self _ _
      have hqK : q ∈ (K : Set _) := by rw [hKeq, Finset.mem_coe]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hrK : r ∈ (K : Set _) := by rw [hKeq, Finset.mem_coe]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hnoK4 (hasClique4_of_quad
        ((SimpleGraph.mem_neighborFinset G v _).mp (hmemN p))
        ((SimpleGraph.mem_neighborFinset G v _).mp (hmemN q))
        ((SimpleGraph.mem_neighborFinset G v _).mp (hmemN r))
        (hKclq hpK hqK hpq) (hKclq hpK hrK hpr) (hKclq hqK hrK hqr))
    · rw [SimpleGraph.degree]
      have hsub : ((G.induce (R : Set V)).neighborFinset ⟨x, hxR⟩).image Subtype.val ⊆ G.neighborFinset x ∩ N := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨z', hz'R⟩, hz'N, rfl⟩
        have hxz : G.Adj x z' := (SimpleGraph.mem_neighborFinset (G.induce (R : Set V)) ⟨x, hxR⟩ ⟨z', hz'R⟩).mp hz'N
        have hz'not := (Finset.mem_sdiff.mp hz'R).2
        have hzN : z' ∈ N := by
          by_contra hnN
          have hzM : z' ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hz'not (by simp [h]), fun h => hnN ((SimpleGraph.mem_neighborFinset G v _).mpr h)⟩
          rw [hMxy] at hzM; simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
          rcases hzM with rfl | rfl; exact G.loopless.irrefl _ hxz; exact hz'not (by simp)
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z').mpr hxz, hzN⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
      exact hle.trans hdx4
  by_cases hdu4 : Nu.card ≤ 4
  · exact hcase_le4 u w huM hwM huw_ne hdu4
  by_cases hdw4 : Nw.card ≤ 4
  · exact hcase_le4 w u hwM huM huw_ne.symm hdw4
  -- Otherwise Nu.card = Nw.card = 5, (Nu ∩ Nw).card = 3, Nu ∪ Nw = N!
  have hNu5 : Nu.card = 5 := by omega
  have hNw5 : Nw.card = 5 := by omega
  have hI3_card : (Nu ∩ Nw).card = 3 := by
    have hun := Finset.card_union_add_card_inter Nu Nw
    have hle7 : (Nu ∪ Nw).card ≤ 7 := hN7 ▸ Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    omega
  have hNuNw_eq_N : Nu ∪ Nw = N := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hcu := Finset.card_union_add_card_inter Nu Nw
    have h7 : (Nu ∪ Nw).card = 7 := by omega
    rw [hN7, h7]
  have hnoK3_N : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
    hnoK4 (hasClique4_of_quad ((SimpleGraph.mem_neighborFinset G v a).mp ha)
      ((SimpleGraph.mem_neighborFinset G v b).mp hb) ((SimpleGraph.mem_neighborFinset G v c).mp hc) hab hac hbc)
  -- Helper: any 5-vertex triangle-free subset S ⊆ N containing Nu ∩ Nw (an I₃) is 2-colorable!
  have hbip_of_has_I3 : ∀ S : Finset V, S ⊆ N → S.card = 5 → Nu ∩ Nw ⊆ S →
      Nonempty ((G.induce (S : Set V)).Coloring (Fin 2)) := by
    intro S hSN hS5 hI3sub
    have hSnoK3 : ¬ HasClique (G.induce (S : Set V)) 3 := by
      rintro ⟨K, hKclq, hK3⟩
      rcases Finset.card_eq_three.mp hK3 with ⟨a, b, c, hab, hac, hbc, hKeq⟩
      exact hnoK3_N a.1 (hSN a.2) b.1 (hSN b.2) c.1 (hSN c.2)
        ⟨hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hab,
         hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hac,
         hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hbc⟩
    rcases triangle_free_5_two_col_or_c5 hSnoK3 (by rw [card_coe_set', hS5]) with hbip | ⟨f5, hf5_inj, hf5_adj⟩
    · exact hbip
    · exfalso
      rcases Finset.card_eq_three.mp hI3_card with ⟨a, b, c, hab, hac, hbc, hI3eq⟩
      have hsurj : ∀ z ∈ S, ∃ i : Fin 5, (f5 i).1 = z := by
        have himg : (Finset.univ : Finset (Fin 5)).image (fun i => (f5 i).1) = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact (f5 i).2
          · rw [Finset.card_image_of_injective _ (fun i j h => hf5_inj (Subtype.ext h)),
              Finset.card_univ, Fintype.card_fin, hS5]
        intro z hz; rw [← himg] at hz; rcases Finset.mem_image.mp hz with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      have haI : a ∈ Nu ∩ Nw := by rw [hI3eq]; simp
      have hbI : b ∈ Nu ∩ Nw := by rw [hI3eq]; simp
      have hcI : c ∈ Nu ∩ Nw := by rw [hI3eq]; simp
      rcases hsurj a (hI3sub haI) with ⟨ia, hia⟩
      rcases hsurj b (hI3sub hbI) with ⟨ib, hib⟩
      rcases hsurj c (hI3sub hcI) with ⟨ic, hic⟩
      have h1 : ia ≠ ib := fun h => hab (hia.symm.trans (by rw [h, hib]))
      have h2 : ia ≠ ic := fun h => hac (hia.symm.trans (by rw [h, hic]))
      have h3 : ib ≠ ic := fun h => hbc (hib.symm.trans (by rw [h, hic]))
      have n1 : ¬ c5Adj ia ib := fun h => hI3_ind a haI b hbI (hia ▸ hib ▸ (hf5_adj ia ib).mpr h)
      have n2 : ¬ c5Adj ia ic := fun h => hI3_ind a haI c hcI (hia ▸ hic ▸ (hf5_adj ia ic).mpr h)
      have n3 : ¬ c5Adj ib ic := fun h => hI3_ind b hbI c hcI (hib ▸ hic ▸ (hf5_adj ib ic).mpr h)
      exact c5_no_I3 ia ib ic h1 h2 h3 n1 n2 n3
  -- Helper: if x ∈ {u, w} (other y) has N \ Nx = {r₁, r₂} non-adjacent, then G is 4-colorable!
  have hcol_of_nonedge : ∀ x y r₁ r₂ : V, x ∈ M → y ∈ M → x ≠ y →
      (G.neighborFinset x ∩ N).card = 5 → Nu ∩ Nw ⊆ G.neighborFinset x ∩ N →
      N \ (G.neighborFinset x ∩ N) = {r₁, r₂} → ¬ G.Adj r₁ r₂ →
      Nonempty (G.Coloring (Fin 4)) := by
    intro x y r₁ r₂ hxM' hyM' hxy' hNx5 hI3sub hReq hnr12
    have hvy_nadj : ¬ G.Adj v y := (Finset.mem_filter.mp hyM').2.2
    have hMxy : M = {x, y} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hxy']), Finset.card_singleton, hM2]
    have hr1_sd : r₁ ∈ N \ (G.neighborFinset x ∩ N) := by rw [hReq]; simp
    have hr2_sd : r₂ ∈ N \ (G.neighborFinset x ∩ N) := by rw [hReq]; simp
    have hnxr1 : ¬ G.Adj x r₁ := fun h => (Finset.mem_sdiff.mp hr1_sd).2
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x r₁).mpr h, (Finset.mem_sdiff.mp hr1_sd).1⟩)
    have hnxr2 : ¬ G.Adj x r₂ := fun h => (Finset.mem_sdiff.mp hr2_sd).2
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x r₂).mpr h, (Finset.mem_sdiff.mp hr2_sd).1⟩)
    rcases hbip_of_has_I3 (G.neighborFinset x ∩ N) Finset.inter_subset_right hNx5 hI3sub with ⟨cNx⟩
    apply colorable_succ_of_indep_sdiff (I := {v, y}) (by
      intro a ha b hb hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hvy_nadj hadj
      · exact hvy_nadj (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj)
    have hmem_Nx : ∀ z : V, z ∈ Finset.univ \ ({v, y} : Finset V) →
        ¬ (z = x ∨ z = r₁ ∨ z = r₂) → z ∈ G.neighborFinset x ∩ N := by
      intro z hzS hz
      have hz_not := (Finset.mem_sdiff.mp hzS).2
      have hzN : z ∈ N := by
        by_contra hnN
        have hzM : z ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hz_not (by simp [h]), fun h => hnN ((SimpleGraph.mem_neighborFinset G v _).mpr h)⟩
        rw [hMxy] at hzM; simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
        rcases hzM with h | h; exact hz (Or.inl h); exact hz_not (by simp [h])
      by_contra hnNx
      have : z ∈ N \ (G.neighborFinset x ∩ N) := Finset.mem_sdiff.mpr ⟨hzN, hnNx⟩
      rw [hReq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hz (Or.inr (Or.inl h)); exact hz (Or.inr (Or.inr h))
    refine ⟨mkColoring (fun z =>
      if hz : z.1 = x ∨ z.1 = r₁ ∨ z.1 = r₂ then ⟨2, by omega⟩
      else ⟨(cNx ⟨z.1, hmem_Nx z.1 z.2 hz⟩).1, by omega⟩) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj heq
    dsimp only at hadj heq
    by_cases ha2 : a = x ∨ a = r₁ ∨ a = r₂ <;> by_cases hb2 : b = x ∨ b = r₁ ∨ b = r₂
    · rcases ha2 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hnxr1 hadj
      · exact hnxr2 hadj
      · exact hnxr1 (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
      · exact hnr12 hadj
      · exact hnxr2 (G.symm.symm _ _ hadj)
      · exact hnr12 (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
    · simp only [ha2, hb2, ↓reduceDIte] at heq
      have := Fin.mk.inj heq; have := (cNx ⟨b, hmem_Nx b hb hb2⟩).2; omega
    · simp only [ha2, hb2, ↓reduceDIte] at heq
      have := Fin.mk.inj heq; have := (cNx ⟨a, hmem_Nx a ha ha2⟩).2; omega
    · simp only [ha2, hb2, ↓reduceDIte] at heq
      exact cNx.valid (v := ⟨a, hmem_Nx a ha ha2⟩) (w := ⟨b, hmem_Nx b hb hb2⟩) hadj (Fin.ext (Fin.mk.inj heq))
  -- Extract Q = N \ Nu = {q₁, q₂} and P = N \ Nw = {p₁, p₂}
  have hQ2 : (N \ Nu).card = 2 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hN7, hNu5]
  have hP2 : (N \ Nw).card = 2 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hN7, hNw5]
  rcases Finset.card_eq_two.mp hQ2 with ⟨q₁, q₂, hq12, hQeq⟩
  rcases Finset.card_eq_two.mp hP2 with ⟨p₁, p₂, hp12, hPeq⟩
  by_cases hq_nadj : ¬ G.Adj q₁ q₂
  · exact hcol_of_nonedge u w q₁ q₂ huM hwM huw_ne hNu5 Finset.inter_subset_left hQeq hq_nadj
  by_cases hp_nadj : ¬ G.Adj p₁ p₂
  · exact hcol_of_nonedge w u p₁ p₂ hwM huM huw_ne.symm hNw5 Finset.inter_subset_right hPeq hp_nadj
  push Not at hq_nadj hp_nadj
  -- Both q₁ ~ q₂ and p₁ ~ p₂! Now N.erase q₁ OR N.erase q₂ MUST be 2-colorable!
  have hq1_sd : q₁ ∈ N \ Nu := by rw [hQeq]; simp
  have hq2_sd : q₂ ∈ N \ Nu := by rw [hQeq]; simp
  have hq1N : q₁ ∈ N := (Finset.mem_sdiff.mp hq1_sd).1
  have hq2N : q₂ ∈ N := (Finset.mem_sdiff.mp hq2_sd).1
  have hnuq1 : ¬ G.Adj u q₁ := fun h => (Finset.mem_sdiff.mp hq1_sd).2
    (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u q₁).mpr h, hq1N⟩)
  have hnuq2 : ¬ G.Adj u q₂ := fun h => (Finset.mem_sdiff.mp hq2_sd).2
    (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u q₂).mpr h, hq2N⟩)
  have hcol_of_bip : ∀ q : V, q ∈ N → ¬ G.Adj u q →
      Nonempty ((G.induce ((N.erase q : Finset V) : Set V)).Coloring (Fin 2)) →
      Nonempty (G.Coloring (Fin 4)) := by
    intro q hqN hnuq ⟨cN⟩
    apply colorable_succ_of_indep_sdiff (I := {v, w}) (by
      intro a ha b hb hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hvw_nadj hadj
      · exact hvw_nadj (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj)
    have hmem_Ner : ∀ z : V, z ∈ Finset.univ \ ({v, w} : Finset V) →
        ¬ (z = u ∨ z = q) → z ∈ N.erase q := by
      intro z hzS hz
      have hz_not := (Finset.mem_sdiff.mp hzS).2
      have hzN : z ∈ N := by
        by_contra hnN
        have hzM : z ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hz_not (by simp [h]), fun h => hnN ((SimpleGraph.mem_neighborFinset G v _).mpr h)⟩
        rw [hMeq] at hzM; simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
        rcases hzM with h | h; exact hz (Or.inl h); exact hz_not (by simp [h])
      exact Finset.mem_erase.mpr ⟨fun h => hz (Or.inr h), hzN⟩
    refine ⟨mkColoring (fun z =>
      if hz : z.1 = u ∨ z.1 = q then ⟨2, by omega⟩
      else ⟨(cN ⟨z.1, hmem_Ner z.1 z.2 hz⟩).1, by omega⟩) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj heq
    dsimp only at hadj heq
    by_cases ha2 : a = u ∨ a = q <;> by_cases hb2 : b = u ∨ b = q
    · rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hnuq hadj
      · exact hnuq (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
    · simp only [ha2, hb2, ↓reduceDIte] at heq; have := Fin.mk.inj heq; have := (cN ⟨b, hmem_Ner b hb hb2⟩).2; omega
    · simp only [ha2, hb2, ↓reduceDIte] at heq; have := Fin.mk.inj heq; have := (cN ⟨a, hmem_Ner a ha ha2⟩).2; omega
    · simp only [ha2, hb2, ↓reduceDIte] at heq
      exact cN.valid (v := ⟨a, hmem_Ner a ha ha2⟩) (w := ⟨b, hmem_Ner b hb hb2⟩) hadj (Fin.ext (Fin.mk.inj heq))
  by_cases hb1 : Nonempty ((G.induce ((N.erase q₁ : Finset V) : Set V)).Coloring (Fin 2))
  · exact hcol_of_bip q₁ hq1N hnuq1 hb1
  by_cases hb2 : Nonempty ((G.induce ((N.erase q₂ : Finset V) : Set V)).Coloring (Fin 2))
  · exact hcol_of_bip q₂ hq2N hnuq2 hb2
  -- Neither N.erase q₁ nor N.erase q₂ is 2-colorable => BOTH q₂ and q₁ have ≥ 2 neighbors in Nu ∩ Nw!
  -- Contradicts q₁ ~ q₂ + |Nu ∩ Nw| = 3 + triangle-free N!
  exfalso
  have hp1_in : p₁ ∈ N \ Nw := by rw [hPeq]; simp
  have hp2_in : p₂ ∈ N \ Nw := by rw [hPeq]; simp
  have hp1_Nu : p₁ ∈ Nu := by
    have h1 := (Finset.mem_sdiff.mp hp1_in).1
    rw [← hNuNw_eq_N, Finset.mem_union] at h1
    rcases h1 with h | h; exact h; exact absurd h (Finset.mem_sdiff.mp hp1_in).2
  have hp2_Nu : p₂ ∈ Nu := by
    have h1 := (Finset.mem_sdiff.mp hp2_in).1
    rw [← hNuNw_eq_N, Finset.mem_union] at h1
    rcases h1 with h | h; exact h; exact absurd h (Finset.mem_sdiff.mp hp2_in).2
  have htwo_in_I3 : ∀ q q' : V, q ∈ N → q' ∈ N → q ≠ q' → N \ Nu = {q, q'} →
      ¬ Nonempty ((G.induce ((N.erase q : Finset V) : Set V)).Coloring (Fin 2)) →
      2 ≤ (G.neighborFinset q' ∩ (Nu ∩ Nw)).card := by
    intro q q' hqN hq'N hqq' hQ' hnotbip
    have h6 : Fintype.card ↥((N.erase q : Finset V) : Set V) = 6 := by
      rw [card_coe_set', Finset.card_erase_of_mem hqN, hN7]
    have hnoK3_er : ¬ HasClique (G.induce ((N.erase q : Finset V) : Set V)) 3 := by
      rintro ⟨K, hKclq, hK3⟩
      rcases Finset.card_eq_three.mp hK3 with ⟨a, b, c, hab, hac, hbc, hKeq⟩
      exact hnoK3_N a.1 (Finset.mem_of_mem_erase a.2) b.1 (Finset.mem_of_mem_erase b.2)
        c.1 (Finset.mem_of_mem_erase c.2)
        ⟨hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hab,
         hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hac,
         hKclq (by rw [hKeq]; simp) (by rw [hKeq]; simp) hbc⟩
    rcases triangle_free_6_two_col_or_c5_clone hnoK3_er h6 with hbip | ⟨f5, _, hf5_inj, _, hf5_adj, _, _, _⟩
    · exact absurd hbip hnotbip
    · let C5 : Finset V := (Finset.univ : Finset (Fin 5)).image (fun i => (f5 i).1)
      have hC5_card : C5.card = 5 := by
        rw [Finset.card_image_of_injective _ (fun i j h => hf5_inj (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
      have hC5_sub : C5 ⊆ N.erase q := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact (f5 i).2
      -- C5 ∩ (Nu ∩ Nw) has card ≤ 2 (α(C5) = 2), so C5 \ (Nu ∩ Nw) has card ≥ 3!
      have hC5_I3_le2 : (C5 ∩ (Nu ∩ Nw)).card ≤ 2 := by
        by_contra hgt; have hge3 : 3 ≤ (C5 ∩ (Nu ∩ Nw)).card := by omega
        rcases Finset.exists_subset_card_eq hge3 with ⟨K3, hK3sub, hK3c⟩
        rcases Finset.card_eq_three.mp hK3c with ⟨a, b, c, hab, hac, hbc, hK3eq⟩
        have haK := hK3sub (by rw [hK3eq]; simp : a ∈ K3)
        have hbK := hK3sub (by rw [hK3eq]; simp : b ∈ K3)
        have hcK := hK3sub (by rw [hK3eq]; simp : c ∈ K3)
        rcases Finset.mem_image.mp (Finset.mem_inter.mp haK).1 with ⟨ia, _, hia⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hbK).1 with ⟨ib, _, hib⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hcK).1 with ⟨ic, _, hic⟩
        have h1 : ia ≠ ib := fun h => hab (hia.symm.trans (by rw [h, hib]))
        have h2 : ia ≠ ic := fun h => hac (hia.symm.trans (by rw [h, hic]))
        have h3 : ib ≠ ic := fun h => hbc (hib.symm.trans (by rw [h, hic]))
        have n1 : ¬ c5Adj ia ib := fun h => hI3_ind a (Finset.mem_inter.mp haK).2 b (Finset.mem_inter.mp hbK).2 (hia ▸ hib ▸ (hf5_adj ia ib).mpr h)
        have n2 : ¬ c5Adj ia ic := fun h => hI3_ind a (Finset.mem_inter.mp haK).2 c (Finset.mem_inter.mp hcK).2 (hia ▸ hic ▸ (hf5_adj ia ic).mpr h)
        have n3 : ¬ c5Adj ib ic := fun h => hI3_ind b (Finset.mem_inter.mp hbK).2 c (Finset.mem_inter.mp hcK).2 (hib ▸ hic ▸ (hf5_adj ib ic).mpr h)
        exact c5_no_I3 ia ib ic h1 h2 h3 n1 n2 n3
      -- Meanwhile (N.erase q) \ (Nu ∩ Nw) = {p₁, p₂, q'} (size 3)!
      have hRest_eq : (N.erase q) \ (Nu ∩ Nw) = {p₁, p₂, q'} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzq, hzN⟩, hznot⟩
          by_cases hzNu : z ∈ Nu
          · have hzNw : z ∉ Nw := fun h => hznot ⟨hzNu, h⟩
            have : z ∈ N \ Nw := Finset.mem_sdiff.mpr ⟨hzN, hzNw⟩
            rw [hPeq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          · have : z ∈ N \ Nu := Finset.mem_sdiff.mpr ⟨hzN, hzNu⟩
            rw [hQ'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl; exact absurd rfl hzq; exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | hz)
          · refine ⟨⟨fun h => (Finset.mem_sdiff.mp (by rw [hQ']; simp : q ∈ N \ Nu)).2 (h ▸ hp1_Nu),
              (Finset.mem_sdiff.mp hp1_in).1⟩, fun h => (Finset.mem_sdiff.mp hp1_in).2 h.2⟩
          · refine ⟨⟨fun h => (Finset.mem_sdiff.mp (by rw [hQ']; simp : q ∈ N \ Nu)).2 (h ▸ hp2_Nu),
              (Finset.mem_sdiff.mp hp2_in).1⟩, fun h => (Finset.mem_sdiff.mp hp2_in).2 h.2⟩
          · rw [hz]
            exact ⟨⟨hqq'.symm, hq'N⟩, fun h => (Finset.mem_sdiff.mp (by rw [hQ']; simp : q' ∈ N \ Nu)).2 h.1⟩
      have hC5_sdiff_sub : C5 \ (Nu ∩ Nw) ⊆ {p₁, p₂, q'} := by
        rw [← hRest_eq]; exact Finset.sdiff_subset_sdiff hC5_sub (Finset.Subset.refl _)
      have hC5_sdiff_ge3 : 3 ≤ (C5 \ (Nu ∩ Nw)).card := by
        have := Finset.card_sdiff_add_card_inter C5 (Nu ∩ Nw); omega
      have h3card : ({p₁, p₂, q'} : Finset V).card = 3 := by
        have hq'notNu : q' ∉ Nu := (Finset.mem_sdiff.mp (by rw [hQ']; simp : q' ∈ N \ Nu)).2
        have hp1q' : p₁ ≠ q' := fun h => hq'notNu (h ▸ hp1_Nu)
        have hp2q' : p₂ ≠ q' := fun h => hq'notNu (h ▸ hp2_Nu)
        rw [Finset.card_insert_of_notMem (by simp [hp12, hp1q']),
          Finset.card_insert_of_notMem (by simp [hp2q']),
          Finset.card_singleton]
      have hC5_sdiff_eq : C5 \ (Nu ∩ Nw) = {p₁, p₂, q'} :=
        Finset.eq_of_subset_of_card_le hC5_sdiff_sub (by omega)
      -- Thus p₁, p₂, q' ALL lie in C5, and the other 2 vertices of C5 lie in Nu ∩ Nw!
      have hp1C : p₁ ∈ C5 := (Finset.mem_sdiff.mp (by rw [hC5_sdiff_eq]; simp)).1
      have hp2C : p₂ ∈ C5 := (Finset.mem_sdiff.mp (by rw [hC5_sdiff_eq]; simp)).1
      have hq'C : q' ∈ C5 := (Finset.mem_sdiff.mp (by rw [hC5_sdiff_eq]; simp)).1
      rcases Finset.mem_image.mp hp1C with ⟨ip1, _, hip1⟩
      rcases Finset.mem_image.mp hp2C with ⟨ip2, _, hip2⟩
      rcases Finset.mem_image.mp hq'C with ⟨iq', _, hiq'⟩
      have hne_p1p2 : ip1 ≠ ip2 := fun h => hp12 (hip1.symm.trans (by rw [h, hip2]))
      have hne_p1q : ip1 ≠ iq' := fun h => (Finset.mem_sdiff.mp (by rw [hQ']; simp : q' ∈ N \ Nu)).2
        ((hip1.symm.trans (by rw [h, hiq'])) ▸ hp1_Nu)
      have hne_p2q : ip2 ≠ iq' := fun h => (Finset.mem_sdiff.mp (by rw [hQ']; simp : q' ∈ N \ Nu)).2
        ((hip2.symm.trans (by rw [h, hiq'])) ▸ hp2_Nu)
      have hadj_p1p2 : c5Adj ip1 ip2 := (hf5_adj ip1 ip2).mp (show G.Adj (f5 ip1).1 (f5 ip2).1 by rw [hip1, hip2]; exact hp_nadj)
      have hother_in_I3 : ∀ j : Fin 5, j ≠ ip1 → j ≠ ip2 → j ≠ iq' → (f5 j).1 ∈ Nu ∩ Nw := by
        intro j hj1 hj2 hjq
        by_contra hnI
        have : (f5 j).1 ∈ C5 \ (Nu ∩ Nw) := Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hnI⟩
        rw [hC5_sdiff_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact hj1 (hf5_inj (Subtype.ext (h.trans hip1.symm)))
        · exact hj2 (hf5_inj (Subtype.ext (h.trans hip2.symm)))
        · exact hjq (hf5_inj (Subtype.ext (h.trans hiq'.symm)))
      have hother_nadj : ∀ j₁ j₂ : Fin 5, j₁ ≠ ip1 → j₁ ≠ ip2 → j₁ ≠ iq' →
          j₂ ≠ ip1 → j₂ ≠ ip2 → j₂ ≠ iq' → ¬ c5Adj j₁ j₂ := by
        intro j₁ j₂ h11 h12 h1q h21 h22 h2q hadj
        exact hI3_ind (f5 j₁).1 (hother_in_I3 j₁ h11 h12 h1q) (f5 j₂).1 (hother_in_I3 j₂ h21 h22 h2q)
          ((hf5_adj j₁ j₂).mpr hadj)
      have hnb := c5_adj_pair_leaves_q_nbrs ip1 ip2 iq' hne_p1p2 hne_p1q hne_p2q hadj_p1p2 hother_nadj
      have hsub2 : ({(f5 (iq' + 1)).1, (f5 (iq' + 4)).1} : Finset V) ⊆ G.neighborFinset q' ∩ (Nu ∩ Nw) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G q' _).mpr ?_,
            hother_in_I3 (iq' + 1) hnb.1.1 hnb.1.2.1 hnb.1.2.2⟩
          rw [← hiq']; exact (hf5_adj iq' (iq' + 1)).mpr (c5_adj_succ1 iq')
        · refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G q' _).mpr ?_,
            hother_in_I3 (iq' + 4) hnb.2.1 hnb.2.2.1 hnb.2.2.2⟩
          rw [← hiq']; exact (hf5_adj iq' (iq' + 4)).mpr (c5_adj_succ4 iq')
      have hne14 : (f5 (iq' + 1)).1 ≠ (f5 (iq' + 4)).1 := fun h =>
        c5_succ1_ne_succ4 iq' (hf5_inj (Subtype.ext h))
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem (by simp [hne14]), Finset.card_singleton] at hle
      exact hle
  have hc2 : 2 ≤ (G.neighborFinset q₂ ∩ (Nu ∩ Nw)).card :=
    htwo_in_I3 q₁ q₂ hq1N hq2N hq12 hQeq hb1
  have hc1 : 2 ≤ (G.neighborFinset q₁ ∩ (Nu ∩ Nw)).card :=
    htwo_in_I3 q₂ q₁ hq2N hq1N hq12.symm (by rw [hQeq]; ext z; simp [or_comm]) hb2
  -- Since q₁ ~ q₂ and N is triangle-free, (N(q₁) ∩ I₃) and (N(q₂) ∩ I₃) are DISJOINT subsets of I₃ (size 3)!
  have hdisj : Disjoint (G.neighborFinset q₁ ∩ (Nu ∩ Nw)) (G.neighborFinset q₂ ∩ (Nu ∩ Nw)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzN : z ∈ N := (Finset.mem_inter.mp (Finset.mem_inter.mp hz1).2).1 |> fun h => (Finset.mem_inter.mp h).2
    exact hnoK3_N q₁ hq1N q₂ hq2N z hzN
      ⟨hq_nadj, (SimpleGraph.mem_neighborFinset G q₁ z).mp (Finset.mem_inter.mp hz1).1,
       (SimpleGraph.mem_neighborFinset G q₂ z).mp (Finset.mem_inter.mp hz2).1⟩
  have hle3 : ((G.neighborFinset q₁ ∩ (Nu ∩ Nw)) ∪ (G.neighborFinset q₂ ∩ (Nu ∩ Nw))).card ≤ 3 :=
    hI3_card ▸ Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  rw [Finset.card_union_of_disjoint hdisj] at hle3
  omega

/-! ### Degree Case `Δ = 6` on `10` Vertices (`maxdeg ≤ 6`) -/

/-- Helper: if `N` is `2`-colorable (`cN`), `a, b ∉ N` (`a ≠ b`), and every common neighbor of
`a, b` in `N` has the SAME `cN`-color (`0` or `1`), then `N ∪ {a, b}` is `3`-colorable! -/
lemma three_col_of_bip_and_common_in_side {G : SimpleGraph V}
    {N : Finset V} {a b : V} (_ha : a ∉ N) (_hb : b ∉ N) (_hab : a ≠ b)
    (cN : (G.induce (N : Set V)).Coloring (Fin 2))
    (hside : (∀ u (hu : u ∈ N), G.Adj a u → G.Adj b u → cN ⟨u, hu⟩ = 0) ∨
             (∀ u (hu : u ∈ N), G.Adj a u → G.Adj b u → cN ⟨u, hu⟩ = 1)) :
    Nonempty ((G.induce ((insert a (insert b N) : Finset V) : Set V)).Coloring (Fin 3)) := by
  -- Color the side containing X_ab with color 2, and split the other side between a (color 0) and b (color 1)!
  let s : Fin 2 := if ∀ u (hu : u ∈ N), G.Adj a u → G.Adj b u → cN ⟨u, hu⟩ = 0 then 0 else 1
  have hs : ∀ u (hu : u ∈ N), G.Adj a u → G.Adj b u → cN ⟨u, hu⟩ = s := by
    dsimp only [s]
    split_ifs with h0
    · exact h0
    · rcases hside with h | h; exact absurd h h0; exact h
  let col : ↥((insert a (insert b N) : Finset V) : Set V) → Fin 3 := fun z =>
    if z.1 = a then 0
    else if z.1 = b then 1
    else if hzN : z.1 ∈ N then
      if cN ⟨z.1, hzN⟩ = s then 2
      else if ¬ G.Adj a z.1 then 0
      else 1
    else 2
  have hcol_def : ∀ z, col z =
      if z.1 = a then 0
      else if z.1 = b then 1
      else if hzN : z.1 ∈ N then
        if cN ⟨z.1, hzN⟩ = s then 2
        else if ¬ G.Adj a z.1 then 0
        else 1
      else 2 := fun _ => rfl
  have hz_mem_N : ∀ z : ↥((insert a (insert b N) : Finset V) : Set V), z.1 ≠ a → z.1 ≠ b → z.1 ∈ N := by
    intro z hza hzb
    have h1 := z.2
    simp only [Finset.mem_coe, Finset.mem_insert] at h1
    rcases h1 with h | h | h
    · exact absurd h hza
    · exact absurd h hzb
    · exact h
  refine ⟨mkColoring col ?_⟩
  intro x y hadj heq
  change G.Adj x.1 y.1 at hadj
  have h0 : ∀ z, col z = 0 → z.1 = a ∨ ∃ hz : z.1 ∈ N, cN ⟨z.1, hz⟩ ≠ s ∧ ¬ G.Adj a z.1 := by
    intro z hcz; rw [hcol_def] at hcz
    by_cases hza : z.1 = a; · exact Or.inl hza
    by_cases hzb : z.1 = b
    · simp only [hza, ↓reduceIte] at hcz; simp only [hzb, ↓reduceIte] at hcz; contradiction
    have hzN := hz_mem_N z hza hzb
    simp only [hza, hzb, hzN, ↓reduceIte, ↓reduceDIte] at hcz
    by_cases hcs : cN ⟨z.1, hzN⟩ = s; · simp only [hcs, ↓reduceIte] at hcz; contradiction
    by_cases hna : ¬ G.Adj a z.1; · exact Or.inr ⟨hzN, hcs, hna⟩
    simp only [hcs, hna, ↓reduceIte] at hcz; contradiction
  have h1 : ∀ z, col z = 1 → z.1 = b ∨ ∃ hz : z.1 ∈ N, cN ⟨z.1, hz⟩ ≠ s ∧ G.Adj a z.1 := by
    intro z hcz; rw [hcol_def] at hcz
    by_cases hza : z.1 = a; · simp only [hza, ↓reduceIte] at hcz; contradiction
    by_cases hzb : z.1 = b; · exact Or.inl hzb
    have hzN := hz_mem_N z hza hzb
    simp only [hza, hzb, hzN, ↓reduceIte, ↓reduceDIte] at hcz
    by_cases hcs : cN ⟨z.1, hzN⟩ = s; · simp only [hcs, ↓reduceIte] at hcz; contradiction
    by_cases hna : ¬ G.Adj a z.1; · simp only [hcs, hna, ↓reduceIte] at hcz; contradiction
    exact Or.inr ⟨hzN, hcs, not_not.mp hna⟩
  have h2 : ∀ z, col z = 2 → ∃ hz : z.1 ∈ N, cN ⟨z.1, hz⟩ = s := by
    intro z hcz; rw [hcol_def] at hcz
    by_cases hza : z.1 = a; · simp only [hza, ↓reduceIte] at hcz; contradiction
    by_cases hzb : z.1 = b
    · simp only [hza, ↓reduceIte] at hcz; simp only [hzb, ↓reduceIte] at hcz; contradiction
    have hzN := hz_mem_N z hza hzb
    simp only [hza, hzb, hzN, ↓reduceIte, ↓reduceDIte] at hcz
    by_cases hcs : cN ⟨z.1, hzN⟩ = s; · exact ⟨hzN, hcs⟩
    by_cases hna : ¬ G.Adj a z.1 <;> simp only [hcs, hna, ↓reduceIte] at hcz <;> contradiction
  have hne_s_eq : ∀ c₁ c₂ : Fin 2, c₁ ≠ s → c₂ ≠ s → c₁ = c₂ := by
    intro c₁ c₂ h1' h2'
    have haux : ∀ a b c : Fin 2, b ≠ a → c ≠ a → b = c := by decide
    exact haux s c₁ c₂ h1' h2'
  have hc : ∃ k : Fin 3, col x = k ∧ col y = k := ⟨col x, rfl, heq.symm⟩
  rcases hc with ⟨k, hcx, hcy⟩
  fin_cases k
  · rcases h0 x hcx with hxa | ⟨hxN, hxns, hnax⟩ <;> rcases h0 y hcy with hya | ⟨hyN, hyns, hnay⟩
    · rw [hxa, hya] at hadj; exact G.loopless.irrefl a hadj
    · rw [hxa] at hadj; exact hnay hadj
    · rw [hya] at hadj; exact hnax (G.symm.symm _ _ hadj)
    · exact cN.valid (v := ⟨x.1, hxN⟩) (w := ⟨y.1, hyN⟩) hadj (hne_s_eq _ _ hxns hyns)
  · rcases h1 x hcx with hxb | ⟨hxN, hxns, hax⟩ <;> rcases h1 y hcy with hyb | ⟨hyN, hyns, hay⟩
    · rw [hxb, hyb] at hadj; exact G.loopless.irrefl b hadj
    · rw [hxb] at hadj; exact hyns (hs y.1 hyN hay hadj)
    · rw [hyb] at hadj; exact hxns (hs x.1 hxN hax (G.symm.symm _ _ hadj))
    · exact cN.valid (v := ⟨x.1, hxN⟩) (w := ⟨y.1, hyN⟩) hadj (hne_s_eq _ _ hxns hyns)
  · rcases h2 x hcx with ⟨hxN, hxs⟩
    rcases h2 y hcy with ⟨hyN, hys⟩
    exact cN.valid (v := ⟨x.1, hxN⟩) (w := ⟨y.1, hyN⟩) hadj (hxs.trans hys.symm)

omit [Fintype V] in
/-- Helper: given a `4`-coloring of `V` from a `3`-partition `P₀, P₁, P₂` of `N = G.neighborFinset v`,
with `{v, z}` in color `3`, `x` missing `P₀`, and `y` missing `P₁` (where `M(v) = {x, y, z}`). -/
lemma four_col_of_3part_and_miss {G : SimpleGraph V}
    {v x y z : V} {P₀ P₁ P₂ : Finset V}
    (hvz : ¬ G.Adj v z)
    (hpart : ∀ u : V, u = v ∨ u = x ∨ u = y ∨ u = z ∨ u ∈ P₀ ∨ u ∈ P₁ ∨ u ∈ P₂)
    (hP0 : ∀ p ∈ P₀, ∀ q ∈ P₀, ¬ G.Adj p q)
    (hP1 : ∀ p ∈ P₁, ∀ q ∈ P₁, ¬ G.Adj p q)
    (hP2 : ∀ p ∈ P₂, ∀ q ∈ P₂, ¬ G.Adj p q)
    (hxP0 : ∀ p ∈ P₀, ¬ G.Adj x p)
    (hyP1 : ∀ p ∈ P₁, ¬ G.Adj y p) :
    Nonempty (G.Coloring (Fin 4)) := by
  let col : V → Fin 4 := fun u =>
    if u = v ∨ u = z then 3
    else if u = x ∨ u ∈ P₀ then 0
    else if u = y ∨ u ∈ P₁ then 1
    else 2
  have hcol_def : ∀ u, col u =
      if u = v ∨ u = z then 3
      else if u = x ∨ u ∈ P₀ then 0
      else if u = y ∨ u ∈ P₁ then 1
      else 2 := fun _ => rfl
  refine ⟨mkColoring col ?_⟩
  intro p q hpq heq
  have h3 : ∀ u, col u = 3 → u = v ∨ u = z := by
    intro u hu; by_contra h; rw [hcol_def] at hu; simp only [h, ↓reduceIte] at hu
    by_cases h0 : u = x ∨ u ∈ P₀; · simp only [h0, ↓reduceIte] at hu; contradiction
    by_cases h1 : u = y ∨ u ∈ P₁ <;> simp only [h0, h1, ↓reduceIte] at hu <;> contradiction
  have h0 : ∀ u, col u = 0 → u = x ∨ u ∈ P₀ := by
    intro u hu; by_contra h; rw [hcol_def] at hu
    by_cases h3' : u = v ∨ u = z; · simp only [h3', ↓reduceIte] at hu; contradiction
    by_cases h1 : u = y ∨ u ∈ P₁ <;> simp only [h3', h, h1, ↓reduceIte] at hu <;> contradiction
  have h1 : ∀ u, col u = 1 → u = y ∨ u ∈ P₁ := by
    intro u hu; by_contra h; rw [hcol_def] at hu
    by_cases h3' : u = v ∨ u = z; · simp only [h3', ↓reduceIte] at hu; contradiction
    by_cases h0' : u = x ∨ u ∈ P₀; · simp only [h3', h0', ↓reduceIte] at hu; contradiction
    simp only [h3', h0', h, ↓reduceIte] at hu; contradiction
  have h2 : ∀ u, col u = 2 → u ∈ P₂ := by
    intro u hu; rw [hcol_def] at hu
    by_cases h3' : u = v ∨ u = z; · simp only [h3', ↓reduceIte] at hu; contradiction
    by_cases h0' : u = x ∨ u ∈ P₀; · simp only [h3', h0', ↓reduceIte] at hu; contradiction
    by_cases h1' : u = y ∨ u ∈ P₁; · simp only [h3', h0', h1', ↓reduceIte] at hu; contradiction
    rcases hpart u with rfl | rfl | rfl | rfl | h | h | h
    · exact absurd (Or.inl rfl) h3'
    · exact absurd (Or.inl rfl) h0'
    · exact absurd (Or.inl rfl) h1'
    · exact absurd (Or.inr rfl) h3'
    · exact absurd (Or.inr h) h0'
    · exact absurd (Or.inr h) h1'
    · exact h
  have hc : ∃ k : Fin 4, col p = k ∧ col q = k := ⟨col p, rfl, heq.symm⟩
  rcases hc with ⟨k, hcp, hcq⟩
  fin_cases k
  · rcases h0 p hcp with rfl | hp0 <;> rcases h0 q hcq with rfl | hq0
    · exact G.loopless.irrefl _ hpq
    · exact hxP0 q hq0 hpq
    · exact hxP0 p hp0 (G.symm.symm _ _ hpq)
    · exact hP0 p hp0 q hq0 hpq
  · rcases h1 p hcp with rfl | hp1 <;> rcases h1 q hcq with rfl | hq1
    · exact G.loopless.irrefl _ hpq
    · exact hyP1 q hq1 hpq
    · exact hyP1 p hp1 (G.symm.symm _ _ hpq)
    · exact hP1 p hp1 q hq1 hpq
  · exact hP2 p (h2 p hcp) q (h2 q hcq) hpq
  · rcases h3 p hcp with rfl | rfl <;> rcases h3 q hcq with rfl | rfl
    · exact G.loopless.irrefl _ hpq
    · exact hvz hpq
    · exact hvz (G.symm.symm _ _ hpq)
    · exact G.loopless.irrefl _ hpq


end TihanyDeg78

#print axioms TihanyDeg78.k4_free_10_deg_8
#print axioms TihanyDeg78.k4_free_10_deg_7

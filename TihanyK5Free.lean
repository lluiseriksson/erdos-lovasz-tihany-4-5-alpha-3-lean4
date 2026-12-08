import TihanyThreeSmall
import TihanyTen

/-!
# Chromatic Ceilings and Structural Rigidity of `(K₅, I₄)`-Free Graphs

This module proves the complete computer-free Erdős Book rigidity hierarchy for `(K₅, I₄)`-free
graphs (every finite simple graph `G` with `¬ HasClique G 5` and `AlphaLe G 3`):
1. `ramsey_5_3`: `R(5, 3) ≤ 14`.
2. `k5_free_le_10_not_five_colorable_is_c5_join_c5`: every `(K₅, I₄)`-free graph on `≤ 10` vertices
   with `χ(G) ≥ 6` has order `10` and is isomorphic to the complete join `C₅ + C₅`.
3. `k5_free_le_9_alpha_le_3_five_colorable`: every `(K₅, I₄)`-free graph on `≤ 9` vertices is
   `5`-colorable (sharp via `C₅ + C₅`).
4. `k5_free_le_12_alpha_le_3_six_colorable`: every `(K₅, I₄)`-free graph on `≤ 12` vertices is
   `6`-colorable (sharp via `\overline{C_{13}(1, 5)}`).
5. `k5_free_13_alpha_le_3_not_six_colorable_alpha_le_2`: **13-vertex Rigidity Theorem** — every
   `(K₅, I₄)`-free graph on `13` vertices with `χ(H) ≥ 7` satisfies `α(H) ≤ 2` and is `8`-regular
   (proved via the monochromaticity of `C₅`-independent sets in `C₅ \ {a} ≅ P₄`).
6. `k5_free_i3_free_13_sub10_five_colorable`: in every `(K₅, I₃)`-free graph `H` of order `13`,
   every `10`-vertex induced subgraph is `5`-colorable (via the double-counting bound `20 ≤ 12`
   in the `4`-regular complement `\overline{H}`).
7. `k5_free_le_16_alpha_le_3_seven_colorable`: every `(K₅, I₄)`-free graph on `≤ 16` vertices is
   `7`-colorable (via pigeonhole `3 · 5 = 15 > 13` on non-neighborhoods in `H`).
8. `k5_free_le_19_alpha_le_3_eight_colorable`: every `(K₅, I₄)`-free graph on `≤ 19` vertices is
   `8`-colorable.
-/

namespace TihanyK5Free

open SimpleGraph TihanyRamsey TihanyBookColoring TihanyNineAndFifteen TihanyJoinSplit
  GallaiCritical TihanySmall TihanyTen TihanyAlphaTwo TihanyThreeSmall

/-- **Ramsey bound `R(5, 3) ≤ 14`:** every graph on `≥ 14` vertices contains a `K₅` or an `I₃`. -/
theorem ramsey_5_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 14 ≤ Fintype.card V) : HasClique G 5 ∨ HasIndep G 3 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v⟩
  have hsum := card_neighbor_add_nonNeighbor G v
  by_cases hN : 9 ≤ (G.neighborFinset v).card
  · have hNcard : 9 ≤ Fintype.card (G.neighborFinset v : Set V) := by
      rw [card_coe_set]; exact hN
    rcases ramsey_4_3 (G.induce (G.neighborFinset v : Set V)) hNcard with hK4 | hI3
    · exact Or.inl (hasClique_succ_of_neighbor hK4)
    · exact Or.inr (hasIndep_of_induce hI3)
  · have hM : 5 ≤ (nonNeighborFinset G v).card := by omega
    have hMcard : 5 ≤ Fintype.card (nonNeighborFinset G v : Set V) := by
      rw [card_coe_set]; exact hM
    rcases ramsey_k_2 (G.induce (nonNeighborFinset G v : Set V)) hMcard with hK5 | hI2
    · exact Or.inl (hasClique_of_induce hK5)
    · exact Or.inr (hasIndep_succ_of_nonNeighbor hI2)

/-- Helper: in `C₅` (`c5Adj`), removing any vertex `i₀` leaves a `P₄` with a canonical `2`-coloring
such that every `C₅`-independent set inside `Fin 5 \ {i₀}` is monochromatic! -/
private def p4Col (i₀ j : Fin 5) : Fin 2 :=
  let d := (j.val + 5 - i₀.val) % 5
  if d == 1 || d == 3 then 0 else 1

private lemma p4Col_valid : ∀ i₀ j k : Fin 5, j ≠ i₀ → k ≠ i₀ → c5Adj j k →
    p4Col i₀ j ≠ p4Col i₀ k := by decide

private lemma c5_indep_with_a0_unique : ∀ a₀ i j : Fin 5,
    i ≠ a₀ → j ≠ a₀ → ¬ c5Adj a₀ i → ¬ c5Adj a₀ j → ¬ c5Adj i j → i = j := by decide

private lemma c5_indep_card_le_two (S : Finset (Fin 5))
    (hind : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ c5Adj i j) : S.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  have h3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → c5Adj a b ∨ c5Adj a c ∨ c5Adj b c := by decide
  rcases Finset.exists_subset_card_eq (show 3 ≤ S.card by omega) with ⟨T, hTS, hTcard⟩
  rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha : a ∈ S := hTS (by simp)
  have hb : b ∈ S := hTS (by simp)
  have hc : c ∈ S := hTS (by simp)
  rcases h3 a b c hab hac hbc with h | h | h
  · exact hind a ha b hb hab h
  · exact hind a ha c hc hac h
  · exact hind b hb c hc hbc h

private lemma c5_deg_two (i : Fin 5) : (Finset.univ.filter (fun j : Fin 5 => c5Adj i j)).card = 2 := by
  revert i; decide

private lemma c5_nondeg_two (i : Fin 5) :
    (Finset.univ.filter (fun j : Fin 5 => j ≠ i ∧ ¬ c5Adj i j)).card = 2 := by
  revert i; decide

private def c5ColWithSingleton (b₀ j : Fin 5) : Fin 3 :=
  if j = b₀ then 0 else if p4Col b₀ j = 0 then 1 else 2

private lemma c5ColWithSingleton_valid : ∀ b₀ j k : Fin 5, c5Adj j k →
    c5ColWithSingleton b₀ j ≠ c5ColWithSingleton b₀ k := by decide

private lemma c5ColWithSingleton_zero : ∀ b₀ j : Fin 5,
    c5ColWithSingleton b₀ j = 0 ↔ j = b₀ := by decide

/-- Helper: every triangle-free graph with `α(G) ≤ 3` is `3`-colorable (since `R(3, 4) = 9`,
`|V| ≤ 8`, and `triangle_free_le_8_three_colorable` applies). -/
lemma triangle_free_alpha_le_3_three_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnoK3 : ¬ HasClique G 3) (hα : AlphaLe G 3) :
    Nonempty (G.Coloring (Fin 3)) := by
  have hle8 : Fintype.card V ≤ 8 := by
    by_contra hgt
    rcases ramsey_3_4 G (by omega) with hK3 | hI4
    · exact hnoK3 hK3
    · exact not_hasIndep4_of_alphaLe3 hα hI4
  exact triangle_free_le_8_three_colorable hnoK3 hle8

/-- Helper: if `G` is not `k`-colorable and `S` is a subset with `G[V \ S]` `(k - 1)`-colorable
and `S` is independent, then `G` is `k`-colorable. (Contrapositive form: removing an independent
set drops `χ` by at most `1`.) -/
lemma colorable_succ_of_indep_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} {k : ℕ}
    (hI : G.IsIndepSet (I : Set V))
    (hcol : Nonempty ((G.induce ((Finset.univ \ I : Finset V) : Set V)).Coloring (Fin k))) :
    Nonempty (G.Coloring (Fin (k + 1))) := by
  classical
  rcases hcol with ⟨c⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v =>
    if hv : v ∈ I then ⟨k, Nat.lt_succ_self k⟩
    else ⟨(c ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).val,
      Nat.lt_succ_of_lt (c _).isLt⟩) ?_⟩
  intro u v huv
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact absurd huv (hI hu hv (G.ne_of_adj huv))
  · simp only [dif_pos hu, dif_neg hv, ne_eq, Fin.mk.injEq]
    have hlt := (c ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).isLt
    omega
  · simp only [dif_neg hu, dif_pos hv, ne_eq, Fin.mk.injEq]
    have hlt := (c ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).isLt
    omega
  · simp only [dif_neg hu, dif_neg hv, ne_eq, Fin.mk.injEq]
    intro heq
    exact c.valid (show (G.induce _).Adj ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ from huv) (Fin.ext heq)

/-- **Classification at `n ≤ 10`:** Every `(K₅, I₄)`-free graph on `≤ 10` vertices with `χ(G) ≥ 6`
has order exactly `10` and is a complete join `A + B` of two induced `C₅`'s! -/
theorem k5_free_le_10_not_five_colorable_is_c5_join_c5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnoK5 : ¬ HasClique G 5) (hα : AlphaLe G 3)
    (hcard : Fintype.card V ≤ 10) (hchi6 : ¬ Nonempty (G.Coloring (Fin 5))) :
    Fintype.card V = 10 ∧
    ∃ A : Finset V, IsJoinCut G A ∧ A.card = 5 ∧ (Finset.univ \ A).card = 5 ∧
      (∃ fA : Fin 5 → V, Function.Injective fA ∧ (∀ i, fA i ∈ A) ∧
        ∀ i j : Fin 5, G.Adj (fA i) (fA j) ↔ c5Adj i j) ∧
      (∃ fB : Fin 5 → V, Function.Injective fB ∧ (∀ i, fB i ∈ Finset.univ \ A) ∧
        ∀ i j : Fin 5, G.Adj (fB i) (fB j) ↔ c5Adj i j) := by
  classical
  rcases exists_critical_subgraph (k := 6) (by omega) hchi6 with ⟨U, hUcrit⟩
  have hUle10 : Fintype.card (U : Set V) ≤ 10 := by
    rw [card_coe_set]; exact le_trans (Finset.card_le_univ U) hcard
  have hUα : AlphaLe (G.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK5 : ¬ HasClique (G.induce (U : Set V)) 5 := fun h => hnoK5 (hasClique_of_induce h)
  -- Since |U| ≤ 10 = 2*6 - 2, Gallai yields a nontrivial join G[U] = A' + B' with a + b = 6!
  rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A', hAne, hBne, hjoin'⟩
  rcases isVertexCritical_join_parts (by omega) hUcrit hjoin' hAne hBne with
    ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
  set H := G.induce (U : Set V)
  -- Rule out all (a, b) with a + b = 6 except (3, 3) with both parts K₃-free of size 5!
  have hab33 : a = 3 ∧ b = 3 := by
    have rule_out : ∀ {P : Finset (U : Set V)} {p q : ℕ},
        IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = 6 → p < 3 →
        IsVertexCritical (H.induce (P : Set (U : Set V))) p →
        IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
        False := by
      intro P p q hjp hp1 hq1 hpq hplt hPcrit hQcrit
      have hp_cases : p = 1 ∨ p = 2 := by omega
      rcases hp_cases with rfl | rfl
      · obtain rfl : q = 5 := by omega
        have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK4 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 :=
          fun hQK4 => hUnoK5 (hasClique_join_add hjp hPK1 hQK4)
        have hPpos : 1 ≤ P.card := by
          rcases hPK1 with ⟨S, _, hSc⟩; rw [← card_coe_set]; exact hSc ▸ Finset.card_le_univ S
        have hQle9 : Fintype.card ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V)) ≤ 9 := by
          rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ]; omega
        exact hQcrit.1 (k4_free_le_9_four_colorable hQnoK4 hQle9)
      · obtain rfl : q = 4 := by omega
        have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK3 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 :=
          fun hQK3 => hUnoK5 (hasClique_join_add hjp hPK2 hQK3)
        exact hQcrit.1 (triangle_free_alpha_le_3_three_colorable hQnoK3 (TihanyRamsey.alphaLe_induce hUα _))
    by_contra hne
    by_cases ha3 : a < 3
    · exact rule_out hjoin' ha1 hb1 hab ha3 hAcrit hBcrit
    · have hb3 : b < 3 := by omega
      have hcompl_eq : Finset.univ \ (Finset.univ \ A') = A' := by ext x; simp
      have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A') : Finset (U : Set V)) : Set (U : Set V))) a := by
        rw [hcompl_eq]; exact hAcrit
      exact rule_out (isJoinCut_compl hjoin') hb1 ha1 (by omega) hb3 hBcrit hAcrit'
  rcases hab33 with ⟨rfl, rfl⟩
  -- Both A' and B' = univ \ A' have χ = 3, so both have ω ≥ 2; since ω(A') + ω(B') ≤ 4, both are K₃-free!
  have hAK2 : HasClique (H.induce (A' : Set (U : Set V))) 2 := by
    have hnot1 : ¬ Nonempty ((H.induce (A' : Set (U : Set V))).Coloring (Fin 1)) :=
      fun hc => hAcrit.1 (colorable_mono (by omega) hc)
    exact hasClique_of_chi_le_two (by omega) (by omega) hnot1
  have hBK2 : HasClique (H.induce ((Finset.univ \ A' : Finset (U : Set V)) : Set (U : Set V))) 2 := by
    have hnot1 : ¬ Nonempty ((H.induce ((Finset.univ \ A' : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin 1)) :=
      fun hc => hBcrit.1 (colorable_mono (by omega) hc)
    exact hasClique_of_chi_le_two (by omega) (by omega) hnot1
  have hAnoK3 : ¬ HasClique (H.induce (A' : Set (U : Set V))) 3 :=
    fun hAK3 => hUnoK5 (hasClique_join_add hjoin' hAK3 hBK2)
  have hBnoK3 : ¬ HasClique (H.induce ((Finset.univ \ A' : Finset (U : Set V)) : Set (U : Set V))) 3 :=
    fun hBK3 => hUnoK5 (hasClique_join_add hjoin' hAK2 hBK3)
  -- Since both are triangle-free and not 2-colorable, each has ≥ 5 vertices!
  have hAge5 : 5 ≤ A'.card := by
    by_contra hlt
    exact hAcrit.1 (triangle_free_le_4_two_colorable hAnoK3 (by rw [card_coe_set]; omega))
  have hBge5 : 5 ≤ (Finset.univ \ A').card := by
    by_contra hlt
    exact hBcrit.1 (triangle_free_le_4_two_colorable hBnoK3 (by rw [card_coe_set]; omega))
  have hsumAB : A'.card + (Finset.univ \ A').card = Fintype.card (U : Set V) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ]
    have := Finset.card_le_univ A'; omega
  have hUcard10 : Fintype.card (U : Set V) = 10 := by omega
  have hAcard5 : A'.card = 5 := by omega
  have hBcard5 : (Finset.univ \ A').card = 5 := by omega
  have hVcard10 : Fintype.card V = 10 := by
    have hle : Fintype.card (U : Set V) ≤ Fintype.card V := by
      rw [card_coe_set]; exact Finset.card_le_univ U
    omega
  have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by rw [← card_coe_set]; omega)
  -- Map A' back to V via Subtype.val
  let emb : (U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set A : Finset V := A'.map emb
  have hA_card : A.card = 5 := by rw [Finset.card_map, hAcard5]
  have hBA_card : (Finset.univ \ A).card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hVcard10, hA_card]
  have hjoin : IsJoinCut G A := by
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    have hvU : v ∈ U := hUuniv ▸ Finset.mem_univ v
    have hv'_notA' : (⟨v, hvU⟩ : (U : Set V)) ∉ A' := by
      intro hmem; exact hv (Finset.mem_map.mpr ⟨⟨v, hvU⟩, hmem, rfl⟩)
    exact hjoin' u' hu' ⟨v, hvU⟩ hv'_notA'
  -- Extract C₅ embeddings for A' and B' using triangle_free_5_two_col_or_c5!
  have hA_c5 := triangle_free_5_two_col_or_c5 hAnoK3 (by rw [card_coe_set]; exact hAcard5)
  rcases hA_c5 with hA2 | ⟨fA', hfA'inj, hfA'adj⟩
  · exact absurd hA2 hAcrit.1
  have hB_c5 := triangle_free_5_two_col_or_c5 hBnoK3 (by rw [card_coe_set]; exact hBcard5)
  rcases hB_c5 with hB2 | ⟨fB', hfB'inj, hfB'adj⟩
  · exact absurd hB2 hBcrit.1
  refine ⟨hVcard10, A, hjoin, hA_card, hBA_card, ?_, ?_⟩
  · refine ⟨fun i => (fA' i).1.1, ?_, ?_, ?_⟩
    · intro i j h; exact hfA'inj (Subtype.ext (Subtype.ext h))
    · intro i; exact Finset.mem_map.mpr ⟨(fA' i).1, (fA' i).2, rfl⟩
    · intro i j; exact hfA'adj i j
  · refine ⟨fun i => (fB' i).1.1, ?_, ?_, ?_⟩
    · intro i j h; exact hfB'inj (Subtype.ext (Subtype.ext h))
    · intro i
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_map.mp hmem with ⟨u', hu', hu'eq⟩
      have heq : u' = (fB' i).1 := Subtype.ext hu'eq
      rw [heq] at hu'
      exact (Finset.mem_sdiff.mp (fB' i).2).2 hu'
    · intro i j; exact hfB'adj i j

/-- **Theorem (`n ≤ 9` Ceiling):** Every `(K₅, I₄)`-free graph on `≤ 9` vertices is `5`-colorable. -/
theorem k5_free_le_9_alpha_le_3_five_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnoK5 : ¬ HasClique G 5) (hα : AlphaLe G 3)
    (hcard : Fintype.card V ≤ 9) : Nonempty (G.Coloring (Fin 5)) := by
  by_contra hno
  have h10 := (k5_free_le_10_not_five_colorable_is_c5_join_c5 hnoK5 hα (by omega) hno).1
  omega

/-- **Theorem (`n ≤ 12` Ceiling):** Every `(K₅, I₄)`-free graph on `≤ 12` vertices is `6`-colorable. -/
theorem k5_free_le_12_alpha_le_3_six_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnoK5 : ¬ HasClique G 5) (hα : AlphaLe G 3)
    (hcard : Fintype.card V ≤ 12) : Nonempty (G.Coloring (Fin 6)) := by
  classical
  by_contra hno
  rcases exists_critical_subgraph (k := 7) (by omega) hno with ⟨U, hUcrit⟩
  have hUle12 : Fintype.card (U : Set V) ≤ 12 := by
    rw [card_coe_set]; exact le_trans (Finset.card_le_univ U) hcard
  have hUα : AlphaLe (G.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK5 : ¬ HasClique (G.induce (U : Set V)) 5 := fun h => hnoK5 (hasClique_of_induce h)
  -- Since |U| ≤ 12 = 2*7 - 2, Gallai yields a nontrivial join G[U] = A + B with a + b = 7!
  rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A, hAne, hBne, hjoin⟩
  rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
    ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
  set H := G.induce (U : Set V)
  have rule_out : ∀ {P : Finset (U : Set V)} {p q : ℕ},
      IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = 7 → p ≤ q →
      IsVertexCritical (H.induce (P : Set (U : Set V))) p →
      IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
      False := by
    intro P p q hjp hp1 hq1 hpq hple hPcrit hQcrit
    have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hp_cases with rfl | rfl | rfl
    · obtain rfl : q = 6 := by omega
      have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
        hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
      have hQnoK4 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 :=
        fun hQK4 => hUnoK5 (hasClique_join_add hjp hPK1 hQK4)
      have hQle12 : Fintype.card ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V)) ≤ 12 := by
        rw [card_coe_set]; exact le_trans (Finset.card_le_univ _) hUle12
      exact hQcrit.1 (k4_free_le_12_five_colorable hQnoK4 hQle12)
    · obtain rfl : q = 5 := by omega
      have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
        hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
      have hQnoK3 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 :=
        fun hQK3 => hUnoK5 (hasClique_join_add hjp hPK2 hQK3)
      exact hQcrit.1 (colorable_mono (by omega)
        (triangle_free_alpha_le_3_three_colorable hQnoK3 (TihanyRamsey.alphaLe_induce hUα _)))
    · obtain rfl : q = 4 := by omega
      by_cases hPK3 : HasClique (H.induce (P : Set (U : Set V))) 3
      · have hQnoK2 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 2 :=
          fun hQK2 => hUnoK5 (hasClique_join_add hjp hPK3 hQK2)
        have hQ1 : Nonempty ((H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin 1)) := by
          by_contra hnot1
          exact hQnoK2 (hasClique_of_chi_le_two (by omega) (by omega) hnot1)
        exact hQcrit.1 (colorable_mono (by omega) hQ1)
      · have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 := by
          have hnot1 : ¬ Nonempty ((H.induce (P : Set (U : Set V))).Coloring (Fin 1)) :=
            fun hc => hPcrit.1 (colorable_mono (by omega) hc)
          exact hasClique_of_chi_le_two (by omega) (by omega) hnot1
        have hQnoK3 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 :=
          fun hQK3 => hUnoK5 (hasClique_join_add hjp hPK2 hQK3)
        exact hQcrit.1 (triangle_free_alpha_le_3_three_colorable hQnoK3 (TihanyRamsey.alphaLe_induce hUα _))
  by_cases hle : a ≤ b
  · exact rule_out hjoin ha1 hb1 hab hle hAcrit hBcrit
  · have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
    have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
      rw [hcompl_eq]; exact hAcrit
    exact rule_out (isJoinCut_compl hjoin) hb1 ha1 (by omega) (by omega) hBcrit hAcrit'

/-- **Theorem (`n = 13` Rigidity Theorem):** Every `(K₅, I₄)`-free graph `H` on `13` vertices
with `χ(H) ≥ 7` satisfies `α(H) ≤ 2` (and is consequently `8`-regular!). -/
theorem k5_free_13_alpha_le_3_not_six_colorable_alpha_le_2 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hnoK5 : ¬ HasClique H 5) (hα : AlphaLe H 3) (hcard : Fintype.card V = 13)
    (hchi7 : ¬ Nonempty (H.Coloring (Fin 6))) :
    AlphaLe H 2 ∧ ∀ v : V, H.degree v = 8 := by
  classical
  -- Step 1: Prove AlphaLe H 2 by contradiction (assume H contains an I₃ = J = {u₁, u₂, u₃})!
  have hα2 : AlphaLe H 2 := by
    intro I hIind
    by_contra hgt; push Not at hgt
    have hIcard3 : I.card = 3 := by have := hα I hIind; omega
    -- Let W = univ \ I (size 10). Since H is not 6-colorable, W is not 5-colorable!
    set W : Finset V := Finset.univ \ I
    have hWcard : W.card = 10 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcard, hIcard3]
    have hWchi6 : ¬ Nonempty ((H.induce (W : Set V)).Coloring (Fin 5)) :=
      fun hc => hchi7 (colorable_succ_of_indep_sdiff hIind hc)
    have hWα : AlphaLe (H.induce (W : Set V)) 3 := TihanyRamsey.alphaLe_induce hα W
    have hWnoK5 : ¬ HasClique (H.induce (W : Set V)) 5 := fun h => hnoK5 (hasClique_of_induce h)
    -- By the 10-vertex classification, W = A + B with A ≅ C₅ and B ≅ C₅!
    rcases k5_free_le_10_not_five_colorable_is_c5_join_c5 hWnoK5 hWα (by rw [card_coe_set]; omega) hWchi6 with
      ⟨_, A', hjoinW, _, _, ⟨fA', hfA'inj, hfA'mem, hfA'adj⟩, ⟨fB', hfB'inj, hfB'mem, hfB'adj⟩⟩
    let embW : (W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    set A : Finset V := A'.map embW
    set B : Finset V := (Finset.univ \ A').map embW
    let fA : Fin 5 → V := fun i => (fA' i).1
    let fB : Fin 5 → V := fun i => (fB' i).1
    have hfA_inj : Function.Injective fA := fun i j h => hfA'inj (Subtype.ext h)
    have hfB_inj : Function.Injective fB := fun i j h => hfB'inj (Subtype.ext h)
    have hfA_mem : ∀ i, fA i ∈ A := fun i => Finset.mem_map.mpr ⟨fA' i, hfA'mem i, rfl⟩
    have hfB_mem : ∀ i, fB i ∈ B := fun i => Finset.mem_map.mpr ⟨fB' i, hfB'mem i, rfl⟩
    have hfA_adj : ∀ i j, H.Adj (fA i) (fA j) ↔ c5Adj i j := hfA'adj
    have hfB_adj : ∀ i j, H.Adj (fB i) (fB j) ↔ c5Adj i j := hfB'adj
    have hAB_adj : ∀ i j : Fin 5, H.Adj (fA i) (fB j) := by
      intro i j
      exact hjoinW (fA' i) (hfA'mem i) (fB' j) (Finset.mem_sdiff.mp (hfB'mem j)).2
    have hA_eq_img : A = Finset.univ.image fA := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfA_mem i
      · rw [Finset.card_image_of_injective _ hfA_inj, Finset.card_univ, Fintype.card_fin, Finset.card_map]
        have hA'c : A'.card = 5 := by
          have := Finset.card_image_of_injective Finset.univ hfA'inj
          have hsub : Finset.univ.image fA' ⊆ A' := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfA'mem i
          have h5 : 5 ≤ A'.card := by
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hfA'inj, Finset.card_univ, Fintype.card_fin] at hle
            exact hle
          have hB5 : 5 ≤ (Finset.univ \ A').card := by
            have hsubB : Finset.univ.image fB' ⊆ Finset.univ \ A' := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfB'mem i
            have := Finset.card_le_card hsubB
            rw [Finset.card_image_of_injective _ hfB'inj, Finset.card_univ, Fintype.card_fin] at this
            exact this
          have hsum : A'.card + (Finset.univ \ A').card = 10 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ, card_coe_set, hWcard]
            have := Finset.card_le_univ A'; omega
          omega
        omega
    have hB_eq_img : B = Finset.univ.image fB := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfB_mem i
      · rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_univ, Fintype.card_fin, Finset.card_map]
        have hsubA : Finset.univ.image fA' ⊆ A' := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfA'mem i
        have hA5 : 5 ≤ A'.card := by
          have := Finset.card_le_card hsubA
          rw [Finset.card_image_of_injective _ hfA'inj, Finset.card_univ, Fintype.card_fin] at this
          exact this
        have hsum : A'.card + (Finset.univ \ A').card = 10 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ, card_coe_set, hWcard]
          have := Finset.card_le_univ A'; omega
        omega
    have hW_part : ∀ x ∈ W, x ∈ A ∨ x ∈ B := by
      intro x hx
      by_cases hA' : (⟨x, hx⟩ : (W : Set V)) ∈ A'
      · exact Or.inl (Finset.mem_map.mpr ⟨⟨x, hx⟩, hA', rfl⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA'⟩, rfl⟩)
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      rcases Finset.mem_map.mp hxA with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hxB with ⟨b', hb', hba⟩
      have heq : b' = a' := Subtype.ext hba
      rw [heq] at hb'
      exact (Finset.mem_sdiff.mp hb').2 ha'
    have hIA_disj : Disjoint I A := by
      rw [Finset.disjoint_left]; intro x hxI hxA
      rcases Finset.mem_map.mp hxA with ⟨a', _, rfl⟩
      exact (Finset.mem_sdiff.mp a'.2).2 hxI
    have hIB_disj : Disjoint I B := by
      rw [Finset.disjoint_left]; intro x hxI hxB
      rcases Finset.mem_map.mp hxB with ⟨b', _, rfl⟩
      exact (Finset.mem_sdiff.mp b'.2).2 hxI
    -- Key K₅-freeness dichotomy: for every u ∈ I, either N_A(u) is indep in A (type A) or N_B(u) is indep in B (type B)!
    let isTypeA : V → Prop := fun u => ∀ i j : Fin 5, H.Adj u (fA i) → H.Adj u (fA j) → ¬ c5Adj i j
    let isTypeB : V → Prop := fun u => ∀ i j : Fin 5, H.Adj u (fB i) → H.Adj u (fB j) → ¬ c5Adj i j
    have htype_or : ∀ u ∈ I, isTypeA u ∨ isTypeB u := by
      intro u hu
      by_contra hboth
      unfold isTypeA isTypeB at hboth
      push Not at hboth
      rcases hboth with ⟨⟨i₁, i₂, hui1, hui2, hi12⟩, ⟨j₁, j₂, huj1, huj2, hj12⟩⟩
      -- {u, fA i₁, fA i₂, fB j₁, fB j₂} is a K₅!
      have ha12 : H.Adj (fA i₁) (fA i₂) := (hfA_adj i₁ i₂).mpr hi12
      have hb12 : H.Adj (fB j₁) (fB j₂) := (hfB_adj j₁ j₂).mpr hj12
      have hne_uA : ∀ i, u ≠ fA i := fun i h => Finset.disjoint_left.mp hIA_disj hu (h ▸ hfA_mem i)
      have hne_uB : ∀ j, u ≠ fB j := fun j h => Finset.disjoint_left.mp hIB_disj hu (h ▸ hfB_mem j)
      have hne_AB : ∀ i j, fA i ≠ fB j := fun i j h => Finset.disjoint_left.mp hAB_disj (hfA_mem i) (h ▸ hfB_mem j)
      have hK5 : HasClique H 5 := by
        refine ⟨{u, fA i₁, fA i₂, fB j₁, fB j₂}, ?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hui1
          · exact hui2
          · exact huj1
          · exact huj2
          · exact hui1.symm
          · exact absurd rfl hxy
          · exact ha12
          · exact hAB_adj i₁ j₁
          · exact hAB_adj i₁ j₂
          · exact hui2.symm
          · exact ha12.symm
          · exact absurd rfl hxy
          · exact hAB_adj i₂ j₁
          · exact hAB_adj i₂ j₂
          · exact huj1.symm
          · exact (hAB_adj i₁ j₁).symm
          · exact (hAB_adj i₂ j₁).symm
          · exact absurd rfl hxy
          · exact hb12
          · exact huj2.symm
          · exact (hAB_adj i₁ j₂).symm
          · exact (hAB_adj i₂ j₂).symm
          · exact hb12.symm
          · exact absurd rfl hxy
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_pair (H.ne_of_adj hb12)]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_AB i₂ j₁, hne_AB i₂ j₂⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨H.ne_of_adj ha12, hne_AB i₁ j₁, hne_AB i₁ j₂⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_uA i₁, hne_uA i₂, hne_uB j₁, hne_uB j₂⟩
      exact hnoK5 hK5
    -- Helper: given a symmetry (P, Q) with fP : Fin 5 → V (in P), fQ : Fin 5 → V (in Q),
    -- and u₁, u₂ ∈ I both having independent neighborhoods in P (leaving u₃ as the 3rd vertex of I),
    -- construct an explicit 6-coloring of H!
    have color6_of_pair : ∀ (P Q : Finset V) (fP fQ : Fin 5 → V),
        Function.Injective fP → Function.Injective fQ →
        P = Finset.univ.image fP → Q = Finset.univ.image fQ →
        (∀ i j, H.Adj (fP i) (fP j) ↔ c5Adj i j) →
        (∀ i j, H.Adj (fQ i) (fQ j) ↔ c5Adj i j) →
        Disjoint P Q → Disjoint I P → Disjoint I Q →
        (∀ x ∈ W, x ∈ P ∨ x ∈ Q) →
        ∀ u₁ u₂ u₃ : V, I = {u₁, u₂, u₃} → u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
        (∀ i j : Fin 5, H.Adj u₁ (fP i) → H.Adj u₁ (fP j) → ¬ c5Adj i j) →
        (∀ i j : Fin 5, H.Adj u₂ (fP i) → H.Adj u₂ (fP j) → ¬ c5Adj i j) →
        ((∀ i j : Fin 5, H.Adj u₃ (fP i) → H.Adj u₃ (fP j) → ¬ c5Adj i j) ∨
         (∀ i j : Fin 5, H.Adj u₃ (fQ i) → H.Adj u₃ (fQ j) → ¬ c5Adj i j)) →
        Nonempty (H.Coloring (Fin 6)) := by
      intro P Q fP fQ hfPinj hfQinj hPimg hQimg hfPadj hfQadj hPQdisj hIPdisj hIQdisj hWpq
        u₁ u₂ u₃ hIeq hu12 hu13 hu23 ht1 ht2 ht3
      -- Both N_P(u₁) and N_P(u₂) are C₅-independent sets in Fin 5, hence each has card ≤ 2!
      let S₁ : Finset (Fin 5) := Finset.univ.filter (fun i => H.Adj u₁ (fP i))
      let S₂ : Finset (Fin 5) := Finset.univ.filter (fun i => H.Adj u₂ (fP i))
      have hS1_le : S₁.card ≤ 2 := c5_indep_card_le_two S₁ (fun i hi j hj _ =>
        ht1 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
      have hS2_le : S₂.card ≤ 2 := c5_indep_card_le_two S₂ (fun i hi j hj _ =>
        ht2 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
      -- Since |S₁ ∪ S₂| ≤ 4 < 5, there exists a₀ : Fin 5 not adjacent to u₁ or u₂!
      have hex_a0 : ((Finset.univ : Finset (Fin 5)) \ (S₁ ∪ S₂)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
        have := Finset.card_union_le S₁ S₂; omega
      rcases hex_a0 with ⟨a₀, ha0⟩
      have ha0_not1 : ¬ H.Adj u₁ (fP a₀) := fun h =>
        (Finset.mem_sdiff.mp ha0).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have ha0_not2 : ¬ H.Adj u₂ (fP a₀) := fun h =>
        (Finset.mem_sdiff.mp ha0).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      -- Every vertex of V is uniquely in I, P, or Q!
      have hV_part : ∀ x : V, x ∈ I ∨ x ∈ P ∨ x ∈ Q := by
        intro x
        by_cases hxI : x ∈ I
        · exact Or.inl hxI
        · exact Or.inr (hWpq x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩))
      have hfP_mem : ∀ i, fP i ∈ P := fun i => hPimg ▸ Finset.mem_image_of_mem fP (Finset.mem_univ i)
      have hfQ_mem : ∀ i, fQ i ∈ Q := fun i => hQimg ▸ Finset.mem_image_of_mem fQ (Finset.mem_univ i)
      have hu1I : u₁ ∈ I := by rw [hIeq]; simp
      have hu2I : u₂ ∈ I := by rw [hIeq]; simp
      have hu3I : u₃ ∈ I := by rw [hIeq]; simp
      have hu12_na : ¬ H.Adj u₁ u₂ := hIind hu1I hu2I hu12
      -- Case split on u₃'s type!
      rcases ht3 with ht3P | ht3Q
      · -- u₃ is type P: since H is I₄-free and u₁, u₂ ≁ fP a₀, u₃ MUST be adjacent to fP a₀!
        -- Since N_P(u₃) is C₅-independent and contains a₀, N_P(u₃) \ {a₀} has size ≤ 1!
        have hu3_a0 : H.Adj u₃ (fP a₀) := by
          by_contra hna3
          have hfa0_notI : fP a₀ ∉ I := fun h => Finset.disjoint_left.mp hIPdisj h (hfP_mem a₀)
          have hI4_ind : H.IsIndepSet ((insert (fP a₀) I : Finset V) : Set V) := by
            intro p hp q hq hpq hadj
            simp only [Finset.mem_coe, Finset.mem_insert] at hp hq
            rcases hp with rfl | hp <;> rcases hq with rfl | hq
            · exact absurd rfl hpq
            · rw [hIeq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl
              · exact ha0_not1 hadj.symm
              · exact ha0_not2 hadj.symm
              · exact hna3 hadj.symm
            · rw [hIeq] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl
              · exact ha0_not1 hadj
              · exact ha0_not2 hadj
              · exact hna3 hadj
            · exact hIind hp hq hpq hadj
          have h4 := hα (insert (fP a₀) I) hI4_ind
          rw [Finset.card_insert_of_notMem hfa0_notI, hIcard3] at h4; omega
        let S₃ : Finset (Fin 5) := (Finset.univ.erase a₀).filter (fun i => H.Adj u₃ (fP i))
        have hex_col : ∃ c₃ : Fin 2, ∀ i ∈ S₃, p4Col a₀ i ≠ c₃ := by
          by_cases hne : S₃.Nonempty
          · rcases hne with ⟨i₀, hi₀⟩
            refine ⟨1 - p4Col a₀ i₀, fun i hi => ?_⟩
            have hne_a0_i0 : i₀ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi₀).1).1
            have hne_a0_i : i ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
            have hna_0i0 : ¬ c5Adj a₀ i₀ := ht3P a₀ i₀ hu3_a0 (Finset.mem_filter.mp hi₀).2
            have hna_0i : ¬ c5Adj a₀ i := ht3P a₀ i hu3_a0 (Finset.mem_filter.mp hi).2
            have hna : ¬ c5Adj i₀ i := ht3P i₀ i (Finset.mem_filter.mp hi₀).2 (Finset.mem_filter.mp hi).2
            have heq_idx : i₀ = i := c5_indep_with_a0_unique a₀ i₀ i hne_a0_i0 hne_a0_i hna_0i0 hna_0i hna
            rw [← heq_idx]
            generalize p4Col a₀ i₀ = k; fin_cases k <;> decide
          · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hne⟩
        rcases hex_col with ⟨c₃, hc₃⟩
        -- Build explicit 6-coloring:
        --   Color 5: {u₁, u₂, fP a₀}
        --   Colors 0, 1: (P \ {fP a₀}) via p4Col a₀, plus u₃ getting color c₃!
        --   Colors 2, 3, 4: Q via c5ColWithSingleton 0 (+2)!
        let col : V → Fin 6 := fun x =>
          if x = u₁ ∨ x = u₂ then 5
          else if x = u₃ then ⟨c₃.val, by omega⟩
          else if hP : x ∈ P then
            let i := Classical.choose (Finset.mem_image.mp (hPimg ▸ hP))
            if i = a₀ then 5 else ⟨(p4Col a₀ i).val, by omega⟩
          else if hQ : x ∈ Q then
            let j := Classical.choose (Finset.mem_image.mp (hQimg ▸ hQ))
            ⟨(c5ColWithSingleton 0 j).val + 2, by omega⟩
          else 0
        have hcol_u1 : col u₁ = 5 := by simp [col]
        have hcol_u2 : col u₂ = 5 := by simp [col]
        have hcol_u3 : col u₃ = ⟨c₃.val, by omega⟩ := by simp [col, hu13.symm, hu23.symm]
        have hcol_fP : ∀ i : Fin 5, col (fP i) = if i = a₀ then 5 else ⟨(p4Col a₀ i).val, by omega⟩ := by
          intro i
          have h1 : ¬ (fP i = u₁ ∨ fP i = u₂) := by
            rintro (h | h)
            · exact Finset.disjoint_left.mp hIPdisj hu1I (h ▸ hfP_mem i)
            · exact Finset.disjoint_left.mp hIPdisj hu2I (h ▸ hfP_mem i)
          have h2 : fP i ≠ u₃ := fun h => Finset.disjoint_left.mp hIPdisj hu3I (h ▸ hfP_mem i)
          have hP : fP i ∈ P := hfP_mem i
          simp only [col, if_neg h1, if_neg h2, dif_pos hP]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp (hPimg ▸ hP))).2
          have heq_i : Classical.choose (Finset.mem_image.mp (hPimg ▸ hP)) = i := hfPinj hspec
          by_cases hia : i = a₀
          · simp only [if_pos (heq_i.trans hia), if_pos hia]
          · have hne : Classical.choose (Finset.mem_image.mp (hPimg ▸ hP)) ≠ a₀ := by rw [heq_i]; exact hia
            simp only [if_neg hne, if_neg hia]
            apply Fin.ext; dsimp; rw [heq_i]
        have hcol_fQ : ∀ j : Fin 5, col (fQ j) = ⟨(c5ColWithSingleton 0 j).val + 2, by omega⟩ := by
          intro j
          have h1 : ¬ (fQ j = u₁ ∨ fQ j = u₂) := by
            rintro (h | h)
            · exact Finset.disjoint_left.mp hIQdisj hu1I (h ▸ hfQ_mem j)
            · exact Finset.disjoint_left.mp hIQdisj hu2I (h ▸ hfQ_mem j)
          have h2 : fQ j ≠ u₃ := fun h => Finset.disjoint_left.mp hIQdisj hu3I (h ▸ hfQ_mem j)
          have hnotP : fQ j ∉ P := fun h => Finset.disjoint_left.mp hPQdisj h (hfQ_mem j)
          have hQ : fQ j ∈ Q := hfQ_mem j
          simp only [col, if_neg h1, if_neg h2, dif_neg hnotP, dif_pos hQ]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp (hQimg ▸ hQ))).2
          have heq_j : Classical.choose (Finset.mem_image.mp (hQimg ▸ hQ)) = j := hfQinj hspec
          apply Fin.ext; dsimp; rw [heq_j]
        refine ⟨SimpleGraph.Coloring.mk col ?_⟩
        intro x y hxy heq
        have hx_p := hV_part x; have hy_p := hV_part y
        -- Helper: unpack x ∈ I, x ∈ P, x ∈ Q
        have hval : (col x).val = (col y).val := congrArg Fin.val heq
        -- Case split on membership of x and y in {I, P, Q}
        rcases hx_p with hxI | hxP | hxQ <;> rcases hy_p with hyI | hyP | hyQ
        · exact hIind hxI hyI (H.ne_of_adj hxy) hxy
        · rcases Finset.mem_image.mp (hPimg ▸ hyP) with ⟨i, _, rfl⟩
          rw [hIeq] at hxI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
          rcases hxI with rfl | rfl | rfl
          · rw [hcol_u1, hcol_fP] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not1 hxy
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_u2, hcol_fP] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not2 hxy
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_u3, hcol_fP] at hval; split_ifs at hval with hia
            · have := c₃.isLt; dsimp at hval; omega
            · have hmem : i ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩, hxy⟩
              exact hc₃ i hmem (Fin.ext (by simpa using hval.symm))
        · rcases Finset.mem_image.mp (hQimg ▸ hyQ) with ⟨j, _, rfl⟩
          rw [hIeq] at hxI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
          rcases hxI with rfl | rfl | rfl
          · rw [hcol_u1, hcol_fQ] at hval; have := (c5ColWithSingleton 0 j).isLt; dsimp at hval; omega
          · rw [hcol_u2, hcol_fQ] at hval; have := (c5ColWithSingleton 0 j).isLt; dsimp at hval; omega
          · rw [hcol_u3, hcol_fQ] at hval; have := c₃.isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hPimg ▸ hxP) with ⟨i, _, rfl⟩
          rw [hIeq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
          rcases hyI with rfl | rfl | rfl
          · rw [hcol_fP, hcol_u1] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not1 hxy.symm
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_fP, hcol_u2] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not2 hxy.symm
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_fP, hcol_u3] at hval; split_ifs at hval with hia
            · have := c₃.isLt; dsimp at hval; omega
            · have hmem : i ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩, hxy.symm⟩
              exact hc₃ i hmem (Fin.ext (by simpa using hval))
        · rcases Finset.mem_image.mp (hPimg ▸ hxP) with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hPimg ▸ hyP) with ⟨j, _, rfl⟩
          rw [hcol_fP, hcol_fP] at hval
          split_ifs at hval with hi hj hj
          · subst hi; subst hj; exact H.loopless.irrefl _ hxy
          · have := (p4Col a₀ j).isLt; dsimp at hval; omega
          · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · exact p4Col_valid a₀ i j hi hj ((hfPadj i j).mp hxy) (Fin.ext (by simpa using hval))
        · rcases Finset.mem_image.mp (hPimg ▸ hxP) with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hQimg ▸ hyQ) with ⟨j, _, rfl⟩
          rw [hcol_fP, hcol_fQ] at hval
          split_ifs at hval with hi
          · have := (c5ColWithSingleton 0 j).isLt; dsimp at hval; omega
          · have := (p4Col a₀ i).isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hQimg ▸ hxQ) with ⟨j, _, rfl⟩
          rw [hIeq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
          rcases hyI with rfl | rfl | rfl
          · rw [hcol_fQ, hcol_u1] at hval; have := (c5ColWithSingleton 0 j).isLt; dsimp at hval; omega
          · rw [hcol_fQ, hcol_u2] at hval; have := (c5ColWithSingleton 0 j).isLt; dsimp at hval; omega
          · rw [hcol_fQ, hcol_u3] at hval; have := c₃.isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hQimg ▸ hxQ) with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp (hPimg ▸ hyP) with ⟨i, _, rfl⟩
          rw [hcol_fQ, hcol_fP] at hval
          split_ifs at hval with hi
          · have := (c5ColWithSingleton 0 j).isLt; dsimp at hval; omega
          · have := (p4Col a₀ i).isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hQimg ▸ hxQ) with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hQimg ▸ hyQ) with ⟨j, _, rfl⟩
          rw [hcol_fQ, hcol_fQ] at hval
          exact c5ColWithSingleton_valid 0 i j ((hfQadj i j).mp hxy) (Fin.ext (by dsimp at hval; omega))
      · -- u₃ is type Q: N_Q(u₃) is C₅-independent (size ≤ 2 < 5), so ∃ b₀ ∈ Fin 5 with u₃ ≁ fQ b₀!
        let S₃Q : Finset (Fin 5) := Finset.univ.filter (fun j => H.Adj u₃ (fQ j))
        have hS3Q_le : S₃Q.card ≤ 2 := c5_indep_card_le_two S₃Q (fun i hi j hj _ =>
          ht3Q i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
        have hex_b0 : ((Finset.univ : Finset (Fin 5)) \ S₃Q).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
        rcases hex_b0 with ⟨b₀, hb0⟩
        have hb0_not3 : ¬ H.Adj u₃ (fQ b₀) := fun h =>
          (Finset.mem_sdiff.mp hb0).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        -- Build explicit 6-coloring:
        --   Color 5: {u₁, u₂, fP a₀}
        --   Colors 0, 1: P \ {fP a₀} via p4Col a₀
        --   Color 2: {u₃, fQ b₀}
        --   Colors 3, 4: Q \ {fQ b₀} via c5ColWithSingleton b₀ (+2)!
        let col : V → Fin 6 := fun x =>
          if x = u₁ ∨ x = u₂ then 5
          else if x = u₃ then 2
          else if hP : x ∈ P then
            let i := Classical.choose (Finset.mem_image.mp (hPimg ▸ hP))
            if i = a₀ then 5 else ⟨(p4Col a₀ i).val, by omega⟩
          else if hQ : x ∈ Q then
            let j := Classical.choose (Finset.mem_image.mp (hQimg ▸ hQ))
            ⟨(c5ColWithSingleton b₀ j).val + 2, by omega⟩
          else 0
        have hcol_u1 : col u₁ = 5 := by simp [col]
        have hcol_u2 : col u₂ = 5 := by simp [col]
        have hcol_u3 : col u₃ = 2 := by simp [col, hu13.symm, hu23.symm]
        have hcol_fP : ∀ i : Fin 5, col (fP i) = if i = a₀ then 5 else ⟨(p4Col a₀ i).val, by omega⟩ := by
          intro i
          have h1 : ¬ (fP i = u₁ ∨ fP i = u₂) := by
            rintro (h | h)
            · exact Finset.disjoint_left.mp hIPdisj hu1I (h ▸ hfP_mem i)
            · exact Finset.disjoint_left.mp hIPdisj hu2I (h ▸ hfP_mem i)
          have h2 : fP i ≠ u₃ := fun h => Finset.disjoint_left.mp hIPdisj hu3I (h ▸ hfP_mem i)
          have hP : fP i ∈ P := hfP_mem i
          simp only [col, if_neg h1, if_neg h2, dif_pos hP]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp (hPimg ▸ hP))).2
          have heq_i : Classical.choose (Finset.mem_image.mp (hPimg ▸ hP)) = i := hfPinj hspec
          by_cases hia : i = a₀
          · simp only [if_pos (heq_i.trans hia), if_pos hia]
          · have hne : Classical.choose (Finset.mem_image.mp (hPimg ▸ hP)) ≠ a₀ := by rw [heq_i]; exact hia
            simp only [if_neg hne, if_neg hia]
            apply Fin.ext; dsimp; rw [heq_i]
        have hcol_fQ : ∀ j : Fin 5, col (fQ j) = ⟨(c5ColWithSingleton b₀ j).val + 2, by omega⟩ := by
          intro j
          have h1 : ¬ (fQ j = u₁ ∨ fQ j = u₂) := by
            rintro (h | h)
            · exact Finset.disjoint_left.mp hIQdisj hu1I (h ▸ hfQ_mem j)
            · exact Finset.disjoint_left.mp hIQdisj hu2I (h ▸ hfQ_mem j)
          have h2 : fQ j ≠ u₃ := fun h => Finset.disjoint_left.mp hIQdisj hu3I (h ▸ hfQ_mem j)
          have hnotP : fQ j ∉ P := fun h => Finset.disjoint_left.mp hPQdisj h (hfQ_mem j)
          have hQ : fQ j ∈ Q := hfQ_mem j
          simp only [col, if_neg h1, if_neg h2, dif_neg hnotP, dif_pos hQ]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp (hQimg ▸ hQ))).2
          have heq_j : Classical.choose (Finset.mem_image.mp (hQimg ▸ hQ)) = j := hfQinj hspec
          apply Fin.ext; dsimp; rw [heq_j]
        refine ⟨SimpleGraph.Coloring.mk col ?_⟩
        intro x y hxy heq
        have hx_p := hV_part x; have hy_p := hV_part y
        have hval : (col x).val = (col y).val := congrArg Fin.val heq
        rcases hx_p with hxI | hxP | hxQ <;> rcases hy_p with hyI | hyP | hyQ
        · exact hIind hxI hyI (H.ne_of_adj hxy) hxy
        · rcases Finset.mem_image.mp (hPimg ▸ hyP) with ⟨i, _, rfl⟩
          rw [hIeq] at hxI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
          rcases hxI with rfl | rfl | rfl
          · rw [hcol_u1, hcol_fP] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not1 hxy
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_u2, hcol_fP] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not2 hxy
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_u3, hcol_fP] at hval; split_ifs at hval with hia
            · dsimp at hval; omega
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hQimg ▸ hyQ) with ⟨j, _, rfl⟩
          rw [hIeq] at hxI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
          rcases hxI with rfl | rfl | rfl
          · rw [hcol_u1, hcol_fQ] at hval; have := (c5ColWithSingleton b₀ j).isLt; dsimp at hval; omega
          · rw [hcol_u2, hcol_fQ] at hval; have := (c5ColWithSingleton b₀ j).isLt; dsimp at hval; omega
          · rw [hcol_u3, hcol_fQ] at hval
            have hj0 : c5ColWithSingleton b₀ j = 0 := Fin.ext (by dsimp at hval; omega)
            have hjb : j = b₀ := (c5ColWithSingleton_zero b₀ j).mp hj0
            subst hjb; exact hb0_not3 hxy
        · rcases Finset.mem_image.mp (hPimg ▸ hxP) with ⟨i, _, rfl⟩
          rw [hIeq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
          rcases hyI with rfl | rfl | rfl
          · rw [hcol_fP, hcol_u1] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not1 hxy.symm
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_fP, hcol_u2] at hval; split_ifs at hval with hia
            · subst hia; exact ha0_not2 hxy.symm
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · rw [hcol_fP, hcol_u3] at hval; split_ifs at hval with hia
            · dsimp at hval; omega
            · have := (p4Col a₀ i).isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hPimg ▸ hxP) with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hPimg ▸ hyP) with ⟨j, _, rfl⟩
          rw [hcol_fP, hcol_fP] at hval
          split_ifs at hval with hi hj hj
          · subst hi; subst hj; exact H.loopless.irrefl _ hxy
          · have := (p4Col a₀ j).isLt; dsimp at hval; omega
          · have := (p4Col a₀ i).isLt; dsimp at hval; omega
          · exact p4Col_valid a₀ i j hi hj ((hfPadj i j).mp hxy) (Fin.ext (by simpa using hval))
        · rcases Finset.mem_image.mp (hPimg ▸ hxP) with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hQimg ▸ hyQ) with ⟨j, _, rfl⟩
          rw [hcol_fP, hcol_fQ] at hval
          split_ifs at hval with hi
          · have := (c5ColWithSingleton b₀ j).isLt; dsimp at hval; omega
          · have := (p4Col a₀ i).isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hQimg ▸ hxQ) with ⟨j, _, rfl⟩
          rw [hIeq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
          rcases hyI with rfl | rfl | rfl
          · rw [hcol_fQ, hcol_u1] at hval; have := (c5ColWithSingleton b₀ j).isLt; dsimp at hval; omega
          · rw [hcol_fQ, hcol_u2] at hval; have := (c5ColWithSingleton b₀ j).isLt; dsimp at hval; omega
          · rw [hcol_fQ, hcol_u3] at hval
            have hj0 : c5ColWithSingleton b₀ j = 0 := Fin.ext (by dsimp at hval; omega)
            have hjb : j = b₀ := (c5ColWithSingleton_zero b₀ j).mp hj0
            subst hjb; exact hb0_not3 hxy.symm
        · rcases Finset.mem_image.mp (hQimg ▸ hxQ) with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp (hPimg ▸ hyP) with ⟨i, _, rfl⟩
          rw [hcol_fQ, hcol_fP] at hval
          split_ifs at hval with hi
          · have := (c5ColWithSingleton b₀ j).isLt; dsimp at hval; omega
          · have := (p4Col a₀ i).isLt; dsimp at hval; omega
        · rcases Finset.mem_image.mp (hQimg ▸ hxQ) with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hQimg ▸ hyQ) with ⟨j, _, rfl⟩
          rw [hcol_fQ, hcol_fQ] at hval
          exact c5ColWithSingleton_valid b₀ i j ((hfQadj i j).mp hxy) (Fin.ext (by dsimp at hval; omega))
    -- Pigeonhole on the 3 vertices of I = {u₁, u₂, u₃} across {isTypeA, isTypeB}!
    rcases Finset.card_eq_three.mp hIcard3 with ⟨u₁, u₂, u₃, hu12, hu13, hu23, hIeq⟩
    have h1 := htype_or u₁ (by rw [hIeq]; simp)
    have h2 := htype_or u₂ (by rw [hIeq]; simp)
    have h3 := htype_or u₃ (by rw [hIeq]; simp)
    have hWba : ∀ x ∈ W, x ∈ B ∨ x ∈ A := fun x hx => (hW_part x hx).symm
    rcases h1 with h1A | h1B <;> rcases h2 with h2A | h2B
    · exact hchi7 (color6_of_pair A B fA fB hfA_inj hfB_inj hA_eq_img hB_eq_img
        hfA_adj hfB_adj hAB_disj hIA_disj hIB_disj hW_part u₁ u₂ u₃ hIeq hu12 hu13 hu23 h1A h2A h3)
    · rcases h3 with h3A | h3B
      · have hIeq' : I = {u₁, u₃, u₂} := by rw [hIeq]; ext x; simp; tauto
        exact hchi7 (color6_of_pair A B fA fB hfA_inj hfB_inj hA_eq_img hB_eq_img
          hfA_adj hfB_adj hAB_disj hIA_disj hIB_disj hW_part u₁ u₃ u₂ hIeq' hu13 hu12 hu23.symm h1A h3A (Or.inr h2B))
      · have hIeq' : I = {u₂, u₃, u₁} := by rw [hIeq]; ext x; simp; tauto
        exact hchi7 (color6_of_pair B A fB fA hfB_inj hfA_inj hB_eq_img hA_eq_img
          hfB_adj hfA_adj hAB_disj.symm hIB_disj hIA_disj hWba u₂ u₃ u₁ hIeq' hu23 hu12.symm hu13.symm h2B h3B (Or.inr h1A))
    · rcases h3 with h3A | h3B
      · have hIeq' : I = {u₂, u₃, u₁} := by rw [hIeq]; ext x; simp; tauto
        exact hchi7 (color6_of_pair A B fA fB hfA_inj hfB_inj hA_eq_img hB_eq_img
          hfA_adj hfB_adj hAB_disj hIA_disj hIB_disj hW_part u₂ u₃ u₁ hIeq' hu23 hu12.symm hu13.symm h2A h3A (Or.inr h1B))
      · have hIeq' : I = {u₁, u₃, u₂} := by rw [hIeq]; ext x; simp; tauto
        exact hchi7 (color6_of_pair B A fB fA hfB_inj hfA_inj hB_eq_img hA_eq_img
          hfB_adj hfA_adj hAB_disj.symm hIB_disj hIA_disj hWba u₁ u₃ u₂ hIeq' hu13 hu12 hu23.symm h1B h3B (Or.inr h2A))
    · exact hchi7 (color6_of_pair B A fB fA hfB_inj hfA_inj hB_eq_img hA_eq_img
        hfB_adj hfA_adj hAB_disj.symm hIB_disj hIA_disj hWba u₁ u₂ u₃ hIeq hu12 hu13 hu23 h1B h2B h3.symm)
  -- Step 2: Deduce 8-regularity from K₅-freeness, α(H) ≤ 2, and |V(H)| = 13!
  refine ⟨hα2, fun v => ?_⟩
  have hsum := card_neighbor_add_nonNeighbor H v
  have hNle8 : (H.neighborFinset v).card ≤ 8 := by
    by_contra hgt
    have h9 : 9 ≤ Fintype.card (H.neighborFinset v : Set V) := by rw [card_coe_set]; omega
    rcases ramsey_4_3 (H.induce (H.neighborFinset v : Set V)) h9 with hK4 | hI3
    · exact hnoK5 (hasClique_succ_of_neighbor hK4)
    · rcases hasIndep_of_induce hI3 with ⟨I, hIind, hIc⟩
      have := hα2 I hIind; omega
  have hMle4 : (nonNeighborFinset H v).card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ Fintype.card (nonNeighborFinset H v : Set V) := by rw [card_coe_set]; omega
    rcases ramsey_k_2 (H.induce (nonNeighborFinset H v : Set V)) h5 with hK5 | hI2
    · exact hnoK5 (hasClique_of_induce hK5)
    · rcases hasIndep_succ_of_nonNeighbor hI2 with ⟨I, hIind, hIc⟩
      have := hα2 I hIind; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  omega

/-- **Double-Counting Theorem (`20 ≤ 12`):** In any `(K₅, I₃)`-free graph `H` of order `13`,
every `10`-vertex induced subgraph `W` is `5`-colorable! -/
theorem k5_free_i3_free_13_sub10_five_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hnoK5 : ¬ HasClique H 5) (hα2 : AlphaLe H 2) (hcard : Fintype.card V = 13)
    (hreg : ∀ v : V, H.degree v = 8)
    (W : Finset V) (hWcard : W.card = 10) :
    Nonempty ((H.induce (W : Set V)).Coloring (Fin 5)) := by
  classical
  by_contra hno5
  have hα3 : AlphaLe H 3 := fun I hI => le_trans (hα2 I hI) (by omega)
  have hWnoK5 : ¬ HasClique (H.induce (W : Set V)) 5 := fun h => hnoK5 (hasClique_of_induce h)
  have hWα3 : AlphaLe (H.induce (W : Set V)) 3 := TihanyRamsey.alphaLe_induce hα3 W
  -- By the 10-vertex classification, H[W] ≅ C₅ + C₅!
  rcases k5_free_le_10_not_five_colorable_is_c5_join_c5 hWnoK5 hWα3 (by rw [card_coe_set]; omega) hno5 with
    ⟨_, A', hjoinW, _, _, ⟨fA', hfA'inj, hfA'mem, hfA'adj⟩, ⟨fB', hfB'inj, hfB'mem, hfB'adj⟩⟩
  -- Every vertex w ∈ W has exactly 2 non-neighbors INSIDE W (its 2 non-neighbors in its C₅ half),
  -- while in H every vertex has 4 non-neighbors total (since H is 8-regular on 13 vertices)!
  -- Hence every w ∈ W has 2 non-neighbors in R = univ \ W (card 3) -> 20 non-edges between W and R,
  -- whereas R has at most 3 * 4 = 12 incident non-edges! Contradiction: 20 ≤ 12!
  set R : Finset V := Finset.univ \ W
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, hcard, hWcard]
  have hnondeg_H : ∀ v : V, (nonNeighborFinset H v).card = 4 := by
    intro v
    have hsum := card_neighbor_add_nonNeighbor H v
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v, hcard] at hsum; omega
  -- Every w ∈ W has at most 2 non-neighbors inside W (actually exactly 2)!
  have hnondeg_W : ∀ w ∈ W, (W.filter (fun u => u ≠ w ∧ ¬ H.Adj w u)).card ≤ 2 := by
    intro w hw
    have hA'card : A'.card = 5 := by
      have hsubA : Finset.univ.image fA' ⊆ A' := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfA'mem i
      have hA5 : 5 ≤ A'.card := by
        have := Finset.card_le_card hsubA
        rw [Finset.card_image_of_injective _ hfA'inj, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hsubB : Finset.univ.image fB' ⊆ Finset.univ \ A' := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfB'mem i
      have hB5 : 5 ≤ (Finset.univ \ A').card := by
        have := Finset.card_le_card hsubB
        rw [Finset.card_image_of_injective _ hfB'inj, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hsum : A'.card + (Finset.univ \ A').card = 10 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ, card_coe_set, hWcard]
        have := Finset.card_le_univ A'; omega
      omega
    have hA'eq : A' = Finset.univ.image fA' := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfA'mem i
      · rw [Finset.card_image_of_injective _ hfA'inj, Finset.card_univ, Fintype.card_fin, hA'card]
    have hB'eq : Finset.univ \ A' = Finset.univ.image fB' := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfB'mem i
      · rw [Finset.card_image_of_injective _ hfB'inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ, card_coe_set, hWcard, hA'card]
    by_cases hwA : (⟨w, hw⟩ : (W : Set V)) ∈ A'
    · rcases Finset.mem_image.mp (hA'eq ▸ hwA) with ⟨i, _, hi⟩
      have hsub : W.filter (fun u => u ≠ w ∧ ¬ H.Adj w u) ⊆
          (Finset.univ.filter (fun j : Fin 5 => j ≠ i ∧ ¬ c5Adj i j)).image (fun j => (fA' j).1) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huW, huw, hna⟩
        have huA : (⟨u, huW⟩ : (W : Set V)) ∈ A' := by
          by_contra huB
          exact hna (hjoinW ⟨w, hw⟩ hwA ⟨u, huW⟩ huB)
        rcases Finset.mem_image.mp (hA'eq ▸ huA) with ⟨j, _, hj⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩, congrArg Subtype.val hj⟩
        · intro hji; subst hji; exact huw (congrArg Subtype.val (hj.symm.trans hi))
        · intro hadj
          have : H.Adj (fA' i).1 (fA' j).1 := (hfA'adj i j).mpr hadj
          rw [hi, hj] at this; exact hna this
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [c5_nondeg_two i]))
    · have hwB : (⟨w, hw⟩ : (W : Set V)) ∈ Finset.univ \ A' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwA⟩
      rcases Finset.mem_image.mp (hB'eq ▸ hwB) with ⟨i, _, hi⟩
      have hsub : W.filter (fun u => u ≠ w ∧ ¬ H.Adj w u) ⊆
          (Finset.univ.filter (fun j : Fin 5 => j ≠ i ∧ ¬ c5Adj i j)).image (fun j => (fB' j).1) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huW, huw, hna⟩
        have huB : (⟨u, huW⟩ : (W : Set V)) ∈ Finset.univ \ A' := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun huA => ?_⟩
          exact hna ((hjoinW ⟨u, huW⟩ huA ⟨w, hw⟩ hwA).symm)
        rcases Finset.mem_image.mp (hB'eq ▸ huB) with ⟨j, _, hj⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩, congrArg Subtype.val hj⟩
        · intro hji; subst hji; exact huw (congrArg Subtype.val (hj.symm.trans hi))
        · intro hadj
          have : H.Adj (fB' i).1 (fB' j).1 := (hfB'adj i j).mpr hadj
          rw [hi, hj] at this; exact hna this
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [c5_nondeg_two i]))
  -- Therefore every w ∈ W has ≥ 2 non-neighbors in R!
  have hge2 : ∀ w ∈ W, 2 ≤ (R.filter (fun r => ¬ H.Adj w r)).card := by
    intro w hw
    have hsub : nonNeighborFinset H w ⊆
        W.filter (fun u => u ≠ w ∧ ¬ H.Adj w u) ∪ R.filter (fun r => ¬ H.Adj w r) := by
      intro u hu
      rcases mem_nonNeighborFinset.mp hu with ⟨huw, hna⟩
      by_cases huW : u ∈ W
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huW, huw, hna⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huW⟩, hna⟩)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (W.filter (fun u => u ≠ w ∧ ¬ H.Adj w u)) (R.filter (fun r => ¬ H.Adj w r))
    have h4 := hnondeg_H w
    have h2 := hnondeg_W w hw
    omega
  -- Double count non-edges between W and R:
  --   LHS = ∑ w ∈ W, |{r ∈ R | ¬ H.Adj w r}| ≥ 10 * 2 = 20
  --   RHS = ∑ r ∈ R, |{w ∈ W | ¬ H.Adj w r}| ≤ 3 * 4 = 12
  have hLHS : 20 ≤ ∑ w ∈ W, (R.filter (fun r => ¬ H.Adj w r)).card := by
    have h := Finset.sum_le_sum hge2
    simp only [Finset.sum_const, smul_eq_mul, hWcard] at h
    omega
  have hswap : ∑ w ∈ W, (R.filter (fun r => ¬ H.Adj w r)).card =
      ∑ r ∈ R, (W.filter (fun w => ¬ H.Adj w r)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hRHS : ∑ r ∈ R, (W.filter (fun w => ¬ H.Adj w r)).card ≤ 12 := by
    have hle4 : ∀ r ∈ R, (W.filter (fun w => ¬ H.Adj w r)).card ≤ 4 := by
      intro r hr
      have hsub : W.filter (fun w => ¬ H.Adj w r) ⊆ nonNeighborFinset H r := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwW, hna⟩
        have hwr : w ≠ r := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hwW)
        exact mem_nonNeighborFinset.mpr ⟨hwr, fun hadj => hna hadj.symm⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [hnondeg_H r])
    have h := Finset.sum_le_sum hle4
    simp only [Finset.sum_const, smul_eq_mul, hRcard] at h
    omega
  omega

/-- **Theorem (`n ≤ 16` Ceiling):** Every `(K₅, I₄)`-free graph on `≤ 16` vertices is `7`-colorable! -/
theorem k5_free_le_16_alpha_le_3_seven_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnoK5 : ¬ HasClique G 5) (hα : AlphaLe G 3)
    (hcard : Fintype.card V ≤ 16) : Nonempty (G.Coloring (Fin 7)) := by
  classical
  by_cases hle12 : Fintype.card V ≤ 12
  · exact colorable_mono (by omega) (k5_free_le_12_alpha_le_3_six_colorable hnoK5 hα hle12)
  by_cases h13 : Fintype.card V = 13
  · -- Any 13-vertex graph: delete one vertex v, 12 vertices are 6-colorable -> 7-colorable!
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨v⟩
    have h12 : Fintype.card ((Finset.univ \ {v} : Finset V) : Set V) ≤ 12 := by
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_singleton, h13]
    have hcol6 := k5_free_le_12_alpha_le_3_six_colorable
      (fun h => hnoK5 (hasClique_of_induce h)) (TihanyRamsey.alphaLe_induce hα _) h12
    have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
      intro x hx y hy hxy; simp at hx hy; exact absurd (hx.trans hy.symm) hxy
    exact colorable_succ_of_indep_sdiff hind hcol6
  -- Now 14 ≤ |V| ≤ 16! By ramsey_5_3, G contains an I₃ = I!
  have hge14 : 14 ≤ Fintype.card V := by omega
  rcases ramsey_5_3 G hge14 with hK5 | ⟨I, hIind, hIcard⟩
  · exact absurd hK5 hnoK5
  set Hset : Finset V := Finset.univ \ I
  have hHcard : Hset.card = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hIcard]
  by_cases hle15 : Fintype.card V ≤ 15
  · -- |Hset| ≤ 12 -> 6-colorable -> G is 7-colorable!
    have hcol6 := k5_free_le_12_alpha_le_3_six_colorable
      (fun h => hnoK5 (hasClique_of_induce h)) (TihanyRamsey.alphaLe_induce hα Hset)
      (by rw [card_coe_set]; omega)
    exact colorable_succ_of_indep_sdiff hIind hcol6
  -- Exact order |V| = 16, |Hset| = 13!
  have hcard16 : Fintype.card V = 16 := by omega
  have hHcard13 : Fintype.card (Hset : Set V) = 13 := by rw [card_coe_set]; omega
  by_cases hH6 : Nonempty ((G.induce (Hset : Set V)).Coloring (Fin 6))
  · exact colorable_succ_of_indep_sdiff hIind hH6
  -- By the 13-vertex Rigidity Theorem, H = G[Hset] has α(H) ≤ 2 and is 8-regular!
  set H := G.induce (Hset : Set V)
  have hHnoK5 : ¬ HasClique H 5 := fun h => hnoK5 (hasClique_of_induce h)
  have hHα3 : AlphaLe H 3 := TihanyRamsey.alphaLe_induce hα Hset
  rcases k5_free_13_alpha_le_3_not_six_colorable_alpha_le_2 hHnoK5 hHα3 hHcard13 hH6 with ⟨hHα2, hHreg⟩
  -- Unpack I = {x₁, x₂, x₃} and non-neighborhoods M_i = {h ∈ Hset | ¬ G.Adj x_i h}!
  rcases Finset.card_eq_three.mp hIcard with ⟨x₁, x₂, x₃, hx12, hx13, hx23, hIeq⟩
  let M : V → Finset V := fun x => Hset.filter (fun h => ¬ G.Adj x h)
  -- For every x ∈ I, N_H(x) is (K₄, I₃)-free, so |N_H(x)| ≤ 8 and |M x| ≥ 5!
  have hM_ge5 : ∀ x ∈ I, 5 ≤ (M x).card := by
    intro x hx
    let N_x : Finset V := Hset.filter (fun h => G.Adj x h)
    have hN_le8 : N_x.card ≤ 8 := by
      by_contra hgt
      have h9 : 9 ≤ Fintype.card (N_x : Set V) := by rw [card_coe_set]; omega
      rcases ramsey_4_3 (G.induce (N_x : Set V)) h9 with hK4 | hI3
      · -- N_x ⊆ neighborFinset G x, so K₄ in N_x gives K₅ with x!
        rcases hK4 with ⟨S, hScl, hScard⟩
        have hx_notN : x ∉ N_x := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
        let emb : (N_x : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        set S' : Finset V := S.map emb
        have hK5 : HasClique G 5 := by
          refine ⟨insert x S', ?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact absurd rfl hab
            · rcases Finset.mem_map.mp hb with ⟨u, _, rfl⟩; exact (Finset.mem_filter.mp u.2).2
            · rcases Finset.mem_map.mp ha with ⟨u, _, rfl⟩; exact (Finset.mem_filter.mp u.2).2.symm
            · rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
              rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
              exact hScl hu hv (fun h => hab (congrArg Subtype.val h))
          · rw [Finset.card_insert_of_notMem, Finset.card_map, hScard]
            intro hmem; rcases Finset.mem_map.mp hmem with ⟨u, _, hueq⟩; exact hx_notN (hueq ▸ u.2)
        exact hnoK5 hK5
      · -- I₃ in N_x ⊆ Hset contradicts α(H) ≤ 2!
        rcases hI3 with ⟨S, hSind, hScard⟩
        let S' : Finset (Hset : Set V) := S.map ⟨fun u => ⟨u.1, (Finset.mem_filter.mp u.2).1⟩,
          fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        have hS'ind : H.IsIndepSet (S' : Set (Hset : Set V)) := by
          intro a ha b hb hab hadj
          rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
          rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
          exact hSind hu hv (fun h => hab (by rw [h])) hadj
        have := hHα2 S' hS'ind
        rw [Finset.card_map, hScard] at this; omega
    have hsum : N_x.card + (M x).card = Hset.card :=
      Finset.card_filter_add_card_filter_not (fun h => G.Adj x h)
    omega
  have hx1I : x₁ ∈ I := by rw [hIeq]; simp
  have hx2I : x₂ ∈ I := by rw [hIeq]; simp
  have hx3I : x₃ ∈ I := by rw [hIeq]; simp
  -- Pigeonhole: |M x₁| + |M x₂| + |M x₃| ≥ 15 > 13 = |Hset|, so two M's intersect!
  have hex_inter : (M x₁ ∩ M x₂).Nonempty ∨ (M x₁ ∩ M x₃).Nonempty ∨ (M x₂ ∩ M x₃).Nonempty := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h12, h13, h23⟩
    have hd12 : Disjoint (M x₁) (M x₂) := Finset.disjoint_iff_inter_eq_empty.mpr h12
    have hd13 : Disjoint (M x₁) (M x₃) := Finset.disjoint_iff_inter_eq_empty.mpr h13
    have hd23 : Disjoint (M x₂) (M x₃) := Finset.disjoint_iff_inter_eq_empty.mpr h23
    have hsub : M x₁ ∪ M x₂ ∪ M x₃ ⊆ Hset :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12] at hle
    have := hM_ge5 x₁ hx1I; have := hM_ge5 x₂ hx2I; have := hM_ge5 x₃ hx3I
    omega
  -- Helper: given a permutation (a, b, c) of I and v ∈ M b ∩ M c, produce a 7-coloring of G!
  have color7_of_common : ∀ a b c v : V, I = {a, b, c} → a ≠ b → a ≠ c → b ≠ c →
      v ∈ M b → v ∈ M c → Nonempty (G.Coloring (Fin 7)) := by
    intro a b c v hIabc hab hac hbc hvb hvc
    have haI : a ∈ I := by rw [hIabc]; simp
    have hbI : b ∈ I := by rw [hIabc]; simp
    have hcI : c ∈ I := by rw [hIabc]; simp
    have hvH : v ∈ Hset := (Finset.mem_filter.mp hvb).1
    have hv_notI : v ∉ I := (Finset.mem_sdiff.mp hvH).2
    -- Since G is I₄-free, a must be adjacent to v, hence v ∉ M a!
    have hav : G.Adj a v := by
      by_contra hna
      have hI4_ind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
        intro p hp q hq hpq hadj
        simp only [Finset.mem_coe, Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · rw [hIabc] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · exact hna hadj.symm
          · exact (Finset.mem_filter.mp hvb).2 hadj.symm
          · exact (Finset.mem_filter.mp hvc).2 hadj.symm
        · rw [hIabc] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact hna hadj
          · exact (Finset.mem_filter.mp hvb).2 hadj
          · exact (Finset.mem_filter.mp hvc).2 hadj
        · exact hIind hp hq hpq hadj
      have h4 := hα (insert v I) hI4_ind
      rw [Finset.card_insert_of_notMem hv_notI, hIcard] at h4; omega
    have hv_notMa : v ∉ M a := fun hm => (Finset.mem_filter.mp hm).2 hav
    -- Since |M a| ≥ 5 and G is K₅-free, M a contains a non-adjacent pair {u, w}!
    have hex_uw : ∃ u ∈ M a, ∃ w ∈ M a, u ≠ w ∧ ¬ G.Adj u w := by
      by_contra hall
      push Not at hall
      rcases Finset.exists_subset_card_eq (hM_ge5 a haI) with ⟨K, hKM, hKc⟩
      exact hnoK5 ⟨K, fun u hu w hw huw => hall u (hKM hu) w (hKM hw) huw, hKc⟩
    rcases hex_uw with ⟨u, huMa, w, hwMa, huw, hna_uw⟩
    have huH : u ∈ Hset := (Finset.mem_filter.mp huMa).1
    have hwH : w ∈ Hset := (Finset.mem_filter.mp hwMa).1
    have huv : u ≠ v := fun h => hv_notMa (h ▸ huMa)
    have hwv : w ≠ v := fun h => hv_notMa (h ▸ hwMa)
    -- Two disjoint I₃'s: J₁ = {a, u, w} and J₂ = {b, c, v}!
    set J₁ : Finset V := {a, u, w}
    set J₂ : Finset V := {b, c, v}
    have hJ1_ind : G.IsIndepSet (J₁ : Set V) := by
      intro p hp q hq hpq hadj
      simp only [J₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact (Finset.mem_filter.mp huMa).2 hadj
      · exact (Finset.mem_filter.mp hwMa).2 hadj
      · exact (Finset.mem_filter.mp huMa).2 hadj.symm
      · exact absurd rfl hpq
      · exact hna_uw hadj
      · exact (Finset.mem_filter.mp hwMa).2 hadj.symm
      · exact hna_uw hadj.symm
      · exact absurd rfl hpq
    have hJ2_ind : G.IsIndepSet (J₂ : Set V) := by
      intro p hp q hq hpq hadj
      simp only [J₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact hIind hbI hcI hbc hadj
      · exact (Finset.mem_filter.mp hvb).2 hadj
      · exact hIind hcI hbI hbc.symm hadj
      · exact absurd rfl hpq
      · exact (Finset.mem_filter.mp hvc).2 hadj
      · exact (Finset.mem_filter.mp hvb).2 hadj.symm
      · exact (Finset.mem_filter.mp hvc).2 hadj.symm
      · exact absurd rfl hpq
    -- Remaining 10 vertices W = Hset \ {u, w, v} lie inside Hset!
    let W_H : Finset (Hset : Set V) :=
      Finset.univ \ {⟨u, huH⟩, ⟨w, hwH⟩, ⟨v, hvH⟩}
    have h3_card : ({⟨u, huH⟩, ⟨w, hwH⟩, ⟨v, hvH⟩} : Finset (Hset : Set V)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h => hwv (congrArg Subtype.val h))]
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨huw, huv⟩
    have hWH_card : W_H.card = 10 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hHcard13, h3_card]
    -- By the Double-Counting Theorem (20 ≤ 12), H[W_H] is 5-colorable!
    rcases k5_free_i3_free_13_sub10_five_colorable hHnoK5 hHα2 hHcard13 hHreg W_H hWH_card with ⟨cW⟩
    -- Assemble explicit 7-coloring of G: colors 0..4 on W_H, color 5 on J₁, color 6 on J₂!
    let col : V → Fin 7 := fun x =>
      if x ∈ J₁ then 5
      else if x ∈ J₂ then 6
      else if hxH : x ∈ Hset then
        if hxW : (⟨x, hxH⟩ : (Hset : Set V)) ∈ W_H then
          ⟨(cW ⟨⟨x, hxH⟩, hxW⟩).val, by omega⟩
        else 0
      else 0
    have hJ1J2_disj : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [J₁, J₂, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl
      · exact hab rfl
      · exact hac rfl
      · exact hv_notI haI
      · exact (Finset.mem_sdiff.mp huH).2 hbI
      · exact (Finset.mem_sdiff.mp huH).2 hcI
      · exact huv rfl
      · exact (Finset.mem_sdiff.mp hwH).2 hbI
      · exact (Finset.mem_sdiff.mp hwH).2 hcI
      · exact hwv rfl
    have hmem_W : ∀ x : V, x ∉ J₁ → x ∉ J₂ → ∃ hxH : x ∈ Hset, (⟨x, hxH⟩ : (Hset : Set V)) ∈ W_H := by
      intro x hx1 hx2
      have hx_notI : x ∉ I := by
        rw [hIabc]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hx1 (by simp [J₁, h]), fun h => hx2 (by simp [J₂, h]), fun h => hx2 (by simp [J₂, h])⟩
      have hxH : x ∈ Hset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notI⟩
      refine ⟨hxH, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨fun h => hx1 (by simp [J₁, h]), fun h => hx1 (by simp [J₁, h]), fun h => hx2 (by simp [J₂, h])⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro p q hpq heq
    have hval : (col p).val = (col q).val := congrArg Fin.val heq
    by_cases hp1 : p ∈ J₁ <;> by_cases hq1 : q ∈ J₁
    · exact hJ1_ind hp1 hq1 (G.ne_of_adj hpq) hpq
    · by_cases hq2 : q ∈ J₂
      · simp [col, hp1, hq1, hq2] at hval
      · rcases hmem_W q hq1 hq2 with ⟨hqH, hqW⟩
        simp only [col, if_pos hp1, if_neg hq1, if_neg hq2, dif_pos hqH, dif_pos hqW] at hval
        have := (cW ⟨⟨q, hqH⟩, hqW⟩).isLt; dsimp at hval; omega
    · by_cases hp2 : p ∈ J₂
      · simp [col, hp1, hp2, hq1] at hval
      · rcases hmem_W p hp1 hp2 with ⟨hpH, hpW⟩
        simp only [col, if_neg hp1, if_neg hp2, dif_pos hpH, dif_pos hpW, if_pos hq1] at hval
        have := (cW ⟨⟨p, hpH⟩, hpW⟩).isLt; dsimp at hval; omega
    · by_cases hp2 : p ∈ J₂ <;> by_cases hq2 : q ∈ J₂
      · exact hJ2_ind hp2 hq2 (G.ne_of_adj hpq) hpq
      · rcases hmem_W q hq1 hq2 with ⟨hqH, hqW⟩
        simp only [col, if_neg hp1, if_pos hp2, if_neg hq1, if_neg hq2, dif_pos hqH, dif_pos hqW] at hval
        have := (cW ⟨⟨q, hqH⟩, hqW⟩).isLt; dsimp at hval; omega
      · rcases hmem_W p hp1 hp2 with ⟨hpH, hpW⟩
        simp only [col, if_neg hp1, if_neg hp2, dif_pos hpH, dif_pos hpW, if_neg hq1, if_pos hq2] at hval
        have := (cW ⟨⟨p, hpH⟩, hpW⟩).isLt; dsimp at hval; omega
      · rcases hmem_W p hp1 hp2 with ⟨hpH, hpW⟩
        rcases hmem_W q hq1 hq2 with ⟨hqH, hqW⟩
        simp only [col, if_neg hp1, if_neg hp2, dif_pos hpH, dif_pos hpW,
                   if_neg hq1, if_neg hq2, dif_pos hqH, dif_pos hqW] at hval
        exact cW.valid (show (H.induce (W_H : Set _)).Adj ⟨⟨p, hpH⟩, hpW⟩ ⟨⟨q, hqH⟩, hqW⟩ from hpq)
          (Fin.ext (by simpa using hval))
  rcases hex_inter with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
  · have hI' : I = {x₃, x₁, x₂} := by rw [hIeq]; ext z; simp; tauto
    exact color7_of_common x₃ x₁ x₂ v hI' hx13.symm hx23.symm hx12 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  · have hI' : I = {x₂, x₁, x₃} := by rw [hIeq]; ext z; simp; tauto
    exact color7_of_common x₂ x₁ x₃ v hI' hx12.symm hx23 hx13 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  · exact color7_of_common x₁ x₂ x₃ v hIeq hx12 hx13 hx23 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

/-- **Corollary (`n ≤ 19` Ceiling):** Every `(K₅, I₄)`-free graph on `≤ 19` vertices is `8`-colorable! -/
theorem k5_free_le_19_alpha_le_3_eight_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hnoK5 : ¬ HasClique G 5) (hα : AlphaLe G 3)
    (hcard : Fintype.card V ≤ 19) : Nonempty (G.Coloring (Fin 8)) := by
  by_cases hle16 : Fintype.card V ≤ 16
  · exact colorable_mono (by omega) (k5_free_le_16_alpha_le_3_seven_colorable hnoK5 hα hle16)
  rcases ramsey_5_3 G (by omega) with hK5 | ⟨I, hIind, hIcard⟩
  · exact absurd hK5 hnoK5
  have hcol7 := k5_free_le_16_alpha_le_3_seven_colorable
    (fun h => hnoK5 (hasClique_of_induce h)) (TihanyRamsey.alphaLe_induce hα (Finset.univ \ I))
    (by rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hIcard]; omega)
  exact colorable_succ_of_indep_sdiff hIind hcol7

end TihanyK5Free

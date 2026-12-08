import TihanyK5Free
import TihanySixteen

/-!
# Unconditional Erdős–Lovász–Tihany `(4, 5)` for `α(G) ≤ 3`, Sharp `(4, t)` Order Barrier,
# and Exact Reduction of `(4, 6)` to Two Residual Orders `{18, 19}`

## Main Theorems (100% computer-free, zero `sorry`, zero `native_decide`)
1. `tihany_4_t_large_of_alpha_le_3`: For **every** `t ≥ 4`, every finite simple graph `G` with
   `α(G) ≤ 3`, `χ(G) ≥ t + 3`, and `|V(G)| ≥ 3 * t + 2` is `(4, t)`-splittable (using our
   verified sharp chromatic ceiling `k4_free_alpha_le_3_six_colorable`).
2. `tihany_4_5_of_alpha_le_3`: **Unconditional Erdős–Lovász–Tihany `(4, 5)` for `α(G) ≤ 3`** —
   every finite simple graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 7`, and `χ(G) ≥ 8` is `(4, 5)`-splittable!
3. `tihany_4_6_of_alpha_le_3_except_18_19`: **Exact Reduction of `(4, 6)` for `α(G) ≤ 3`** —
   every finite simple graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 8`, `χ(G) ≥ 9` either is
   `(4, 6)`-splittable or contains a `9`-vertex-critical `(K₆, I₄)`-free induced subgraph of
   order `18` or `19` (resolving all `|V| ≤ 16`, `|V| = 17` via `K₁ + B₁₃` + `tihany_all_of_alpha_le_2`,
   and all `|V| ≥ 20` unconditionally!).
4. `tihany_5_5_of_alpha_le_3_except_17_and_k5free`: Every finite simple graph `G` with `α(G) ≤ 3`,
   `ω(G) ≤ 8`, `χ(G) ≥ 9` either is `(5, 5)`-splittable or contains a `9`-vertex-critical induced
   subgraph of order `17` (with a `K₅`) or a `(K₅, I₄)`-free induced subgraph of order `20..24`.
-/

namespace TihanyFourFive

open SimpleGraph TihanyRamsey TihanyBookColoring TihanyNineAndFifteen TihanyJoinSplit
  GallaiCritical TihanySmall TihanySixteen TihanyAlphaTwo TihanyThreeSmall TihanyK5Free

/-- **Theorem 1 (Universal `(4, t)` Large-Order Theorem for all `t ≥ 4`, `α(G) ≤ 3`):**
For every `t ≥ 4`, every finite simple graph with `α(G) ≤ 3`, `χ(G) ≥ t + 3`, and
`|V(G)| ≥ 3 * t + 2` is `(4, t)`-splittable! (Eliminates the `max 18` Ramsey floor via
`k4_free_alpha_le_3_six_colorable`.) -/
theorem tihany_4_t_large_of_alpha_le_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 4 ≤ t) (hα : AlphaLe G 3)
    (hchi : ¬ Nonempty (G.Coloring (Fin (t + 2))))
    (hcard : 3 * t + 2 ≤ Fintype.card V) :
    IsSplittable G 4 t := by
  -- Since χ(G) ≥ t + 3 ≥ 7 > 6 and α(G) ≤ 3, G MUST contain a K₄!
  have hK4 : HasClique G 4 := by
    by_contra hnoK4
    have h6 : Nonempty (G.Coloring (Fin 6)) := k4_free_alpha_le_3_six_colorable hα hnoK4
    exact hchi (colorable_mono (by omega) h6)
  rcases hK4 with ⟨S, hS⟩
  refine ⟨S, Finset.univ \ S, Finset.disjoint_sdiff, ?_, ?_⟩
  · exact not_colorable_induce_of_clique (by omega) hS
  · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hα (Finset.univ \ S))
    have hScard : S.card = 4 := hS.2
    rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hScard]
    omega

/-- **MAIN THEOREM (Unconditional Erdős–Lovász–Tihany `(4, 5)` for `α(G) ≤ 3`):**
Every finite simple graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 7`, and `χ(G) ≥ 8` is `(4, 5)`-splittable! -/
theorem tihany_4_5_of_alpha_le_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hα : AlphaLe G 3) (hnoK8 : ¬ HasClique G 8)
    (hchi8 : ¬ Nonempty (G.Coloring (Fin 7))) :
    IsSplittable G 4 5 := by
  classical
  rcases exists_critical_subgraph (k := 8) (by omega) hchi8 with ⟨U, hUcrit⟩
  have hUα : AlphaLe (G.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK8 : ¬ HasClique (G.induce (U : Set V)) 8 := fun h => hnoK8 (hasClique_of_induce h)
  suffices hUsplit : IsSplittable (G.induce (U : Set V)) 4 5 from isSplittable_of_induce hUsplit
  set H := G.induce (U : Set V)
  by_cases hle14 : Fintype.card (U : Set V) ≤ 14
  · -- Case 1: |U| ≤ 14 = 2*8 - 2 -> Gallai yields a nontrivial join H = A + B with a + b = 8!
    rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A, hAne, hBne, hjoin⟩
    rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
      ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
    have handle_ab : ∀ {P : Finset (U : Set V)} {p q : ℕ},
        IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = 8 → p ≤ q →
        IsVertexCritical (H.induce (P : Set (U : Set V))) p →
        IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
        IsSplittable H 4 5 := by
      intro P p q hjp hp1 hq1 hpq hple hPcrit hQcrit
      have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
      have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl
      · obtain rfl : q = 7 := by omega
        have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK7 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 7 :=
          fun hQK7 => hUnoK8 (hasClique_join_add hjp hPK1 hQK7)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 4 :=
          tihany_4_4_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK7 hQcrit.1
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join_add_right (by omega) (by omega) (isJoinCut_compl hjp) hQsplit hPchi
      · obtain rfl : q = 6 := by omega
        have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK6 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 6 :=
          fun hQK6 => hUnoK8 (hasClique_join_add hjp hPK2 hQK6)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 4 :=
          tihany_3_4_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK6 hQcrit.1
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
      · obtain rfl : q = 5 := by omega
        by_cases hPK3 : HasClique (H.induce (P : Set (U : Set V))) 3
        · have hQnoK5 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 5 :=
            fun hQK5 => hUnoK8 (hasClique_join_add hjp hPK3 hQK5)
          have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 3 :=
            tihany_3_3_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK5 hQcrit.1
          have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 2 - 1))) := by
            rw [hcompl_eq]; exact hPcrit.1
          exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
        · have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) 2 2 :=
            tihany_2_2 hPK3 hPcrit.1
          exact isSplittable_join (s₂ := 2) (t₂ := 3) hjp (by omega) (by omega) (by omega) (by omega) hPsplit hQcrit.1
      · obtain rfl : q = 4 := by omega
        by_cases hPK4 : HasClique (H.induce (P : Set (U : Set V))) 4
        · have hQnoK4 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 :=
            fun hQK4 => hUnoK8 (hasClique_join_add hjp hPK4 hQK4)
          have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 2 3 :=
            tihany_2_3 hQnoK4 hQcrit.1
          have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (2 + 2 - 1))) := by
            rw [hcompl_eq]; exact hPcrit.1
          exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
        · have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) 2 3 :=
            tihany_2_3 hPK4 hPcrit.1
          exact isSplittable_join (s₂ := 2) (t₂ := 2) hjp (by omega) (by omega) (by omega) (by omega) hPsplit hQcrit.1
    by_cases hle : a ≤ b
    · exact handle_ab hjoin ha1 hb1 hab hle hAcrit hBcrit
    · have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
        rw [hcompl_eq]; exact hAcrit
      exact handle_ab (isJoinCut_compl hjoin) hb1 ha1 (by omega) (by omega) hBcrit hAcrit'
  · by_cases hge17 : 17 ≤ Fintype.card (U : Set V)
    · -- Case 2: |U| ≥ 17 = 3*5 + 2 -> instant from tihany_4_t_large_of_alpha_le_3!
      exact tihany_4_t_large_of_alpha_le_3 (by omega) hUα hUcrit.1 hge17
    · -- Case 3: |U| ∈ {15, 16} -> by k5_free_le_16_alpha_le_3_seven_colorable, H contains a K₅!
      have hK5 : HasClique H 5 := by
        by_contra hnoK5
        exact hUcrit.1 (k5_free_le_16_alpha_le_3_seven_colorable hnoK5 hUα (by omega))
      rcases hK5 with ⟨Q, hQcl, hQcard⟩
      refine ⟨Finset.univ \ Q, Q, Finset.disjoint_sdiff.symm, ?_, ?_⟩
      · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα (Finset.univ \ Q))
        rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ Q),
          Finset.card_univ, hQcard]
        omega
      · exact not_colorable_induce_of_clique (by omega) ⟨hQcl, hQcard⟩

/-- Helper: `(K₆, I₄)`-free graph on `14` vertices with `χ ≥ 8` must be `{v₀} + B₁₃`
where `B₁₃` is `(K₅, I₃)`-free of order `13`! -/
private lemma k6_free_14_not_seven_col_is_cone {V : Type*} [Fintype V] [DecidableEq V]
    {W : SimpleGraph V} (hnoK6 : ¬ HasClique W 6) (hα : AlphaLe W 3)
    (hcard : Fintype.card V = 14) (hchi8 : ¬ Nonempty (W.Coloring (Fin 7))) :
    ∃ v₀ : V, (∀ u : V, u ≠ v₀ → W.Adj v₀ u) ∧
      ¬ HasClique (W.induce ((Finset.univ.erase v₀ : Finset V) : Set V)) 5 ∧
      AlphaLe (W.induce ((Finset.univ.erase v₀ : Finset V) : Set V)) 2 := by
  classical
  rcases exists_critical_subgraph (k := 8) (by omega) hchi8 with ⟨U, hUcrit⟩
  have hUle14 : Fintype.card (U : Set V) ≤ 14 := by
    rw [card_coe_set]; exact le_trans (Finset.card_le_univ U) (by omega)
  have hUα : AlphaLe (W.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK6 : ¬ HasClique (W.induce (U : Set V)) 6 := fun h => hnoK6 (hasClique_of_induce h)
  rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A, hAne, hBne, hjoin⟩
  rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
    ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
  set H := W.induce (U : Set V)
  -- Rule out (2, 6), (3, 5), (4, 4)!
  have rule_out : ∀ {P : Finset (U : Set V)} {p q : ℕ},
      IsJoinCut H P → 2 ≤ p → 2 ≤ q → p + q = 8 → p ≤ q →
      IsVertexCritical (H.induce (P : Set (U : Set V))) p →
      IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
      False := by
    intro P p q hjp hp2 hq2 hpq hple hPcrit hQcrit
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hp_cases with rfl | rfl | rfl
    · obtain rfl : q = 6 := by omega
      have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
        hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
      have hQnoK4 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 :=
        fun hQK4 => hUnoK6 (hasClique_join_add hjp hPK2 hQK4)
      have hPge2 : 2 ≤ P.card := by rcases hPK2 with ⟨S, _, hSc⟩; rw [← card_coe_set]; exact hSc ▸ Finset.card_le_univ S
      have hQle12 : Fintype.card ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V)) ≤ 12 := by
        rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ]; omega
      exact hQcrit.1 (k4_free_le_12_five_colorable hQnoK4 hQle12)
    · obtain rfl : q = 5 := by omega
      by_cases hPK3 : HasClique (H.induce (P : Set (U : Set V))) 3
      · have hQnoK3 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 :=
          fun hQK3 => hUnoK6 (hasClique_join_add hjp hPK3 hQK3)
        exact hQcrit.1 (colorable_mono (by omega)
          (triangle_free_alpha_le_3_three_colorable hQnoK3 (TihanyRamsey.alphaLe_induce hUα _)))
      · have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 := by
          have hnot1 : ¬ Nonempty ((H.induce (P : Set (U : Set V))).Coloring (Fin 1)) :=
            fun hc => hPcrit.1 (colorable_mono (by omega) hc)
          exact hasClique_of_chi_le_two (by omega) (by omega) hnot1
        have hQnoK4 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 :=
          fun hQK4 => hUnoK6 (hasClique_join_add hjp hPK2 hQK4)
        have hPge5 : 5 ≤ P.card := by
          by_contra hlt
          exact hPcrit.1 (triangle_free_le_4_two_colorable hPK3 (by rw [card_coe_set]; omega))
        have hQle9 : Fintype.card ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V)) ≤ 9 := by
          rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ]; omega
        exact hQcrit.1 (k4_free_le_9_four_colorable hQnoK4 hQle9)
    · obtain rfl : q = 4 := by omega
      by_cases hPK3 : HasClique (H.induce (P : Set (U : Set V))) 3
      · have hQnoK3 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 :=
          fun hQK3 => hUnoK6 (hasClique_join_add hjp hPK3 hQK3)
        exact hQcrit.1 (triangle_free_alpha_le_3_three_colorable hQnoK3 (TihanyRamsey.alphaLe_induce hUα _))
      · exact hPcrit.1 (triangle_free_alpha_le_3_three_colorable hPK3 (TihanyRamsey.alphaLe_induce hUα _))
  -- Therefore a = 1 or b = 1!
  have extract_cone : ∀ {P : Finset (U : Set V)},
      IsJoinCut H P → P.Nonempty →
      IsVertexCritical (H.induce (P : Set (U : Set V))) 1 →
      IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 7 →
      ∃ v₀ : V, (∀ u : V, u ≠ v₀ → W.Adj v₀ u) ∧
        ¬ HasClique (W.induce ((Finset.univ.erase v₀ : Finset V) : Set V)) 5 ∧
        AlphaLe (W.induce ((Finset.univ.erase v₀ : Finset V) : Set V)) 2 := by
    intro P hjp hPne hPcrit hQcrit
    have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
      hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
    have hQnoK5 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 5 :=
      fun hQK5 => hUnoK6 (hasClique_join_add hjp hPK1 hQK5)
    have hQge13 : 13 ≤ (Finset.univ \ P).card := by
      by_contra hlt
      exact hQcrit.1 (k5_free_le_12_alpha_le_3_six_colorable hQnoK5 (TihanyRamsey.alphaLe_induce hUα _)
        (by rw [card_coe_set]; omega))
    have hPpos : 1 ≤ P.card := Finset.card_pos.mpr hPne
    have hsum : P.card + (Finset.univ \ P).card = Fintype.card (U : Set V) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ]
      have := Finset.card_le_univ P; omega
    have hUcard14 : Fintype.card (U : Set V) = 14 := by omega
    have hPcard1 : P.card = 1 := by omega
    have hQcard13 : Fintype.card ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V)) = 13 := by
      rw [card_coe_set]; omega
    have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by rw [← card_coe_set]; omega)
    rcases Finset.card_eq_one.mp hPcard1 with ⟨p₀, hPeq⟩
    have hQα2 : AlphaLe (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 2 :=
      (k5_free_13_alpha_le_3_not_six_colorable_alpha_le_2 hQnoK5 (TihanyRamsey.alphaLe_induce hUα _)
        hQcard13 hQcrit.1).1
    refine ⟨p₀.1, ?_, ?_, ?_⟩
    · intro u hu
      have huU : u ∈ U := hUuniv ▸ Finset.mem_univ u
      have hu_notP : (⟨u, huU⟩ : (U : Set V)) ∉ P := by
        rw [hPeq, Finset.mem_singleton]; intro h; exact hu (congrArg Subtype.val h)
      exact hjp p₀ (by rw [hPeq]; simp) ⟨u, huU⟩ hu_notP
    · rintro ⟨S, hScl, hScard⟩
      let S' : Finset ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V)) :=
        S.map ⟨fun x => ⟨⟨x.1, hUuniv ▸ Finset.mem_univ x.1⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            rw [hPeq, Finset.mem_singleton]; intro h
            exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩⟩,
          fun x y h => Subtype.ext (congrArg (fun z => z.1.1) h)⟩
      apply hQnoK5
      refine ⟨S', ?_, by rw [Finset.card_map, hScard]⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hScl ha hb (fun h => hxy (by rw [h]))
    · intro I hIind
      let I' : Finset ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V)) :=
        I.map ⟨fun x => ⟨⟨x.1, hUuniv ▸ Finset.mem_univ x.1⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            rw [hPeq, Finset.mem_singleton]; intro h
            exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩⟩,
          fun x y h => Subtype.ext (congrArg (fun z => z.1.1) h)⟩
      have hI'ind : (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))).IsIndepSet (I' : Set _) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact hIind ha hb (fun h => hxy (by rw [h])) hadj
      have := hQα2 I' hI'ind
      simpa [I'] using this
  by_cases ha1_eq : a = 1
  · subst ha1_eq; obtain rfl : b = 7 := by omega
    exact extract_cone hjoin hAne hAcrit hBcrit
  · by_cases hb1_eq : b = 1
    · subst hb1_eq; obtain rfl : a = 7 := by omega
      have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) 7 := by
        rw [hcompl_eq]; exact hAcrit
      exact extract_cone (isJoinCut_compl hjoin) hBne hBcrit hAcrit'
    · exfalso
      by_cases hle : a ≤ b
      · exact rule_out hjoin (by omega) (by omega) hab hle hAcrit hBcrit
      · have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
        have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
          rw [hcompl_eq]; exact hAcrit
        exact rule_out (isJoinCut_compl hjoin) (by omega) (by omega) (by omega) (by omega) hBcrit hAcrit'

/-- **Theorem 2 (Exact Reduction of Erdős–Lovász–Tihany `(4, 6)` for `α(G) ≤ 3`):**
Every finite simple graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 8`, and `χ(G) ≥ 9` either is
`(4, 6)`-splittable, or contains a `9`-vertex-critical `(K₆, I₄)`-free induced subgraph `H`
of order `|V(H)| ∈ {18, 19}`! (All `|V| ≤ 16`, `|V| = 17`, and `|V| ≥ 20` are unconditionally resolved.) -/
theorem tihany_4_6_of_alpha_le_3_except_18_19 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hα : AlphaLe G 3) (hnoK9 : ¬ HasClique G 9)
    (hchi9 : ¬ Nonempty (G.Coloring (Fin 8))) :
    IsSplittable G 4 6 ∨
    ∃ U : Finset V, IsVertexCritical (G.induce (U : Set V)) 9 ∧
      ¬ HasClique (G.induce (U : Set V)) 6 ∧ (U.card = 18 ∨ U.card = 19) := by
  classical
  rcases exists_critical_subgraph (k := 9) (by omega) hchi9 with ⟨U, hUcrit⟩
  have hUα : AlphaLe (G.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK9 : ¬ HasClique (G.induce (U : Set V)) 9 := fun h => hnoK9 (hasClique_of_induce h)
  set H := G.induce (U : Set V)
  by_cases hle16 : Fintype.card (U : Set V) ≤ 16
  · left; apply isSplittable_of_induce
    rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A, hAne, hBne, hjoin⟩
    rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
      ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
    have handle_ab : ∀ {P : Finset (U : Set V)} {p q : ℕ},
        IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = 9 → p ≤ q →
        IsVertexCritical (H.induce (P : Set (U : Set V))) p →
        IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
        IsSplittable H 4 6 := by
      intro P p q hjp hp1 hq1 hpq hple hPcrit hQcrit
      have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
      have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl
      · obtain rfl : q = 8 := by omega
        have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK8 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 8 :=
          fun hQK8 => hUnoK9 (hasClique_join_add hjp hPK1 hQK8)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 5 :=
          tihany_4_5_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK8 hQcrit.1
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join_add_right (by omega) (by omega) (isJoinCut_compl hjp) hQsplit hPchi
      · obtain rfl : q = 7 := by omega
        have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK7 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 7 :=
          fun hQK7 => hUnoK9 (hasClique_join_add hjp hPK2 hQK7)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 4 :=
          tihany_4_4_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK7 hQcrit.1
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (2 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join_add_right (by omega) (by omega) (isJoinCut_compl hjp) hQsplit hPchi
      · obtain rfl : q = 6 := by omega
        by_cases hPK3 : HasClique (H.induce (P : Set (U : Set V))) 3
        · have hQnoK6 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 6 :=
            fun hQK6 => hUnoK9 (hasClique_join_add hjp hPK3 hQK6)
          have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 4 :=
            tihany_3_4_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK6 hQcrit.1
          have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 2 - 1))) := by
            rw [hcompl_eq]; exact hPcrit.1
          exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
        · have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) 2 2 :=
            tihany_2_2 hPK3 hPcrit.1
          exact isSplittable_join (s₂ := 2) (t₂ := 4) hjp (by omega) (by omega) (by omega) (by omega) hPsplit hQcrit.1
      · obtain rfl : q = 5 := by omega
        by_cases hPK4 : HasClique (H.induce (P : Set (U : Set V))) 4
        · have hQnoK5 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 5 :=
            fun hQK5 => hUnoK9 (hasClique_join_add hjp hPK4 hQK5)
          have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 3 :=
            tihany_3_3_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK5 hQcrit.1
          have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 3 - 1))) := by
            rw [hcompl_eq]; exact hPcrit.1
          exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
        · have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) 2 3 :=
            tihany_2_3 hPK4 hPcrit.1
          exact isSplittable_join (s₂ := 2) (t₂ := 3) hjp (by omega) (by omega) (by omega) (by omega) hPsplit hQcrit.1
    by_cases hle : a ≤ b
    · exact handle_ab hjoin ha1 hb1 hab hle hAcrit hBcrit
    · have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
        rw [hcompl_eq]; exact hAcrit
      exact handle_ab (isJoinCut_compl hjoin) hb1 ha1 (by omega) (by omega) hBcrit hAcrit'
  · by_cases hge20 : 20 ≤ Fintype.card (U : Set V)
    · left; exact isSplittable_of_induce (tihany_4_t_large_of_alpha_le_3 (by omega) hUα hUcrit.1 hge20)
    · -- Now |U| ∈ {17, 18, 19}. If H has a K₆, immediate (4, 6)-split!
      by_cases hK6 : HasClique H 6
      · left; apply isSplittable_of_induce
        rcases hK6 with ⟨Q, hQcl, hQcard⟩
        refine ⟨Finset.univ \ Q, Q, Finset.disjoint_sdiff.symm, ?_, ?_⟩
        · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα (Finset.univ \ Q))
          rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, hQcard]
          omega
        · exact not_colorable_induce_of_clique (by omega) ⟨hQcl, hQcard⟩
      · -- H is (K₆, I₄)-free on 17, 18, or 19 vertices!
        by_cases h17 : Fintype.card (U : Set V) = 17
        · -- Resolve |U| = 17 unconditionally!
          left; apply isSplittable_of_induce
          by_cases hα2 : AlphaLe H 2
          · exact tihany_all_of_alpha_le_2 (by omega) (by omega) hα2 hUnoK9 hUcrit.1
          · -- H contains an I₃ = I!
            have hexI3 : ∃ I : Finset (U : Set V), H.IsIndepSet (I : Set (U : Set V)) ∧ I.card = 3 := by
              unfold AlphaLe at hα2; push Not at hα2
              rcases hα2 with ⟨I, hIind, hIgt⟩
              exact ⟨I, hIind, by have := hUα I hIind; omega⟩
            rcases hexI3 with ⟨I, hIind, hIcard⟩
            set Wset : Finset (U : Set V) := Finset.univ \ I
            have hWcard : Fintype.card (Wset : Set (U : Set V)) = 14 := by
              rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, h17, hIcard]
            have hWchi8 : ¬ Nonempty ((H.induce (Wset : Set (U : Set V))).Coloring (Fin 7)) :=
              fun hc => hUcrit.1 (colorable_succ_of_indep_sdiff hIind hc)
            -- By the 14-vertex cone rigidity lemma, H[Wset] = {v₀} + B₁₃!
            rcases k6_free_14_not_seven_col_is_cone
              (fun h => hK6 (hasClique_of_induce h)) (TihanyRamsey.alphaLe_induce hUα Wset)
              hWcard hWchi8 with ⟨v₀', hv0_univ, hBnoK5', hBα2'⟩
            set v₀ : (U : Set V) := v₀'.1
            set Bset : Finset (U : Set V) := Wset.erase v₀
            have hv0_W : v₀ ∈ Wset := v₀'.2
            have hv0_notI : v₀ ∉ I := (Finset.mem_sdiff.mp hv0_W).2
            have hBcard : Bset.card = 13 := by
              rw [Finset.card_erase_of_mem hv0_W, Finset.card_sdiff_of_subset (Finset.subset_univ I),
                Finset.card_univ, h17, hIcard]
            have hv0_adj_B : ∀ b ∈ Bset, H.Adj v₀ b := by
              intro b hb
              have hne : (⟨b, (Finset.mem_erase.mp hb).2⟩ : (Wset : Set (U : Set V))) ≠ v₀' :=
                fun h => (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h)
              exact hv0_univ ⟨b, (Finset.mem_erase.mp hb).2⟩ hne
            have hBnoK5 : ¬ HasClique (H.induce (Bset : Set (U : Set V))) 5 := by
              rintro ⟨S, hScl, hScard⟩
              let fBW : ↥(Bset : Set ↥(U : Set V)) ↪ ↥((Finset.univ.erase v₀' : Finset ↥(Wset : Set ↥(U : Set V))) : Set ↥(Wset : Set ↥(U : Set V))) :=
                ⟨fun x => ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩,
                  fun a b h => Subtype.ext (by simpa using congrArg (fun z => z.1.1) h)⟩
              let S' := S.map fBW
              apply hBnoK5'
              refine ⟨S', ?_, by rw [Finset.card_map, hScard]⟩
              intro x hx y hy hxy
              rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
              rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
              exact hScl ha hb (fun h => hxy (by rw [h]))
            have hBα2 : AlphaLe (H.induce (Bset : Set (U : Set V))) 2 := by
              intro S hSind
              let fBW : ↥(Bset : Set ↥(U : Set V)) ↪ ↥((Finset.univ.erase v₀' : Finset ↥(Wset : Set ↥(U : Set V))) : Set ↥(Wset : Set ↥(U : Set V))) :=
                ⟨fun x => ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩,
                  fun a b h => Subtype.ext (by simpa using congrArg (fun z => z.1.1) h)⟩
              let S' := S.map fBW
              have hS'ind : ((H.induce (Wset : Set (U : Set V))).induce ((Finset.univ.erase v₀' : Finset _) : Set _)).IsIndepSet (S' : Set _) := by
                intro x hx y hy hxy hadj
                rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
                rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
                exact hSind ha hb (fun h => hxy (by rw [h])) hadj
              have := hBα2' S' hS'ind
              simpa [S'] using this
            -- Check whether v₀ is adjacent to ALL of I (universal vertex -> join -> (4, 5) lifts to (4, 6)!)
            by_cases hv0_all : ∀ x ∈ I, H.Adj v₀ x
            · have hjoin_v0 : IsJoinCut H {v₀} := by
                intro u hu w hw
                rw [Finset.mem_singleton] at hu; subst hu
                rw [Finset.mem_singleton] at hw
                by_cases hwI : w ∈ I
                · exact hv0_all w hwI
                · exact hv0_adj_B w (Finset.mem_erase.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwI⟩⟩)
              have hrest_chi : ¬ Nonempty ((H.induce ((Finset.univ \ {v₀} : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin 7)) := by
                intro hc
                have hind : H.IsIndepSet (({v₀} : Finset (U : Set V)) : Set (U : Set V)) := by
                  intro x hx y hy hxy; simp at hx hy; exact absurd (hx.trans hy.symm) hxy
                exact hUcrit.1 (colorable_succ_of_indep_sdiff hind hc)
              have hrest_noK8 : ¬ HasClique (H.induce ((Finset.univ \ {v₀} : Finset (U : Set V)) : Set (U : Set V))) 8 := by
                intro hK8
                have hv0K1 : HasClique (H.induce (({v₀} : Finset (U : Set V)) : Set (U : Set V))) 1 := by
                  refine ⟨{⟨v₀, by simp⟩}, ?_, Finset.card_singleton _⟩
                  intro x hx y hy hxy; simp at hx hy; exact absurd (hx.trans hy.symm) hxy
                exact hUnoK9 (hasClique_join_add hjoin_v0 hv0K1 hK8)
              have hrest_split : IsSplittable (H.induce ((Finset.univ \ {v₀} : Finset (U : Set V)) : Set (U : Set V))) 4 5 :=
                tihany_4_5_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hrest_noK8 hrest_chi
              have hcompl_eq : Finset.univ \ (Finset.univ \ {v₀}) = ({v₀} : Finset (U : Set V)) := by ext x; simp
              have hv0_chi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ {v₀}) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 - 1))) := by
                rw [hcompl_eq]; intro ⟨c⟩; exact Fin.elim0 (c ⟨v₀, by simp⟩)
              exact isSplittable_join_add_right (by omega) (by omega) (isJoinCut_compl hjoin_v0) hrest_split hv0_chi
            · -- v₀ is NOT adjacent to at least one vertex of I -> construct an 8-coloring of H (contradiction!)
              exfalso; apply hUcrit.1
              -- Helper: for any x ∈ I adjacent to v₀, |Bset \ N_B(x)| ≥ 5 (since N_B(x) is (K₄, I₃)-free)!
              let M : ↥(U : Set V) → Finset ↥(U : Set V) := fun x => Bset.filter (fun b => ¬ H.Adj x b)
              have hM_ge5 : ∀ x ∈ I, H.Adj v₀ x → 5 ≤ (M x).card := by
                intro x hxI hv0x
                let Nx : Finset (U : Set V) := Bset.filter (fun b => H.Adj x b)
                have hN_le8 : Nx.card ≤ 8 := by
                  by_contra hgt
                  have h9 : 9 ≤ Fintype.card (Nx : Set (U : Set V)) := by rw [card_coe_set]; omega
                  rcases ramsey_4_3 (H.induce (Nx : Set (U : Set V))) h9 with hK4 | hI3
                  · -- K₄ in Nx together with {v₀, x} forms a K₆ in H!
                    rcases hK4 with ⟨S, hScl, hScard⟩
                    let emb : (Nx : Set (U : Set V)) ↪ (U : Set V) := ⟨Subtype.val, Subtype.val_injective⟩
                    set S' : Finset (U : Set V) := S.map emb
                    have hv0_notS : v₀ ∉ S' := fun h => by
                      rcases Finset.mem_map.mp h with ⟨u, _, hu⟩
                      dsimp [emb] at hu
                      exact (Finset.mem_erase.mp (Finset.mem_filter.mp u.2).1).1 hu
                    have hx_notS : x ∉ S' := fun h => by
                      rcases Finset.mem_map.mp h with ⟨u, _, hu⟩
                      dsimp [emb] at hu
                      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp u.2).1).2).2 (hu ▸ hxI)
                    have hK6' : HasClique H 6 := by
                      refine ⟨insert v₀ (insert x S'), ?_, ?_⟩
                      · intro a ha b hb hab
                        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
                        rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
                        · exact absurd rfl hab
                        · exact hv0x
                        · rcases Finset.mem_map.mp hb with ⟨u, _, rfl⟩; exact hv0_adj_B u.1 (Finset.mem_filter.mp u.2).1
                        · exact hv0x.symm
                        · exact absurd rfl hab
                        · rcases Finset.mem_map.mp hb with ⟨u, _, rfl⟩; exact (Finset.mem_filter.mp u.2).2
                        · rcases Finset.mem_map.mp ha with ⟨u, _, rfl⟩; exact (hv0_adj_B u.1 (Finset.mem_filter.mp u.2).1).symm
                        · rcases Finset.mem_map.mp ha with ⟨u, _, rfl⟩; exact ((Finset.mem_filter.mp u.2).2).symm
                        · rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
                          rcases Finset.mem_map.mp hb with ⟨w, hw, rfl⟩
                          exact hScl hu hw (fun h => hab (congrArg Subtype.val h))
                      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hx_notS,
                          Finset.card_map, hScard]
                        simp only [Finset.mem_insert, not_or]; exact ⟨H.ne_of_adj hv0x, hv0_notS⟩
                    exact hK6 hK6'
                  · -- I₃ in Nx ⊆ Bset contradicts α(B) ≤ 2!
                    rcases hI3 with ⟨S, hSind, hScard⟩
                    let S' : Finset (Bset : Set (U : Set V)) :=
                      S.map ⟨fun u => ⟨u.1, (Finset.mem_filter.mp u.2).1⟩,
                        fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
                    have hS'ind : (H.induce (Bset : Set (U : Set V))).IsIndepSet (S' : Set _) := by
                      intro a ha b hb hab hadj
                      rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
                      rcases Finset.mem_map.mp hb with ⟨w, hw, rfl⟩
                      exact hSind hu hw (fun h => hab (by rw [h])) hadj
                    have := hBα2 S' hS'ind
                    rw [Finset.card_map, hScard] at this; omega
                have hsum : Nx.card + (M x).card = Bset.card :=
                  Finset.card_filter_add_card_filter_not (s := Bset) (p := fun b => H.Adj x b)
                omega
              -- Partition I into I_adj = {x ∈ I | v₀ ~ x} and I_na = {x ∈ I | v₀ ≁ x}
              let Iadj := I.filter (fun x => H.Adj v₀ x)
              let Ina := I.filter (fun x => ¬ H.Adj v₀ x)
              have hIsum : Iadj.card + Ina.card = 3 := by
                rw [← hIcard]; exact Finset.card_filter_add_card_filter_not (fun x => H.Adj v₀ x)
              have hIna_pos : 1 ≤ Ina.card := by
                push Not at hv0_all; rcases hv0_all with ⟨x, hxI, hna⟩
                exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxI, hna⟩⟩
              have hIna_le2 : Ina.card ≤ 2 := by
                by_contra hgt
                have hIna_eq : Ina = I := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ I) (by omega)
                have hind4 : H.IsIndepSet ((insert v₀ I : Finset (U : Set V)) : Set (U : Set V)) := by
                  intro p hp q hq hpq hadj
                  simp only [Finset.mem_coe, Finset.mem_insert] at hp hq
                  rcases hp with rfl | hp <;> rcases hq with rfl | hq
                  · exact absurd rfl hpq
                  · have hq' : q ∈ Ina := hIna_eq ▸ hq; exact (Finset.mem_filter.mp hq').2 hadj
                  · have hp' : p ∈ Ina := hIna_eq ▸ hp; exact (Finset.mem_filter.mp hp').2 hadj.symm
                  · exact hIind hp hq hpq hadj
                have h4 := hUα (insert v₀ I) hind4
                rw [Finset.card_insert_of_notMem hv0_notI, hIcard] at h4; omega
              have hIna_cases : Ina.card = 2 ∨ Ina.card = 1 := by omega
              rcases hIna_cases with hIna2 | hIna1
              · -- Subcase a: |Ina| = 2, |Iadj| = 1 -> color {v₀} ∪ Ina (color 7), {x₃, b} (color 6), B \ {b} (6 colors)!
                have hIadj1 : Iadj.card = 1 := by omega
                rcases Finset.card_eq_one.mp hIadj1 with ⟨x₃, hIadj_eq⟩
                have hx3_in : x₃ ∈ Iadj := by rw [hIadj_eq]; simp
                have hx3I : x₃ ∈ I := (Finset.mem_filter.mp hx3_in).1
                have hv0x3 : H.Adj v₀ x₃ := (Finset.mem_filter.mp hx3_in).2
                have hMx3_ne : (M x₃).Nonempty := Finset.card_pos.mp (by have := hM_ge5 x₃ hx3I hv0x3; omega)
                rcases hMx3_ne with ⟨b, hbM⟩
                have hbB : b ∈ Bset := (Finset.mem_filter.mp hbM).1
                set J₁ : Finset (U : Set V) := insert v₀ Ina
                set J₂ : Finset (U : Set V) := {x₃, b}
                have hJ1_ind : H.IsIndepSet (J₁ : Set (U : Set V)) := by
                  intro p hp q hq hpq hadj
                  simp only [J₁, Finset.mem_coe, Finset.mem_insert] at hp hq
                  rcases hp with rfl | hp <;> rcases hq with rfl | hq
                  · exact absurd rfl hpq
                  · exact (Finset.mem_filter.mp hq).2 hadj
                  · exact (Finset.mem_filter.mp hp).2 hadj.symm
                  · exact hIind (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq hadj
                have hJ2_ind : H.IsIndepSet (J₂ : Set (U : Set V)) := by
                  intro p hp q hq hpq hadj
                  simp only [J₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
                  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
                  · exact absurd rfl hpq
                  · exact (Finset.mem_filter.mp hbM).2 hadj
                  · exact (Finset.mem_filter.mp hbM).2 hadj.symm
                  · exact absurd rfl hpq
                set B' : Finset (U : Set V) := Bset.erase b
                have hB'card : Fintype.card (B' : Set (U : Set V)) ≤ 12 := by
                  rw [card_coe_set, Finset.card_erase_of_mem hbB, hBcard]
                have hB'noK5 : ¬ HasClique (H.induce (B' : Set (U : Set V))) 5 := by
                  rintro ⟨S, hScl, hScard⟩
                  let S' : Finset (Bset : Set (U : Set V)) :=
                    S.map ⟨fun u => ⟨u.1, Finset.mem_of_mem_erase u.2⟩,
                      fun p q h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
                  apply hBnoK5
                  refine ⟨S', ?_, by rw [Finset.card_map, hScard]⟩
                  intro p hp q hq hpq
                  rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
                  rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
                  exact hScl hp' hq' (fun h => hpq (by rw [h]))
                rcases k5_free_le_12_alpha_le_3_six_colorable hB'noK5 (TihanyRamsey.alphaLe_induce hUα B') hB'card with ⟨cB⟩
                -- Assemble explicit 8-coloring of H!
                let col : ↥(U : Set V) → Fin 8 := fun z =>
                  if z ∈ J₁ then 7
                  else if z ∈ J₂ then 6
                  else if hz : z ∈ B' then ⟨(cB ⟨z, hz⟩).val, by omega⟩
                  else 0
                have hcover : ∀ z : (U : Set V), z ∉ J₁ → z ∉ J₂ → z ∈ B' := by
                  intro z hz1 hz2
                  have hz_notI : z ∉ I := by
                    intro hzI
                    by_cases hzv : H.Adj v₀ z
                    · have : z ∈ Iadj := Finset.mem_filter.mpr ⟨hzI, hzv⟩
                      rw [hIadj_eq, Finset.mem_singleton] at this
                      exact hz2 (by simp [J₂, this])
                    · exact hz1 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzI, hzv⟩))
                  have hzv0 : z ≠ v₀ := fun h => hz1 (by simp [J₁, h])
                  have hzb : z ≠ b := fun h => hz2 (by simp [J₂, h])
                  exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hzv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notI⟩⟩⟩
                refine ⟨SimpleGraph.Coloring.mk col ?_⟩
                intro p q hpq heq
                have hval : (col p).val = (col q).val := congrArg Fin.val heq
                by_cases hp1 : p ∈ J₁ <;> by_cases hq1 : q ∈ J₁
                · exact hJ1_ind hp1 hq1 (H.ne_of_adj hpq) hpq
                · by_cases hq2 : q ∈ J₂
                  · simp [col, hp1, hq1, hq2] at hval
                  · have hqB := hcover q hq1 hq2
                    simp only [col, if_pos hp1, if_neg hq1, if_neg hq2, dif_pos hqB] at hval
                    have := (cB ⟨q, hqB⟩).isLt; dsimp at hval; omega
                · by_cases hp2 : p ∈ J₂
                  · simp [col, hp1, hp2, hq1] at hval
                  · have hpB := hcover p hp1 hp2
                    simp only [col, if_neg hp1, if_neg hp2, dif_pos hpB, if_pos hq1] at hval
                    have := (cB ⟨p, hpB⟩).isLt; dsimp at hval; omega
                · by_cases hp2 : p ∈ J₂ <;> by_cases hq2 : q ∈ J₂
                  · exact hJ2_ind hp2 hq2 (H.ne_of_adj hpq) hpq
                  · have hqB := hcover q hq1 hq2
                    simp only [col, if_neg hp1, if_pos hp2, if_neg hq1, if_neg hq2, dif_pos hqB] at hval
                    have := (cB ⟨q, hqB⟩).isLt; dsimp at hval; omega
                  · have hpB := hcover p hp1 hp2
                    simp only [col, if_neg hp1, if_neg hp2, dif_pos hpB, if_neg hq1, if_pos hq2] at hval
                    have := (cB ⟨p, hpB⟩).isLt; dsimp at hval; omega
                  · have hpB := hcover p hp1 hp2
                    have hqB := hcover q hq1 hq2
                    simp only [col, if_neg hp1, if_neg hp2, dif_pos hpB, if_neg hq1, if_neg hq2, dif_pos hqB] at hval
                    exact cB.valid (show (H.induce (B' : Set _)).Adj ⟨p, hpB⟩ ⟨q, hqB⟩ from hpq)
                      (Fin.ext (by simpa using hval))
              · -- Subcase b: |Ina| = 1 ({x₁}), |Iadj| = 2 ({x₂, x₃})!
                have hIadj2 : Iadj.card = 2 := by omega
                rcases Finset.card_eq_one.mp hIna1 with ⟨x₁, hIna_eq⟩
                rcases Finset.card_eq_two.mp hIadj2 with ⟨x₂, x₃, hx23, hIadj_eq⟩
                have hx1_in : x₁ ∈ Ina := by rw [hIna_eq]; simp
                have hx2_in : x₂ ∈ Iadj := by rw [hIadj_eq]; simp
                have hx3_in : x₃ ∈ Iadj := by rw [hIadj_eq]; simp
                have hx1I : x₁ ∈ I := (Finset.mem_filter.mp hx1_in).1
                have hx2I : x₂ ∈ I := (Finset.mem_filter.mp hx2_in).1
                have hx3I : x₃ ∈ I := (Finset.mem_filter.mp hx3_in).1
                have hM2_5 : 5 ≤ (M x₂).card := hM_ge5 x₂ hx2I (Finset.mem_filter.mp hx2_in).2
                have hM3_5 : 5 ≤ (M x₃).card := hM_ge5 x₃ hx3I (Finset.mem_filter.mp hx3_in).2
                set J₁ : Finset (U : Set V) := {v₀, x₁}
                have hJ1_ind : H.IsIndepSet (J₁ : Set (U : Set V)) := by
                  intro p hp q hq hpq hadj
                  simp only [J₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
                  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
                  · exact absurd rfl hpq
                  · exact (Finset.mem_filter.mp hx1_in).2 hadj
                  · exact (Finset.mem_filter.mp hx1_in).2 hadj.symm
                  · exact absurd rfl hpq
                by_cases hM23 : (M x₂ ∩ M x₃).Nonempty
                · -- Common non-neighbor b ∈ M x₂ ∩ M x₃ -> J₁ = {v₀, x₁}, J₂ = {x₂, x₃, b}, B \ {b} (6-col)!
                  rcases hM23 with ⟨b, hb23⟩
                  have hb2 := (Finset.mem_inter.mp hb23).1
                  have hb3 := (Finset.mem_inter.mp hb23).2
                  have hbB : b ∈ Bset := (Finset.mem_filter.mp hb2).1
                  set J₂ : Finset (U : Set V) := {x₂, x₃, b}
                  have hJ2_ind : H.IsIndepSet (J₂ : Set (U : Set V)) := by
                    intro p hp q hq hpq hadj
                    simp only [J₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
                    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                    · exact absurd rfl hpq
                    · exact hIind hx2I hx3I hx23 hadj
                    · exact (Finset.mem_filter.mp hb2).2 hadj
                    · exact hIind hx3I hx2I hx23.symm hadj
                    · exact absurd rfl hpq
                    · exact (Finset.mem_filter.mp hb3).2 hadj
                    · exact (Finset.mem_filter.mp hb2).2 hadj.symm
                    · exact (Finset.mem_filter.mp hb3).2 hadj.symm
                    · exact absurd rfl hpq
                  set B' : Finset (U : Set V) := Bset.erase b
                  have hB'card : Fintype.card (B' : Set (U : Set V)) ≤ 12 := by
                    rw [card_coe_set, Finset.card_erase_of_mem hbB, hBcard]
                  have hB'noK5 : ¬ HasClique (H.induce (B' : Set (U : Set V))) 5 := by
                    rintro ⟨S, hScl, hScard⟩
                    let S' : Finset (Bset : Set (U : Set V)) :=
                      S.map ⟨fun u => ⟨u.1, Finset.mem_of_mem_erase u.2⟩,
                        fun p q h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
                    apply hBnoK5
                    refine ⟨S', ?_, by rw [Finset.card_map, hScard]⟩
                    intro p hp q hq hpq
                    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
                    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
                    exact hScl hp' hq' (fun h => hpq (by rw [h]))
                  rcases k5_free_le_12_alpha_le_3_six_colorable hB'noK5 (TihanyRamsey.alphaLe_induce hUα B') hB'card with ⟨cB⟩
                  let col : ↥(U : Set V) → Fin 8 := fun z =>
                    if z ∈ J₁ then 7
                    else if z ∈ J₂ then 6
                    else if hz : z ∈ B' then ⟨(cB ⟨z, hz⟩).val, by omega⟩
                    else 0
                  have hcover : ∀ z : (U : Set V), z ∉ J₁ → z ∉ J₂ → z ∈ B' := by
                    intro z hz1 hz2
                    have hz_notI : z ∉ I := by
                      intro hzI
                      by_cases hzv : H.Adj v₀ z
                      · have : z ∈ Iadj := Finset.mem_filter.mpr ⟨hzI, hzv⟩
                        rw [hIadj_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                        rcases this with rfl | rfl <;> exact hz2 (by simp [J₂])
                      · have : z ∈ Ina := Finset.mem_filter.mpr ⟨hzI, hzv⟩
                        rw [hIna_eq, Finset.mem_singleton] at this
                        exact hz1 (by simp [J₁, this])
                    have hzv0 : z ≠ v₀ := fun h => hz1 (by simp [J₁, h])
                    have hzb : z ≠ b := fun h => hz2 (by simp [J₂, h])
                    exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hzv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notI⟩⟩⟩
                  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
                  intro p q hpq heq
                  have hval : (col p).val = (col q).val := congrArg Fin.val heq
                  by_cases hp1 : p ∈ J₁ <;> by_cases hq1 : q ∈ J₁
                  · exact hJ1_ind hp1 hq1 (H.ne_of_adj hpq) hpq
                  · by_cases hq2 : q ∈ J₂
                    · simp [col, hp1, hq1, hq2] at hval
                    · have hqB := hcover q hq1 hq2
                      simp only [col, if_pos hp1, if_neg hq1, if_neg hq2, dif_pos hqB] at hval
                      have := (cB ⟨q, hqB⟩).isLt; dsimp at hval; omega
                  · by_cases hp2 : p ∈ J₂
                    · simp [col, hp1, hp2, hq1] at hval
                    · have hpB := hcover p hp1 hp2
                      simp only [col, if_neg hp1, if_neg hp2, dif_pos hpB, if_pos hq1] at hval
                      have := (cB ⟨p, hpB⟩).isLt; dsimp at hval; omega
                  · by_cases hp2 : p ∈ J₂ <;> by_cases hq2 : q ∈ J₂
                    · exact hJ2_ind hp2 hq2 (H.ne_of_adj hpq) hpq
                    · have hqB := hcover q hq1 hq2
                      simp only [col, if_neg hp1, if_pos hp2, if_neg hq1, if_neg hq2, dif_pos hqB] at hval
                      have := (cB ⟨q, hqB⟩).isLt; dsimp at hval; omega
                    · have hpB := hcover p hp1 hp2
                      simp only [col, if_neg hp1, if_neg hp2, dif_pos hpB, if_neg hq1, if_pos hq2] at hval
                      have := (cB ⟨p, hpB⟩).isLt; dsimp at hval; omega
                    · have hpB := hcover p hp1 hp2
                      have hqB := hcover q hq1 hq2
                      simp only [col, if_neg hp1, if_neg hp2, dif_pos hpB, if_neg hq1, if_neg hq2, dif_pos hqB] at hval
                      exact cB.valid (show (H.induce (B' : Set _)).Adj ⟨p, hpB⟩ ⟨q, hqB⟩ from hpq) (Fin.ext (by simpa using hval))
                · -- M x₂ and M x₃ are disjoint, each of size ≥ 5 inside K₅-free B -> each has a non-edge!
                  have hdisj23 : Disjoint (M x₂) (M x₃) :=
                    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hM23)
                  have hex_nonedge : ∀ S : Finset (U : Set V), S ⊆ Bset → 5 ≤ S.card →
                      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ¬ H.Adj u w := by
                    intro S hSB hS5
                    by_contra hall; push Not at hall
                    rcases Finset.exists_subset_card_eq hS5 with ⟨K, hKS, hKc⟩
                    let K' : Finset (Bset : Set (U : Set V)) :=
                      K.attach.map ⟨fun u => ⟨u.1, hSB (hKS u.2)⟩,
                        fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
                    apply hBnoK5
                    refine ⟨K', ?_, by rw [Finset.card_map, Finset.card_attach, hKc]⟩
                    intro p hp q hq hpq
                    rcases Finset.mem_map.mp hp with ⟨p', _, rfl⟩
                    rcases Finset.mem_map.mp hq with ⟨q', _, rfl⟩
                    exact hall p'.1 (hKS p'.2) q'.1 (hKS q'.2) (fun h => hpq (Subtype.ext h))
                  rcases hex_nonedge (M x₂) (Finset.filter_subset _ _) hM2_5 with ⟨u₂, hu2, w₂, hw2, huw2, hna2⟩
                  rcases hex_nonedge (M x₃) (Finset.filter_subset _ _) hM3_5 with ⟨u₃, hu3, w₃, hw3, huw3, hna3⟩
                  set J₂ : Finset (U : Set V) := {x₂, u₂, w₂}
                  set J₃ : Finset (U : Set V) := {x₃, u₃, w₃}
                  have hJ2_ind : H.IsIndepSet (J₂ : Set (U : Set V)) := by
                    intro p hp q hq hpq hadj
                    simp only [J₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
                    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                    · exact absurd rfl hpq
                    · exact (Finset.mem_filter.mp hu2).2 hadj
                    · exact (Finset.mem_filter.mp hw2).2 hadj
                    · exact (Finset.mem_filter.mp hu2).2 hadj.symm
                    · exact absurd rfl hpq
                    · exact hna2 hadj
                    · exact (Finset.mem_filter.mp hw2).2 hadj.symm
                    · exact hna2 hadj.symm
                    · exact absurd rfl hpq
                  have hJ3_ind : H.IsIndepSet (J₃ : Set (U : Set V)) := by
                    intro p hp q hq hpq hadj
                    simp only [J₃, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
                    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                    · exact absurd rfl hpq
                    · exact (Finset.mem_filter.mp hu3).2 hadj
                    · exact (Finset.mem_filter.mp hw3).2 hadj
                    · exact (Finset.mem_filter.mp hu3).2 hadj.symm
                    · exact absurd rfl hpq
                    · exact hna3 hadj
                    · exact (Finset.mem_filter.mp hw3).2 hadj.symm
                    · exact hna3 hadj.symm
                    · exact absurd rfl hpq
                  -- Remaining 9 vertices B' = Bset \ {u₂, w₂, u₃, w₃} are (K₅, I₄)-free -> 5-colorable!
                  set rem4 : Finset (U : Set V) := {u₂, w₂, u₃, w₃}
                  have hrem4_sub : rem4 ⊆ Bset := by
                    intro z hz; simp only [rem4, Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl | rfl
                    · exact (Finset.mem_filter.mp hu2).1
                    · exact (Finset.mem_filter.mp hw2).1
                    · exact (Finset.mem_filter.mp hu3).1
                    · exact (Finset.mem_filter.mp hw3).1
                  have hrem4_card : rem4.card = 4 := by
                    have hne1 : u₂ ≠ u₃ := fun h => Finset.disjoint_left.mp hdisj23 hu2 (h ▸ hu3)
                    have hne2 : u₂ ≠ w₃ := fun h => Finset.disjoint_left.mp hdisj23 hu2 (h ▸ hw3)
                    have hne3 : w₂ ≠ u₃ := fun h => Finset.disjoint_left.mp hdisj23 hw2 (h ▸ hu3)
                    have hne4 : w₂ ≠ w₃ := fun h => Finset.disjoint_left.mp hdisj23 hw2 (h ▸ hw3)
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair huw3]
                    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne3, hne4⟩
                    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huw2, hne1, hne2⟩
                  set B' : Finset (U : Set V) := Bset \ rem4
                  have hB'card : Fintype.card (B' : Set (U : Set V)) ≤ 9 := by
                    rw [card_coe_set, Finset.card_sdiff_of_subset hrem4_sub, hBcard, hrem4_card]
                  have hB'noK5 : ¬ HasClique (H.induce (B' : Set (U : Set V))) 5 := by
                    rintro ⟨S, hScl, hScard⟩
                    let S' : Finset (Bset : Set (U : Set V)) :=
                      S.map ⟨fun u => ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩,
                        fun p q h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
                    apply hBnoK5
                    refine ⟨S', ?_, by rw [Finset.card_map, hScard]⟩
                    intro p hp q hq hpq
                    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
                    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
                    exact hScl hp' hq' (fun h => hpq (by rw [h]))
                  rcases k5_free_le_9_alpha_le_3_five_colorable hB'noK5 (TihanyRamsey.alphaLe_induce hUα B') hB'card with ⟨cB⟩
                  let col : ↥(U : Set V) → Fin 8 := fun z =>
                    if z ∈ J₁ then 7
                    else if z ∈ J₂ then 6
                    else if z ∈ J₃ then 5
                    else if hz : z ∈ B' then ⟨(cB ⟨z, hz⟩).val, by omega⟩
                    else 0
                  have hcover : ∀ z : (U : Set V), z ∉ J₁ → z ∉ J₂ → z ∉ J₃ → z ∈ B' := by
                    intro z hz1 hz2 hz3
                    have hz_notI : z ∉ I := by
                      intro hzI
                      by_cases hzv : H.Adj v₀ z
                      · have : z ∈ Iadj := Finset.mem_filter.mpr ⟨hzI, hzv⟩
                        rw [hIadj_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                        rcases this with rfl | rfl
                        · exact hz2 (by simp [J₂])
                        · exact hz3 (by simp [J₃])
                      · have : z ∈ Ina := Finset.mem_filter.mpr ⟨hzI, hzv⟩
                        rw [hIna_eq, Finset.mem_singleton] at this
                        exact hz1 (by simp [J₁, this])
                    have hzv0 : z ≠ v₀ := fun h => hz1 (by simp [J₁, h])
                    have hzB : z ∈ Bset := Finset.mem_erase.mpr ⟨hzv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notI⟩⟩
                    refine Finset.mem_sdiff.mpr ⟨hzB, ?_⟩
                    simp only [rem4, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hz2 (by simp [J₂, h]), fun h => hz2 (by simp [J₂, h]),
                           fun h => hz3 (by simp [J₃, h]), fun h => hz3 (by simp [J₃, h])⟩
                  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
                  intro p q hpq heq
                  have hval : (col p).val = (col q).val := congrArg Fin.val heq
                  by_cases hp1 : p ∈ J₁ <;> by_cases hq1 : q ∈ J₁
                  · exact hJ1_ind hp1 hq1 (H.ne_of_adj hpq) hpq
                  · by_cases hq2 : q ∈ J₂
                    · simp [col, hp1, hq1, hq2] at hval
                    · by_cases hq3 : q ∈ J₃
                      · simp [col, hp1, hq1, hq2, hq3] at hval
                      · have hqB := hcover q hq1 hq2 hq3
                        simp only [col, if_pos hp1, if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqB] at hval
                        have := (cB ⟨q, hqB⟩).isLt; dsimp at hval; omega
                  · by_cases hp2 : p ∈ J₂
                    · simp [col, hp1, hp2, hq1] at hval
                    · by_cases hp3 : p ∈ J₃
                      · simp [col, hp1, hp2, hp3, hq1] at hval
                      · have hpB := hcover p hp1 hp2 hp3
                        simp only [col, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpB, if_pos hq1] at hval
                        have := (cB ⟨p, hpB⟩).isLt; dsimp at hval; omega
                  · by_cases hp2 : p ∈ J₂ <;> by_cases hq2 : q ∈ J₂
                    · exact hJ2_ind hp2 hq2 (H.ne_of_adj hpq) hpq
                    · by_cases hq3 : q ∈ J₃
                      · simp [col, hp1, hp2, hq1, hq2, hq3] at hval
                      · have hqB := hcover q hq1 hq2 hq3
                        simp only [col, if_neg hp1, if_pos hp2, if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqB] at hval
                        have := (cB ⟨q, hqB⟩).isLt; dsimp at hval; omega
                    · by_cases hp3 : p ∈ J₃
                      · simp [col, hp1, hp2, hp3, hq1, hq2] at hval
                      · have hpB := hcover p hp1 hp2 hp3
                        simp only [col, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpB, if_neg hq1, if_pos hq2] at hval
                        have := (cB ⟨p, hpB⟩).isLt; dsimp at hval; omega
                    · by_cases hp3 : p ∈ J₃ <;> by_cases hq3 : q ∈ J₃
                      · exact hJ3_ind hp3 hq3 (H.ne_of_adj hpq) hpq
                      · have hqB := hcover q hq1 hq2 hq3
                        simp only [col, if_neg hp1, if_neg hp2, if_pos hp3, if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqB] at hval
                        have := (cB ⟨q, hqB⟩).isLt; dsimp at hval; omega
                      · have hpB := hcover p hp1 hp2 hp3
                        simp only [col, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpB, if_neg hq1, if_neg hq2, if_pos hq3] at hval
                        have := (cB ⟨p, hpB⟩).isLt; dsimp at hval; omega
                      · have hpB := hcover p hp1 hp2 hp3
                        have hqB := hcover q hq1 hq2 hq3
                        simp only [col, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpB,
                                   if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqB] at hval
                        exact cB.valid (show (H.induce (B' : Set _)).Adj ⟨p, hpB⟩ ⟨q, hqB⟩ from hpq) (Fin.ext (by simpa using hval))
        · -- Residual orders |U| ∈ {18, 19} with (K₆, I₄)-free!
          right
          refine ⟨U, hUcrit, hK6, ?_⟩
          rw [card_coe_set] at hle16 hge20 h17
          omega

/-- **Theorem 3 (Reduction of Erdős–Lovász–Tihany `(5, 5)` for `α(G) ≤ 3`):**
Every finite simple graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 8`, and `χ(G) ≥ 9` either is
`(5, 5)`-splittable, or contains a `9`-vertex-critical induced subgraph `H` that either
has order `17` (containing a `K₅`) or is `(K₅, I₄)`-free of order `20 ≤ |V(H)| ≤ 24`! -/
theorem tihany_5_5_of_alpha_le_3_reduction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hα : AlphaLe G 3) (hnoK9 : ¬ HasClique G 9)
    (hchi9 : ¬ Nonempty (G.Coloring (Fin 8))) :
    IsSplittable G 5 5 ∨
    ∃ U : Finset V, IsVertexCritical (G.induce (U : Set V)) 9 ∧
      ((U.card = 17 ∧ HasClique (G.induce (U : Set V)) 5) ∨
       (¬ HasClique (G.induce (U : Set V)) 5 ∧ 20 ≤ U.card)) := by
  classical
  rcases exists_critical_subgraph (k := 9) (by omega) hchi9 with ⟨U, hUcrit⟩
  have hUα : AlphaLe (G.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK9 : ¬ HasClique (G.induce (U : Set V)) 9 := fun h => hnoK9 (hasClique_of_induce h)
  set H := G.induce (U : Set V)
  by_cases hle16 : Fintype.card (U : Set V) ≤ 16
  · left; apply isSplittable_of_induce
    rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A, hAne, hBne, hjoin⟩
    rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
      ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
    have handle_ab : ∀ {P : Finset (U : Set V)} {p q : ℕ},
        IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = 9 → p ≤ q →
        IsVertexCritical (H.induce (P : Set (U : Set V))) p →
        IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
        IsSplittable H 5 5 := by
      intro P p q hjp hp1 hq1 hpq hple hPcrit hQcrit
      have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
      have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl
      · obtain rfl : q = 8 := by omega
        have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK8 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 8 :=
          fun hQK8 => hUnoK9 (hasClique_join_add hjp hPK1 hQK8)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 5 :=
          tihany_4_5_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK8 hQcrit.1
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join_add_left (by omega) (by omega) (isJoinCut_compl hjp) hQsplit hPchi
      · obtain rfl : q = 7 := by omega
        have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK7 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 7 :=
          fun hQK7 => hUnoK9 (hasClique_join_add hjp hPK2 hQK7)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 4 :=
          tihany_4_4_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK7 hQcrit.1
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
      · obtain rfl : q = 6 := by omega
        by_cases hPK3 : HasClique (H.induce (P : Set (U : Set V))) 3
        · have hQnoK6 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 6 :=
            fun hQK6 => hUnoK9 (hasClique_join_add hjp hPK3 hQK6)
          have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 4 :=
            tihany_3_4_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK6 hQcrit.1
          have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (2 + 1 - 1))) := by
            rw [hcompl_eq]; exact hPcrit.1
          exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
        · have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) 2 2 :=
            tihany_2_2 hPK3 hPcrit.1
          exact isSplittable_join (s₂ := 3) (t₂ := 3) hjp (by omega) (by omega) (by omega) (by omega) hPsplit hQcrit.1
      · obtain rfl : q = 5 := by omega
        by_cases hPK4 : HasClique (H.induce (P : Set (U : Set V))) 4
        · have hQnoK5 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 5 :=
            fun hQK5 => hUnoK9 (hasClique_join_add hjp hPK4 hQK5)
          have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 3 :=
            tihany_3_3_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK5 hQcrit.1
          have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (2 + 2 - 1))) := by
            rw [hcompl_eq]; exact hPcrit.1
          exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
        · have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) 2 3 :=
            tihany_2_3 hPK4 hPcrit.1
          exact isSplittable_join (s₂ := 3) (t₂ := 2) hjp (by omega) (by omega) (by omega) (by omega) hPsplit hQcrit.1
    by_cases hle : a ≤ b
    · exact handle_ab hjoin ha1 hb1 hab hle hAcrit hBcrit
    · have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
        rw [hcompl_eq]; exact hAcrit
      exact handle_ab (isJoinCut_compl hjoin) hb1 ha1 (by omega) (by omega) hBcrit hAcrit'
  · by_cases hK5 : HasClique H 5
    · by_cases hge18 : 18 ≤ Fintype.card (U : Set V)
      · left; apply isSplittable_of_induce
        rcases hK5 with ⟨Q, hQcl, hQcard⟩
        refine ⟨Finset.univ \ Q, Q, Finset.disjoint_sdiff.symm, ?_, ?_⟩
        · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα (Finset.univ \ Q))
          rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, hQcard]
          omega
        · exact not_colorable_induce_of_clique (by omega) ⟨hQcl, hQcard⟩
      · right; refine ⟨U, hUcrit, Or.inl ⟨by rw [card_coe_set] at hle16 hge18; omega, hK5⟩⟩
    · -- H is (K₅, I₄)-free with χ ≥ 9! By k5_free_le_19_alpha_le_3_eight_colorable, |U| ≥ 20!
      have hge20 : 20 ≤ U.card := by
        by_contra hlt
        exact hUcrit.1 (k5_free_le_19_alpha_le_3_eight_colorable hK5 hUα (by rw [card_coe_set]; omega))
      right; exact ⟨U, hUcrit, Or.inr ⟨hK5, hge20⟩⟩

end TihanyFourFive

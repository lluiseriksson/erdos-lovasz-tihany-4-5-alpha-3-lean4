import TihanyAlphaTwo
import TihanyNineAndFifteen

/-!
# Unconditional Erdős–Lovász–Tihany `(3, 3)` and `(3, 4)` for `α(G) ≤ 3`

This module provides completely self-contained, computer-free Book proofs of:
- `tihany_3_3_of_alpha_le_3`: every finite simple graph with `α(G) ≤ 3`, `ω(G) ≤ 4`, `χ(G) ≥ 5`
  is `(3, 3)`-splittable.
- `tihany_3_4_of_alpha_le_3`: every finite simple graph with `α(G) ≤ 3`, `ω(G) ≤ 5`, `χ(G) ≥ 6`
  is `(3, 4)`-splittable.
-/

namespace TihanyThreeSmall

open SimpleGraph TihanyRamsey TihanyBookColoring TihanyJoinSplit GallaiCritical TihanySmall TihanyAlphaTwo TihanyNineAndFifteen

/-- Minimum degree of a `k`-vertex-critical graph is at least `k - 1`. -/
lemma deg_ge_pred_of_vertexCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hcrit : IsVertexCritical G k) (v : V) : k - 1 ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  rcases hcrit.2 v with ⟨c⟩
  have hdeg_eq : ((Finset.univ.erase v).filter (fun u => G.Adj v u)).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  let nbrs : Finset {x : V // x ∈ Finset.univ.erase v} :=
    Finset.univ.filter (fun x => G.Adj v x.1)
  have hnbrs_card : nbrs.card = G.degree v := by
    have hinj : Function.Injective (Subtype.val : {x : V // x ∈ Finset.univ.erase v} → V) :=
      Subtype.val_injective
    have himg : nbrs.image Subtype.val = (Finset.univ.erase v).filter (fun u => G.Adj v u) := by
      ext u; simp only [Finset.mem_image, nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, hx⟩, hadj, rfl⟩; exact ⟨hx, hadj⟩
      · rintro ⟨hx, hadj⟩; exact ⟨⟨u, hx⟩, hadj, rfl⟩
    rw [← hdeg_eq, ← himg, Finset.card_image_of_injective _ hinj]
  have himg_lt : (nbrs.image c).card < (Finset.univ : Finset (Fin (k - 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_image_le (by omega)
  have hne : ((Finset.univ : Finset (Fin (k - 1))) \ nbrs.image c).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega
  rcases hne with ⟨col, hcol⟩
  have hcol_free : col ∉ nbrs.image c := (Finset.mem_sdiff.mp hcol).2
  apply hcrit.1
  refine ⟨SimpleGraph.Coloring.mk (fun u => if h : u = v then col else c ⟨u, Finset.mem_erase.mpr ⟨h, Finset.mem_univ u⟩⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; exact absurd hxy (G.loopless.irrefl _)
  · subst hx
    simp only [dif_neg hy]
    intro heq
    apply hcol_free
    exact Finset.mem_image.mpr ⟨⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, heq.symm⟩
  · subst hy
    simp only [dif_neg hx]
    intro heq
    apply hcol_free
    exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, heq⟩
  · simp only [dif_neg hx, dif_neg hy]
    exact c.valid hxy

private lemma exists_disjoint_pairs_of_union_eq_four {V : Type*} [DecidableEq V]
    {Q N₁ N₂ : Finset V} (hQ : Q.card = 4) (h1 : N₁ ⊆ Q) (h2 : N₂ ⊆ Q)
    (hc1 : 2 ≤ N₁.card) (hc2 : 2 ≤ N₂.card) (hu : (N₁ ∪ N₂).card = 4) :
    ∃ P₁ P₂ : Finset V, Disjoint P₁ P₂ ∧ P₁.card = 2 ∧ P₂.card = 2 ∧ P₁ ⊆ N₁ ∧ P₂ ⊆ N₂ := by
  have hunion : N₁ ∪ N₂ = Q := Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2) (by omega)
  set D := Q \ N₂
  have hDsub1 : D ⊆ N₁ := by
    intro x hx
    have hxQ : x ∈ N₁ ∪ N₂ := hunion ▸ (Finset.mem_sdiff.mp hx).1
    have hx2 : x ∉ N₂ := (Finset.mem_sdiff.mp hx).2
    exact (Finset.mem_union.mp hxQ).resolve_right hx2
  have hDcard : D.card = 4 - N₂.card := by
    rw [Finset.card_sdiff_of_subset h2, hQ]
  have hrem_card : 2 - D.card ≤ (N₁ \ D).card := by
    rw [Finset.card_sdiff_of_subset hDsub1]; omega
  rcases Finset.exists_subset_card_eq hrem_card with ⟨E, hEsub, hEcard⟩
  set P₁ := D ∪ E
  have hDE_disj : Disjoint D E := Disjoint.mono_right hEsub disjoint_sdiff_self_right
  have hP1card : P₁.card = 2 := by rw [Finset.card_union_of_disjoint hDE_disj]; omega
  have hP1sub1 : P₁ ⊆ N₁ := Finset.union_subset hDsub1 (hEsub.trans Finset.sdiff_subset)
  set P₂ := Q \ P₁
  have hP1subQ : P₁ ⊆ Q := hP1sub1.trans h1
  have hP2card : P₂.card = 2 := by rw [Finset.card_sdiff_of_subset hP1subQ, hQ, hP1card]
  have hP2sub2 : P₂ ⊆ N₂ := by
    intro x hx
    have hxQ := (Finset.mem_sdiff.mp hx).1
    have hxP1 := (Finset.mem_sdiff.mp hx).2
    by_contra hx2
    exact hxP1 (Finset.mem_union_left E (Finset.mem_sdiff.mpr ⟨hxQ, hx2⟩))
  exact ⟨P₁, P₂, disjoint_sdiff_self_right, hP1card, hP2card, hP1sub1, hP2sub2⟩

/-- **Theorem (`(3, 3)` for `α(G) ≤ 3`):** Every finite simple graph with `α(G) ≤ 3`,
`ω(G) ≤ 4`, and `χ(G) ≥ 5` is `(3, 3)`-splittable. -/
theorem tihany_3_3_of_alpha_le_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hα : AlphaLe G 3) (hnoK5 : ¬ HasClique G 5)
    (hchi5 : ¬ Nonempty (G.Coloring (Fin 4))) :
    IsSplittable G 3 3 := by
  classical
  rcases exists_critical_subgraph (k := 5) (by omega) hchi5 with ⟨U, hUcrit⟩
  have hUα : AlphaLe (G.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK5 : ¬ HasClique (G.induce (U : Set V)) 5 := fun h => hnoK5 (hasClique_of_induce h)
  suffices hUsplit : IsSplittable (G.induce (U : Set V)) 3 3 from isSplittable_of_induce hUsplit
  set H := G.induce (U : Set V)
  by_cases hle8 : Fintype.card (U : Set V) ≤ 8
  · rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A, hAne, hBne, hjoin⟩
    rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
      ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
    have handle_ab : ∀ {P : Finset (U : Set V)} {p q : ℕ},
        IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = 5 → p ≤ q →
        IsVertexCritical (H.induce (P : Set (U : Set V))) p →
        IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
        IsSplittable H 3 3 := by
      intro P p q hjp hp1 hq1 hpq hple hPcrit hQcrit
      have hp_cases : p = 1 ∨ p = 2 := by omega
      rcases hp_cases with rfl | rfl
      · obtain rfl : q = 4 := by omega
        have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK4 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 :=
          fun hQK4 => hUnoK5 (hasClique_join_add hjp hPK1 hQK4)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 2 3 :=
          tihany_2_3 hQnoK4 hQcrit.1
        have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join_add_left (by omega) (by omega) (isJoinCut_compl hjp) hQsplit hPchi
      · obtain rfl : q = 3 := by omega
        have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK3 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 :=
          fun hQK3 => hUnoK5 (hasClique_join_add hjp hPK2 hQK3)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 2 2 :=
          tihany_2_2 hQnoK3 hQcrit.1
        have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
    by_cases hle : a ≤ b
    · exact handle_ab hjoin ha1 hb1 hab hle hAcrit hBcrit
    · have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
        rw [hcompl_eq]; exact hAcrit
      exact handle_ab (isJoinCut_compl hjoin) hb1 ha1 (by omega) (by omega) hBcrit hAcrit'
  · by_cases hge10 : 10 ≤ Fintype.card (U : Set V)
    · exact tihany_3_t_of_alpha_le_3 (by omega) hUα (by omega)
    · have hcard9 : Fintype.card (U : Set V) = 9 := by omega
      have hK4 : HasClique H 4 := by
        by_contra hnoK4
        exact hUcrit.1 (k4_free_le_9_four_colorable hnoK4 (by omega))
      rcases hK4 with ⟨Q, hQcl, hQcard⟩
      set R : Finset (U : Set V) := Finset.univ \ Q
      have hRcard : R.card = 5 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, hcard9, hQcard]
      by_cases hR3 : ¬ Nonempty ((H.induce (R : Set (U : Set V))).Coloring (Fin 2))
      · refine ⟨Q, R, Finset.disjoint_sdiff, ?_, hR3⟩
        intro hc
        exact not_colorable_induce_of_clique (by omega) ⟨hQcl, hQcard⟩ (colorable_mono (by omega) hc)
      · push Not at hR3
        rcases hR3 with ⟨cR⟩
        let C0 : Finset (U : Set V) := R.filter (fun x => ∃ hx : x ∈ R, cR ⟨x, hx⟩ = 0)
        let C1 : Finset (U : Set V) := R.filter (fun x => ∃ hx : x ∈ R, cR ⟨x, hx⟩ = 1)
        have hC0_ind : H.IsIndepSet (C0 : Set (U : Set V)) := by
          intro x hx y hy hxy hadj
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxR, hx0⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨hyR, hy0⟩
          exact cR.valid (show (H.induce (R : Set _)).Adj ⟨x, hxR⟩ ⟨y, hyR⟩ from hadj) (hx0.trans hy0.symm)
        have hC1_ind : H.IsIndepSet (C1 : Set (U : Set V)) := by
          intro x hx y hy hxy hadj
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxR, hx1⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨hyR, hy1⟩
          exact cR.valid (show (H.induce (R : Set _)).Adj ⟨x, hxR⟩ ⟨y, hyR⟩ from hadj) (hx1.trans hy1.symm)
        have hC_disj : Disjoint C0 C1 := by
          rw [Finset.disjoint_left]; intro x h0 h1
          rcases (Finset.mem_filter.mp h0).2 with ⟨_, hx0⟩
          rcases (Finset.mem_filter.mp h1).2 with ⟨_, hx1⟩
          exact absurd (hx0.symm.trans hx1) (by decide)
        have hC_union : C0 ∪ C1 = R := by
          ext x; simp only [Finset.mem_union, C0, C1, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have h01 : cR ⟨x, hx⟩ = 0 ∨ cR ⟨x, hx⟩ = 1 := by
              generalize cR ⟨x, hx⟩ = k; fin_cases k <;> simp
            rcases h01 with hc0 | hc1
            · exact Or.inl ⟨hx, hx, hc0⟩
            · exact Or.inr ⟨hx, hx, hc1⟩
        have hC0_le : C0.card ≤ 3 := hUα C0 hC0_ind
        have hC1_le : C1.card ≤ 3 := hUα C1 hC1_ind
        have hC_sum : C0.card + C1.card = 5 := by
          rw [← Finset.card_union_of_disjoint hC_disj, hC_union, hRcard]
        have hex_I32 : ∃ I3 I2 : Finset (U : Set V),
            H.IsIndepSet (I3 : Set (U : Set V)) ∧ H.IsIndepSet (I2 : Set (U : Set V)) ∧
            Disjoint I3 I2 ∧ I3 ∪ I2 = R ∧ I3.card = 3 ∧ I2.card = 2 := by
          by_cases h3 : C0.card = 3
          · exact ⟨C0, C1, hC0_ind, hC1_ind, hC_disj, hC_union, h3, by omega⟩
          · exact ⟨C1, C0, hC1_ind, hC0_ind, hC_disj.symm, by rw [Finset.union_comm, hC_union], by omega, by omega⟩
        rcases hex_I32 with ⟨I3, I2, hI3_ind, hI2_ind, hI_disj, hI_union, hI3_card, hI2_card⟩
        have hdegQ : ∀ a ∈ I3, 2 ≤ (Q.filter (fun q => H.Adj a q)).card := by
          intro a ha
          have hda : 4 ≤ H.degree a := deg_ge_pred_of_vertexCritical hUcrit a
          have hsub : H.neighborFinset a ⊆ Q.filter (fun q => H.Adj a q) ∪ I2 := by
            intro x hx
            have hax : H.Adj a x := (SimpleGraph.mem_neighborFinset H a x).mp hx
            by_cases hxQ : x ∈ Q
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxQ, hax⟩)
            · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxQ⟩
              rw [← hI_union, Finset.mem_union] at hxR
              rcases hxR with hxI3 | hxI2
              · exact absurd hax (hI3_ind ha hxI3 (H.ne_of_adj hax))
              · exact Finset.mem_union_right _ hxI2
          have hle := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
          have hun := Finset.card_union_le (Q.filter (fun q => H.Adj a q)) I2
          omega
        have hcovQ : ∀ q ∈ Q, ∃ a ∈ I3, H.Adj a q := by
          intro q hq
          by_contra hno
          push Not at hno
          have hq_notI3 : q ∉ I3 := by
            intro hqI3
            have hqR : q ∈ R := hI_union ▸ Finset.mem_union_left I2 hqI3
            exact (Finset.mem_sdiff.mp hqR).2 hq
          have hind : H.IsIndepSet ((insert q I3 : Finset (U : Set V)) : Set (U : Set V)) := by
            intro x hx y hy hxy hadj
            simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact absurd rfl hxy
            · exact hno y hy hadj.symm
            · exact hno x hx hadj
            · exact hI3_ind hx hy hxy hadj
          have h4 := hUα (insert q I3) hind
          rw [Finset.card_insert_of_notMem hq_notI3, hI3_card] at h4
          omega
        rcases Finset.card_eq_three.mp hI3_card with ⟨a₁, a₂, a₃, ha12, ha13, ha23, hI3_eq⟩
        rcases Finset.card_eq_two.mp hI2_card with ⟨b₁, b₂, hb12, hI2_eq⟩
        let N : ↥(U : Set V) → Finset ↥(U : Set V) := fun a => Q.filter (fun q => H.Adj a q)
        have ha1I3 : a₁ ∈ I3 := by rw [hI3_eq]; simp
        have ha2I3 : a₂ ∈ I3 := by rw [hI3_eq]; simp
        have ha3I3 : a₃ ∈ I3 := by rw [hI3_eq]; simp
        have hN_sub : ∀ a : ↥(U : Set V), N a ⊆ Q := fun a => Finset.filter_subset _ Q
        have split_of_union4 : ∀ {x y : (U : Set V)}, x ∈ I3 → y ∈ I3 → x ≠ y →
            (N x ∪ N y).card = 4 → IsSplittable H 3 3 := by
          intro x y hx hy hxy hu4
          rcases exists_disjoint_pairs_of_union_eq_four hQcard (hN_sub x) (hN_sub y)
            (hdegQ x hx) (hdegQ y hy) hu4 with ⟨P₁, P₂, hPdisj, hP1c, hP2c, hP1sub, hP2sub⟩
          have hx_notQ : x ∉ Q := fun hxQ => (Finset.mem_sdiff.mp (hI_union ▸ Finset.mem_union_left I2 hx)).2 hxQ
          have hy_notQ : y ∉ Q := fun hyQ => (Finset.mem_sdiff.mp (hI_union ▸ Finset.mem_union_left I2 hy)).2 hyQ
          have hK3_1 : H.IsNClique 3 (insert x P₁) := by
            refine ⟨?_, by rw [Finset.card_insert_of_notMem (fun h => hx_notQ (hN_sub x (hP1sub h))), hP1c]⟩
            intro u hu v hv huv
            simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
            rcases hu with rfl | hu <;> rcases hv with rfl | hv
            · exact absurd rfl huv
            · exact (Finset.mem_filter.mp (hP1sub hv)).2
            · exact ((Finset.mem_filter.mp (hP1sub hu)).2).symm
            · exact hQcl (hN_sub x (hP1sub hu)) (hN_sub x (hP1sub hv)) huv
          have hK3_2 : H.IsNClique 3 (insert y P₂) := by
            refine ⟨?_, by rw [Finset.card_insert_of_notMem (fun h => hy_notQ (hN_sub y (hP2sub h))), hP2c]⟩
            intro u hu v hv huv
            simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
            rcases hu with rfl | hu <;> rcases hv with rfl | hv
            · exact absurd rfl huv
            · exact (Finset.mem_filter.mp (hP2sub hv)).2
            · exact ((Finset.mem_filter.mp (hP2sub hu)).2).symm
            · exact hQcl (hN_sub y (hP2sub hu)) (hN_sub y (hP2sub hv)) huv
          refine ⟨insert x P₁, insert y P₂, ?_,
            not_colorable_induce_of_clique (by omega) hK3_1,
            not_colorable_induce_of_clique (by omega) hK3_2⟩
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert] at hz1 hz2
          rcases hz1 with rfl | hz1 <;> rcases hz2 with hz2 | hz2
          · exact hxy hz2
          · exact hx_notQ (hN_sub y (hP2sub hz2))
          · subst hz2; exact hy_notQ (hN_sub x (hP1sub hz1))
          · exact Finset.disjoint_left.mp hPdisj hz1 hz2
        by_cases hu12 : (N a₁ ∪ N a₂).card = 4
        · exact split_of_union4 ha1I3 ha2I3 ha12 hu12
        by_cases hu13 : (N a₁ ∪ N a₃).card = 4
        · exact split_of_union4 ha1I3 ha3I3 ha13 hu13
        by_cases hu23 : (N a₂ ∪ N a₃).card = 4
        · exact split_of_union4 ha2I3 ha3I3 ha23 hu23
        have hUall : N a₁ ∪ N a₂ ∪ N a₃ = Q := by
          ext q; simp only [Finset.mem_union, N, Finset.mem_filter]
          constructor
          · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
          · intro hq
            rcases hcovQ q hq with ⟨a, haI3, haq⟩
            rw [hI3_eq] at haI3; simp only [Finset.mem_insert, Finset.mem_singleton] at haI3
            rcases haI3 with rfl | rfl | rfl
            · exact Or.inl (Or.inl ⟨hq, haq⟩)
            · exact Or.inl (Or.inr ⟨hq, haq⟩)
            · exact Or.inr ⟨hq, haq⟩
        have hle12 : (N a₁ ∪ N a₂).card ≤ 3 := by
          have := Finset.card_le_card (Finset.union_subset (hN_sub a₁) (hN_sub a₂)); omega
        have hle13 : (N a₁ ∪ N a₃).card ≤ 3 := by
          have := Finset.card_le_card (Finset.union_subset (hN_sub a₁) (hN_sub a₃)); omega
        have hle23 : (N a₂ ∪ N a₃).card ≤ 3 := by
          have := Finset.card_le_card (Finset.union_subset (hN_sub a₂) (hN_sub a₃)); omega
        have hN1_c : (N a₁).card = 2 := by
          have h1 : 2 ≤ (N a₁).card := hdegQ a₁ ha1I3
          by_contra hne
          have h3 : 3 ≤ (N a₁).card := by omega
          have hle3 : (N a₁).card ≤ 3 :=
            le_trans (Finset.card_le_card Finset.subset_union_left) hle12
          have hne_sdiff : (Q \ N a₁).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (hN_sub a₁), hQcard]; omega
          rcases hne_sdiff with ⟨x, hx⟩
          have hxQ := (Finset.mem_sdiff.mp hx).1
          have hx1 := (Finset.mem_sdiff.mp hx).2
          have hxU : x ∈ N a₁ ∪ N a₂ ∪ N a₃ := hUall ▸ hxQ
          simp only [Finset.mem_union] at hxU
          rcases hxU with (h | hx2) | hx3
          · exact hx1 h
          · have : (insert x (N a₁)).card ≤ (N a₁ ∪ N a₂).card :=
              Finset.card_le_card (Finset.insert_subset (Finset.mem_union_right _ hx2) Finset.subset_union_left)
            rw [Finset.card_insert_of_notMem hx1] at this; omega
          · have : (insert x (N a₁)).card ≤ (N a₁ ∪ N a₃).card :=
              Finset.card_le_card (Finset.insert_subset (Finset.mem_union_right _ hx3) Finset.subset_union_left)
            rw [Finset.card_insert_of_notMem hx1] at this; omega
        have hex_x1 : (Q \ (N a₂ ∪ N a₃)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.union_subset (hN_sub a₂) (hN_sub a₃)), hQcard]; omega
        have hex_x2 : (Q \ (N a₁ ∪ N a₃)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.union_subset (hN_sub a₁) (hN_sub a₃)), hQcard]; omega
        have hex_x3 : (Q \ (N a₁ ∪ N a₂)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.union_subset (hN_sub a₁) (hN_sub a₂)), hQcard]; omega
        rcases hex_x1 with ⟨x₁, hx1⟩
        rcases hex_x2 with ⟨x₂, hx2⟩
        rcases hex_x3 with ⟨x₃, hx3⟩
        have hx1Q : x₁ ∈ Q := (Finset.mem_sdiff.mp hx1).1
        have hx1_not2 : x₁ ∉ N a₂ := fun h => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_left _ h)
        have hx1_not3 : x₁ ∉ N a₃ := fun h => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_right _ h)
        have hx1_in1 : x₁ ∈ N a₁ := by
          have := hUall ▸ hx1Q; simp only [Finset.mem_union] at this
          rcases this with (h | h) | h; exact h; exact absurd h hx1_not2; exact absurd h hx1_not3
        have hx2Q : x₂ ∈ Q := (Finset.mem_sdiff.mp hx2).1
        have hx2_not1 : x₂ ∉ N a₁ := fun h => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ h)
        have hx2_not3 : x₂ ∉ N a₃ := fun h => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ h)
        have hx2_in2 : x₂ ∈ N a₂ := by
          have := hUall ▸ hx2Q; simp only [Finset.mem_union] at this
          rcases this with (h | h) | h; exact absurd h hx2_not1; exact h; exact absurd h hx2_not3
        have hx3Q : x₃ ∈ Q := (Finset.mem_sdiff.mp hx3).1
        have hx3_not1 : x₃ ∉ N a₁ := fun h => (Finset.mem_sdiff.mp hx3).2 (Finset.mem_union_left _ h)
        have hx3_not2 : x₃ ∉ N a₂ := fun h => (Finset.mem_sdiff.mp hx3).2 (Finset.mem_union_right _ h)
        have hx12 : x₁ ≠ x₂ := fun h => hx2_not1 (h ▸ hx1_in1)
        have hx13 : x₁ ≠ x₃ := fun h => hx3_not1 (h ▸ hx1_in1)
        have hx23 : x₂ ≠ x₃ := fun h => hx3_not2 (h ▸ hx2_in2)
        have hex_q0 : (Q \ {x₁, x₂, x₃}).Nonempty := by
          have hsub : ({x₁, x₂, x₃} : Finset (U : Set V)) ⊆ Q := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hc3 : ({x₁, x₂, x₃} : Finset (U : Set V)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hx23]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx12, hx13⟩
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hQcard, hc3]; omega
        rcases hex_q0 with ⟨q₀, hq0⟩
        have hq0Q : q₀ ∈ Q := (Finset.mem_sdiff.mp hq0).1
        have hq0_not : q₀ ≠ x₁ ∧ q₀ ≠ x₂ ∧ q₀ ≠ x₃ := by
          have := (Finset.mem_sdiff.mp hq0).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
        have hQ_eq : Q = {q₀, x₁, x₂, x₃} := by
          have hsub4 : ({q₀, x₁, x₂, x₃} : Finset (U : Set V)) ⊆ Q := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          have hcard4 : ({q₀, x₁, x₂, x₃} : Finset (U : Set V)).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hx23]
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx12, hx13⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hq0_not.1, hq0_not.2.1, hq0_not.2.2⟩
          exact (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
        have hq0_in1 : q₀ ∈ N a₁ := by
          have hsub : N a₁ ⊆ {q₀, x₁} := by
            intro z hz
            have hzQ : z ∈ ({q₀, x₁, x₂, x₃} : Finset (U : Set V)) := hQ_eq ▸ hN_sub a₁ hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hz hx2_not1
            · exact absurd hz hx3_not1
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hN1_c, Finset.card_pair hq0_not.1])
          rw [heq]; simp
        have ha1_adj_I2 : ∀ b ∈ I2, H.Adj a₁ b := by
          intro b hb
          by_contra hna
          have hda1 : 4 ≤ H.degree a₁ := deg_ge_pred_of_vertexCritical hUcrit a₁
          have hsub : H.neighborFinset a₁ ⊆ N a₁ ∪ (I2.erase b) := by
            intro z hz
            have haz := (SimpleGraph.mem_neighborFinset H a₁ z).mp hz
            by_cases hzQ : z ∈ Q
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzQ, haz⟩)
            · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzQ⟩
              rw [← hI_union, Finset.mem_union] at hzR
              rcases hzR with hzI3 | hzI2
              · exact absurd haz (hI3_ind ha1I3 hzI3 (H.ne_of_adj haz))
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hna (h ▸ haz), hzI2⟩)
          have hle := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
          have hun := Finset.card_union_le (N a₁) (I2.erase b)
          rw [hN1_c, Finset.card_erase_of_mem hb, hI2_card] at hun
          omega
        by_cases hq0_b : ∃ b ∈ I2, H.Adj q₀ b
        · rcases hq0_b with ⟨b, hbI2, hq0b⟩
          have hb_notQ : b ∉ Q := fun h => (Finset.mem_sdiff.mp (hI_union ▸ Finset.mem_union_right I3 hbI2)).2 h
          have ha1_notQ : a₁ ∉ Q := fun h => (Finset.mem_sdiff.mp (hI_union ▸ Finset.mem_union_left I2 ha1I3)).2 h
          have ha1_ne_b : a₁ ≠ b := fun h => Finset.disjoint_left.mp hI_disj ha1I3 (h ▸ hbI2)
          have ha1_q0 : H.Adj a₁ q₀ := (Finset.mem_filter.mp hq0_in1).2
          have ha1_b : H.Adj a₁ b := ha1_adj_I2 b hbI2
          have hK3_1 : H.IsNClique 3 {b, a₁, q₀} := by
            refine ⟨?_, ?_⟩
            · intro u hu v hv huv
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact absurd rfl huv
              · exact ha1_b.symm
              · exact hq0b.symm
              · exact ha1_b
              · exact absurd rfl huv
              · exact ha1_q0
              · exact hq0b
              · exact ha1_q0.symm
              · exact absurd rfl huv
            · rw [Finset.card_insert_of_notMem, Finset.card_pair (H.ne_of_adj ha1_q0)]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ha1_ne_b.symm, (H.ne_of_adj hq0b).symm⟩
          have hK3_2 : H.IsNClique 3 {x₁, x₂, x₃} := by
            refine ⟨?_, ?_⟩
            · intro u hu v hv huv
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact absurd rfl huv
              · exact hQcl hx1Q hx2Q hx12
              · exact hQcl hx1Q hx3Q hx13
              · exact hQcl hx2Q hx1Q hx12.symm
              · exact absurd rfl huv
              · exact hQcl hx2Q hx3Q hx23
              · exact hQcl hx3Q hx1Q hx13.symm
              · exact hQcl hx3Q hx2Q hx23.symm
              · exact absurd rfl huv
            · rw [Finset.card_insert_of_notMem, Finset.card_pair hx23]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx12, hx13⟩
          refine ⟨{b, a₁, q₀}, {x₁, x₂, x₃}, ?_,
            not_colorable_induce_of_clique (by omega) hK3_1,
            not_colorable_induce_of_clique (by omega) hK3_2⟩
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
          · exact hb_notQ (h ▸ hx1Q)
          · exact hb_notQ (h ▸ hx2Q)
          · exact hb_notQ (h ▸ hx3Q)
          · exact ha1_notQ (h ▸ hx1Q)
          · exact ha1_notQ (h ▸ hx2Q)
          · exact ha1_notQ (h ▸ hx3Q)
          · exact hq0_not.1 h
          · exact hq0_not.2.1 h
          · exact hq0_not.2.2 h
        · push Not at hq0_b
          exfalso
          apply hUcrit.1
          let col : ↥(U : Set V) → Fin 4 := fun z =>
            if z = a₁ ∨ z = x₂ then 0
            else if z = a₂ ∨ z = x₃ then 1
            else if z = a₃ ∨ z = x₁ then 2
            else 3
          have hnot_adj_a1_x2 : ¬ H.Adj a₁ x₂ := fun h => hx2_not1 (Finset.mem_filter.mpr ⟨hx2Q, h⟩)
          have hnot_adj_a2_x3 : ¬ H.Adj a₂ x₃ := fun h => hx3_not2 (Finset.mem_filter.mpr ⟨hx3Q, h⟩)
          have hnot_adj_a3_x1 : ¬ H.Adj a₃ x₁ := fun h => hx1_not3 (Finset.mem_filter.mpr ⟨hx1Q, h⟩)
          have hcol3_mem : ∀ z : ↥(U : Set V), col z = 3 → z = q₀ ∨ z ∈ I2 := by
            intro z hz
            simp only [col] at hz
            split_ifs at hz with h1 h2 h3
            · exact absurd hz (by decide)
            · exact absurd hz (by decide)
            · exact absurd hz (by decide)
            · push Not at h1 h2 h3
              by_cases hzQ : z ∈ Q
              · rw [hQ_eq] at hzQ
                simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ
                rcases hzQ with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd rfl h3.2
                · exact absurd rfl h1.2
                · exact absurd rfl h2.2
              · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzQ⟩
                rw [← hI_union, Finset.mem_union] at hzR
                rcases hzR with hzI3 | hzI2
                · rw [hI3_eq] at hzI3
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzI3
                  rcases hzI3 with rfl | rfl | rfl
                  · exact absurd rfl h1.1
                  · exact absurd rfl h2.1
                  · exact absurd rfl h3.1
                · exact Or.inr hzI2
          refine ⟨SimpleGraph.Coloring.mk col ?_⟩
          intro u v huv heq
          have hcu_cases : col u = 0 ∨ col u = 1 ∨ col u = 2 ∨ col u = 3 := by
            generalize col u = k; fin_cases k <;> simp
          rcases hcu_cases with hcu | hcu | hcu | hcu
          · have hcv : col v = 0 := heq.symm.trans hcu
            have hu0 : u = a₁ ∨ u = x₂ := by
              by_contra h; simp [col, h] at hcu
              split_ifs at hcu <;> exact absurd hcu (by decide)
            have hv0 : v = a₁ ∨ v = x₂ := by
              by_contra h; simp [col, h] at hcv
              split_ifs at hcv <;> exact absurd hcv (by decide)
            rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
            · exact H.loopless.irrefl _ huv
            · exact hnot_adj_a1_x2 huv
            · exact hnot_adj_a1_x2 huv.symm
            · exact H.loopless.irrefl _ huv
          · have hcv : col v = 1 := heq.symm.trans hcu
            have hu1 : u = a₂ ∨ u = x₃ := by
              by_contra h; simp [col, h] at hcu
              split_ifs at hcu <;> exact absurd hcu (by decide)
            have hv1 : v = a₂ ∨ v = x₃ := by
              by_contra h; simp [col, h] at hcv
              split_ifs at hcv <;> exact absurd hcv (by decide)
            rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
            · exact H.loopless.irrefl _ huv
            · exact hnot_adj_a2_x3 huv
            · exact hnot_adj_a2_x3 huv.symm
            · exact H.loopless.irrefl _ huv
          · have hcv : col v = 2 := heq.symm.trans hcu
            have hu2 : u = a₃ ∨ u = x₁ := by
              by_contra h; simp [col, h] at hcu
              split_ifs at hcu <;> exact absurd hcu (by decide)
            have hv2 : v = a₃ ∨ v = x₁ := by
              by_contra h; simp [col, h] at hcv
              split_ifs at hcv <;> exact absurd hcv (by decide)
            rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
            · exact H.loopless.irrefl _ huv
            · exact hnot_adj_a3_x1 huv
            · exact hnot_adj_a3_x1 huv.symm
            · exact H.loopless.irrefl _ huv
          · have hcv : col v = 3 := heq.symm.trans hcu
            rcases hcol3_mem u hcu with rfl | huI2 <;> rcases hcol3_mem v hcv with rfl | hvI2
            · exact H.loopless.irrefl _ huv
            · exact hq0_b v hvI2 huv
            · exact hq0_b u huI2 huv.symm
            · exact hI2_ind huI2 hvI2 (H.ne_of_adj huv) huv

/-- **Theorem (`(3, 4)` for `α(G) ≤ 3`):** Every finite simple graph with `α(G) ≤ 3`,
`ω(G) ≤ 5`, and `χ(G) ≥ 6` is `(3, 4)`-splittable. -/
theorem tihany_3_4_of_alpha_le_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hα : AlphaLe G 3) (hnoK6 : ¬ HasClique G 6)
    (hchi6 : ¬ Nonempty (G.Coloring (Fin 5))) :
    IsSplittable G 3 4 := by
  classical
  rcases exists_critical_subgraph (k := 6) (by omega) hchi6 with ⟨U, hUcrit⟩
  have hUα : AlphaLe (G.induce (U : Set V)) 3 := TihanyRamsey.alphaLe_induce hα U
  have hUnoK6 : ¬ HasClique (G.induce (U : Set V)) 6 := fun h => hnoK6 (hasClique_of_induce h)
  suffices hUsplit : IsSplittable (G.induce (U : Set V)) 3 4 from isSplittable_of_induce hUsplit
  set H := G.induce (U : Set V)
  by_cases hle10 : Fintype.card (U : Set V) ≤ 10
  · rcases gallai_join_of_critical_le (by omega) hUcrit (by omega) with ⟨A, hAne, hBne, hjoin⟩
    rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
      ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
    have handle_ab : ∀ {P : Finset (U : Set V)} {p q : ℕ},
        IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = 6 → p ≤ q →
        IsVertexCritical (H.induce (P : Set (U : Set V))) p →
        IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
        IsSplittable H 3 4 := by
      intro P p q hjp hp1 hq1 hpq hple hPcrit hQcrit
      have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
      rcases hp_cases with rfl | rfl | rfl
      · obtain rfl : q = 5 := by omega
        have hPK1 : HasClique (H.induce (P : Set (U : Set V))) 1 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK5 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 5 :=
          fun hQK5 => hUnoK6 (hasClique_join_add hjp hPK1 hQK5)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 3 :=
          tihany_3_3_of_alpha_le_3 (TihanyRamsey.alphaLe_induce hUα _) hQnoK5 hQcrit.1
        have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join_add_right (by omega) (by omega) (isJoinCut_compl hjp) hQsplit hPchi
      · obtain rfl : q = 4 := by omega
        have hPK2 : HasClique (H.induce (P : Set (U : Set V))) 2 :=
          hasClique_of_chi_le_two (by omega) (by omega) hPcrit.1
        have hQnoK4 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 4 :=
          fun hQK4 => hUnoK6 (hasClique_join_add hjp hPK2 hQK4)
        have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 2 3 :=
          tihany_2_3 hQnoK4 hQcrit.1
        have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
        have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 1 - 1))) := by
          rw [hcompl_eq]; exact hPcrit.1
        exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
      · obtain rfl : q = 3 := by omega
        by_cases hPK3 : HasClique (H.induce (P : Set (U : Set V))) 3
        · have hQnoK3 : ¬ HasClique (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 3 :=
            fun hQK3 => hUnoK6 (hasClique_join_add hjp hPK3 hQK3)
          have hQsplit : IsSplittable (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) 2 2 :=
            tihany_2_2 hQnoK3 hQcrit.1
          have hcompl_eq : Finset.univ \ (Finset.univ \ P) = P := by ext x; simp
          have hPchi : ¬ Nonempty ((H.induce ((Finset.univ \ (Finset.univ \ P) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (1 + 2 - 1))) := by
            rw [hcompl_eq]; exact hPcrit.1
          exact isSplittable_join (isJoinCut_compl hjp) (by omega) (by omega) (by omega) (by omega) hQsplit hPchi
        · have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) 2 2 :=
            tihany_2_2 hPK3 hPcrit.1
          exact isSplittable_join (s₂ := 1) (t₂ := 2) hjp (by omega) (by omega) (by omega) (by omega) hPsplit hQcrit.1
    by_cases hle : a ≤ b
    · exact handle_ab hjoin ha1 hb1 hab hle hAcrit hBcrit
    · have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by ext x; simp
      have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
        rw [hcompl_eq]; exact hAcrit
      exact handle_ab (isJoinCut_compl hjoin) hb1 ha1 (by omega) (by omega) hBcrit hAcrit'
  · by_cases hge13 : 13 ≤ Fintype.card (U : Set V)
    · exact tihany_3_t_of_alpha_le_3 (by omega) hUα (by omega)
    · have hK4 : HasClique H 4 := by
        by_contra hnoK4
        exact hUcrit.1 (k4_free_le_12_five_colorable hnoK4 (by omega))
      rcases hK4 with ⟨Q, hQcl, hQcard⟩
      refine ⟨Finset.univ \ Q, Q, Finset.disjoint_sdiff.symm, ?_, ?_⟩
      · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα (Finset.univ \ Q))
        rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ Q),
          Finset.card_univ, hQcard]
        omega
      · exact not_colorable_induce_of_clique (by omega) ⟨hQcl, hQcard⟩

end TihanyThreeSmall

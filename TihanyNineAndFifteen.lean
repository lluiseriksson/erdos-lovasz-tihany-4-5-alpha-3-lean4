import TihanyRamsey
import TihanyBookColoring

/-!
# TihanyNineAndFifteen: Book Proof of χ(G) ≤ 4 for K₄-Free Graphs on ≤ 9 Vertices
# and Unconditional Tihany (4, 4) Closure at |V| = 15 for α(G) ≤ 3

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

This module extends `TihanyRamsey` and `TihanyBookColoring` with a completely
computer-free "Proof from THE BOOK" of:
1. `k4_free_6_no_I3_of_not_3col`: Every 6-vertex `K₄`-free non-3-colorable graph
   has independence number `≤ 2`.
2. `k4_free_6_not_3col_has_hub`: Every 6-vertex `K₄`-free non-3-colorable graph
   contains a universal hub adjacent to all 5 remaining vertices (forcing `W₅`).
3. `k4_free_le_9_four_colorable`: Every `K₄`-free graph on `≤ 9` vertices is
   4-colorable (via `R(4,3) = 9` and the 5-line wheel coloring extension).
4. `k4_free_le_12_five_colorable` and `k4_free_le_15_six_colorable`.
5. `tihany_4_4_alpha_le_3_at_14_15_and_ge_18`: Unconditional Erdős–Lovász–Tihany
   `(4, 4)` splitting for all graphs with `α(G) ≤ 3`, `χ(G) ≥ 7`, and
   `|V| ∈ {14, 15} ∪ [18, ∞)` with zero forbidden-hole hypotheses.

All theorems are verified in Lean v4.31.0 + Mathlib v4.31.0 with zero `sorry`,
zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TihanyNineAndFifteen

open SimpleGraph Finset TihanyRamsey TihanyBookColoring

variable {V : Type*}

section Helpers

variable [DecidableEq V]

/-- Helper: three non-adjacent pairs covering `V` yield a proper 3-coloring. -/
private lemma three_colorable_of_three_nonedges {G : SimpleGraph V}
    {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (h1 : ¬ G.Adj a₁ b₁) (h2 : ¬ G.Adj a₂ b₂) (h3 : ¬ G.Adj a₃ b₃)
    (hcov : ∀ u : V, u ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset V)) :
    Nonempty (G.Coloring (Fin 3)) := by
  classical
  refine ⟨mkColoring
    (fun u => if u = a₁ ∨ u = b₁ then ⟨0, by decide⟩
              else if u = a₂ ∨ u = b₂ then ⟨1, by decide⟩
              else ⟨2, by decide⟩) ?_⟩
  intro u v huv hcol
  by_cases hu1 : u = a₁ ∨ u = b₁
  · by_cases hv1 : v = a₁ ∨ v = b₁
    · rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact h1 huv
      · exact h1 (G.symm.symm _ _ huv)
      · exact G.loopless.irrefl _ huv
    · simp only [hu1, hv1, ↓reduceIte] at hcol
      split_ifs at hcol <;> exact absurd (Fin.mk.inj hcol) (by decide)
  · by_cases hv1 : v = a₁ ∨ v = b₁
    · simp only [hu1, hv1, ↓reduceIte] at hcol
      split_ifs at hcol <;> exact absurd (Fin.mk.inj hcol) (by decide)
    · by_cases hu2 : u = a₂ ∨ u = b₂
      · by_cases hv2 : v = a₂ ∨ v = b₂
        · rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
          · exact G.loopless.irrefl _ huv
          · exact h2 huv
          · exact h2 (G.symm.symm _ _ huv)
          · exact G.loopless.irrefl _ huv
        · simp only [hu1, hv1, hu2, hv2, ↓reduceIte] at hcol
          exact absurd (Fin.mk.inj hcol) (by decide)
      · by_cases hv2 : v = a₂ ∨ v = b₂
        · simp only [hu1, hv1, hu2, hv2, ↓reduceIte] at hcol
          exact absurd (Fin.mk.inj hcol) (by decide)
        · have hu3 : u = a₃ ∨ u = b₃ := by
            have hu := hcov u
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (Or.inl rfl) hu1
            · exact absurd (Or.inr rfl) hu1
            · exact absurd (Or.inl rfl) hu2
            · exact absurd (Or.inr rfl) hu2
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hv3 : v = a₃ ∨ v = b₃ := by
            have hv := hcov v
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (Or.inl rfl) hv1
            · exact absurd (Or.inr rfl) hv1
            · exact absurd (Or.inl rfl) hv2
            · exact absurd (Or.inr rfl) hv2
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hu3 with rfl | rfl <;> rcases hv3 with rfl | rfl
          · exact G.loopless.irrefl _ huv
          · exact h3 huv
          · exact h3 (G.symm.symm _ _ huv)
          · exact G.loopless.irrefl _ huv

/-- Helper: if a graph has no `I₃`, then any two distinct non-neighbors of `v` are adjacent. -/
private lemma adj_of_not_hasIndep3 {G : SimpleGraph V} (hnoI3 : ¬ HasIndep G 3)
    {v a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hnva : ¬ G.Adj v a) (hnvb : ¬ G.Adj v b) : G.Adj a b := by
  by_contra hnab
  apply hnoI3
  refine ⟨{v, a, b}, isIndepSet_triple hnva hnvb hnab, ?_⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hab]
  · simp [hva, hvb]

/-- Helper: if `V = J ∪ {a, b, c}` with `J` independent and `¬ G.Adj a b`, then `G` is 3-colorable. -/
private lemma three_colorable_of_indep_and_nonedge {G : SimpleGraph V}
    {J : Finset V} {a b c : V} (hJ : G.IsIndepSet (J : Set V))
    (hnab : ¬ G.Adj a b)
    (hcov : ∀ u : V, u ∈ J ∨ u = a ∨ u = b ∨ u = c) :
    Nonempty (G.Coloring (Fin 3)) := by
  classical
  refine ⟨mkColoring
    (fun u => if u ∈ J then ⟨2, by decide⟩
              else if u = c then ⟨1, by decide⟩
              else ⟨0, by decide⟩) ?_⟩
  intro u v huv hcol
  by_cases huJ : u ∈ J
  · by_cases hvJ : v ∈ J
    · exact hJ huJ hvJ (G.ne_of_adj huv) huv
    · simp only [huJ, hvJ, ↓reduceIte] at hcol
      split_ifs at hcol <;> exact absurd (Fin.mk.inj hcol) (by decide)
  · by_cases hvJ : v ∈ J
    · simp only [huJ, hvJ, ↓reduceIte] at hcol
      split_ifs at hcol <;> exact absurd (Fin.mk.inj hcol) (by decide)
    · by_cases huc : u = c
      · by_cases hvc : v = c
        · rw [huc, hvc] at huv; exact G.loopless.irrefl _ huv
        · simp only [huJ, hvJ, ↓reduceIte] at hcol
          simp only [huc, hvc, ↓reduceIte] at hcol
          exact absurd (Fin.mk.inj hcol) (by decide)
      · by_cases hvc : v = c
        · simp only [huJ, hvJ, ↓reduceIte] at hcol
          simp only [huc, hvc, ↓reduceIte] at hcol
          exact absurd (Fin.mk.inj hcol) (by decide)
        · have huab : u = a ∨ u = b := by
            rcases hcov u with h | rfl | rfl | rfl
            · exact absurd h huJ
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl huc
          have hvab : v = a ∨ v = b := by
            rcases hcov v with h | rfl | rfl | rfl
            · exact absurd h hvJ
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hvc
          rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl
          · exact G.loopless.irrefl _ huv
          · exact hnab huv
          · exact hnab (G.symm.symm _ _ huv)
          · exact G.loopless.irrefl _ huv

end Helpers

section K4FreeNine

variable [Fintype V] [DecidableEq V]

/-- **Lemma 1:** Every 6-vertex `K₄`-free graph that is not 3-colorable has no `I₃`. -/
theorem k4_free_6_no_I3_of_not_3col {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 6)
    (hno3 : ¬ Nonempty (G.Coloring (Fin 3))) : ¬ HasIndep G 3 := by
  classical
  rintro ⟨J, hJ_indep, hJ_card⟩
  have hT_card : (Finset.univ \ J).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, hcard, hJ_card]
  rcases Finset.card_eq_three.mp hT_card with ⟨a, b, c, hab, hac, hbc, hT_eq⟩
  have haJ : a ∉ J := (Finset.mem_sdiff.mp (by rw [hT_eq]; simp)).2
  have hbJ : b ∉ J := (Finset.mem_sdiff.mp (by rw [hT_eq]; simp)).2
  have hcJ : c ∉ J := (Finset.mem_sdiff.mp (by rw [hT_eq]; simp)).2
  have hmem : ∀ u : V, u ∈ J ∨ u = a ∨ u = b ∨ u = c := by
    intro u
    by_cases hu : u ∈ J
    · exact Or.inl hu
    · have : u ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hT_eq] at this
      simpa using Or.inr this
  by_cases hAB : G.Adj a b
  · by_cases hAC : G.Adj a c
    · by_cases hBC : G.Adj b c
      · -- {a, b, c} is a triangle; every x ∈ J misses at least one of {a, b, c} (else K₄)!
        apply hno3
        let f : V → Fin 3 := fun u =>
          if u = a then ⟨0, by decide⟩
          else if u = b then ⟨1, by decide⟩
          else if u = c then ⟨2, by decide⟩
          else if ¬ G.Adj u a then ⟨0, by decide⟩
          else if ¬ G.Adj u b then ⟨1, by decide⟩
          else ⟨2, by decide⟩
        have hfa : f a = ⟨0, by decide⟩ := by simp [f]
        have hfb : f b = ⟨1, by decide⟩ := by simp [f, hab.symm]
        have hfc : f c = ⟨2, by decide⟩ := by simp [f, hac.symm, hbc.symm]
        have hfJ : ∀ x ∈ J, (f x = ⟨0, by decide⟩ → ¬ G.Adj x a) ∧
                            (f x = ⟨1, by decide⟩ → ¬ G.Adj x b) ∧
                            (f x = ⟨2, by decide⟩ → ¬ G.Adj x c) := by
          intro x hx
          have hxa : x ≠ a := fun h => haJ (h ▸ hx)
          have hxb : x ≠ b := fun h => hbJ (h ▸ hx)
          have hxc : x ≠ c := fun h => hcJ (h ▸ hx)
          have hfx : f x = if ¬ G.Adj x a then ⟨0, by decide⟩
                           else if ¬ G.Adj x b then ⟨1, by decide⟩
                           else ⟨2, by decide⟩ := by
            simp only [f, hxa, hxb, hxc, ↓reduceIte]
          rw [hfx]
          by_cases h1 : G.Adj x a
          · by_cases h2 : G.Adj x b
            · simp only [h1, h2, not_true_eq_false, ↓reduceIte]
              refine ⟨fun hc => absurd (Fin.mk.inj hc) (by decide),
                      fun hc => absurd (Fin.mk.inj hc) (by decide),
                      fun _ hxc_adj => hnoK4 (hasClique4_of_quad h1 h2 hxc_adj hAB hAC hBC)⟩
            · simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte]
              refine ⟨fun hc => absurd (Fin.mk.inj hc) (by decide), fun _ => trivial,
                      fun hc => absurd (Fin.mk.inj hc) (by decide)⟩
          · simp only [h1, not_false_eq_true, ↓reduceIte]
            refine ⟨fun _ => trivial, fun hc => absurd (Fin.mk.inj hc) (by decide),
                    fun hc => absurd (Fin.mk.inj hc) (by decide)⟩
        refine ⟨mkColoring f ?_⟩
        intro u v huv hcol
        rcases hmem u with huJ | hua | hub | huc <;> rcases hmem v with hvJ | hva | hvb | hvc
        · exact hJ_indep huJ hvJ (G.ne_of_adj huv) huv
        · rw [hva] at huv hcol; rw [hfa] at hcol; exact (hfJ u huJ).1 hcol huv
        · rw [hvb] at huv hcol; rw [hfb] at hcol; exact (hfJ u huJ).2.1 hcol huv
        · rw [hvc] at huv hcol; rw [hfc] at hcol; exact (hfJ u huJ).2.2 hcol huv
        · rw [hua] at huv hcol; rw [hfa] at hcol; exact (hfJ v hvJ).1 hcol.symm (G.symm.symm _ _ huv)
        · rw [hua, hva] at huv; exact G.loopless.irrefl _ huv
        · rw [hua, hvb, hfa, hfb] at hcol; exact absurd (Fin.mk.inj hcol) (by decide)
        · rw [hua, hvc, hfa, hfc] at hcol; exact absurd (Fin.mk.inj hcol) (by decide)
        · rw [hub] at huv hcol; rw [hfb] at hcol; exact (hfJ v hvJ).2.1 hcol.symm (G.symm.symm _ _ huv)
        · rw [hub, hva, hfb, hfa] at hcol; exact absurd (Fin.mk.inj hcol) (by decide)
        · rw [hub, hvb] at huv; exact G.loopless.irrefl _ huv
        · rw [hub, hvc, hfb, hfc] at hcol; exact absurd (Fin.mk.inj hcol) (by decide)
        · rw [huc] at huv hcol; rw [hfc] at hcol; exact (hfJ v hvJ).2.2 hcol.symm (G.symm.symm _ _ huv)
        · rw [huc, hva, hfc, hfa] at hcol; exact absurd (Fin.mk.inj hcol) (by decide)
        · rw [huc, hvb, hfc, hfb] at hcol; exact absurd (Fin.mk.inj hcol) (by decide)
        · rw [huc, hvc] at huv; exact G.loopless.irrefl _ huv
      · exact hno3 (three_colorable_of_indep_and_nonedge hJ_indep hBC
          (fun u => by rcases hmem u with h | rfl | rfl | rfl
                       · exact Or.inl h
                       · exact Or.inr (Or.inr (Or.inr rfl))
                       · exact Or.inr (Or.inl rfl)
                       · exact Or.inr (Or.inr (Or.inl rfl))))
    · exact hno3 (three_colorable_of_indep_and_nonedge hJ_indep hAC
        (fun u => by rcases hmem u with h | rfl | rfl | rfl
                     · exact Or.inl h
                     · exact Or.inr (Or.inl rfl)
                     · exact Or.inr (Or.inr (Or.inr rfl))
                     · exact Or.inr (Or.inr (Or.inl rfl))))
  · exact hno3 (three_colorable_of_indep_and_nonedge hJ_indep hAB hmem)

/-- **Lemma 2:** Every 6-vertex `K₄`-free non-3-colorable graph has a universal hub
adjacent to all 5 remaining vertices. -/
theorem k4_free_6_not_3col_has_hub {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 6)
    (hno3 : ¬ Nonempty (G.Coloring (Fin 3))) :
    ∃ h : V, ∀ x : V, x ≠ h → G.Adj h x := by
  classical
  have hnoI3 : ¬ HasIndep G 3 := k4_free_6_no_I3_of_not_3col hnoK4 hcard hno3
  by_contra hnohub
  push Not at hnohub
  have hM_ge1 : ∀ v : V, 1 ≤ (nonNeighborFinset G v).card := by
    intro v
    rcases hnohub v with ⟨x, hxv, hnvx⟩
    exact Finset.card_pos.mpr ⟨x, (mem_nonNeighborFinset).mpr ⟨hxv, hnvx⟩⟩
  have hM_clique : ∀ v : V, G.IsClique (nonNeighborFinset G v : Set V) := by
    intro v a ha b hb hab
    have ha' := (mem_nonNeighborFinset).mp ha
    have hb' := (mem_nonNeighborFinset).mp hb
    exact adj_of_not_hasIndep3 hnoI3 ha'.1.symm hb'.1.symm hab ha'.2 hb'.2
  have hM_le3 : ∀ v : V, (nonNeighborFinset G v).card ≤ 3 := by
    intro v
    by_contra hgt
    push Not at hgt
    rcases Finset.exists_subset_card_eq (by omega : 4 ≤ (nonNeighborFinset G v).card) with
      ⟨K, hKsub, hKcard⟩
    exact hnoK4 ⟨K, Set.Pairwise.mono (Finset.coe_subset.mpr hKsub) (hM_clique v), hKcard⟩
  -- Case 1: Some vertex u has |M(u)| = 3.
  by_cases hdeg3 : ∃ u : V, (nonNeighborFinset G u).card = 3
  · rcases hdeg3 with ⟨u, hu3⟩
    rcases Finset.card_eq_three.mp hu3 with ⟨a₁, a₂, a₃, h12, h13, h23, hAu⟩
    have ha1M : a₁ ∈ nonNeighborFinset G u := by rw [hAu]; simp
    have ha2M : a₂ ∈ nonNeighborFinset G u := by rw [hAu]; simp
    have ha3M : a₃ ∈ nonNeighborFinset G u := by rw [hAu]; simp
    have hnua1 : ¬ G.Adj u a₁ := ((mem_nonNeighborFinset).mp ha1M).2
    have hnua2 : ¬ G.Adj u a₂ := ((mem_nonNeighborFinset).mp ha2M).2
    have hnua3 : ¬ G.Adj u a₃ := ((mem_nonNeighborFinset).mp ha3M).2
    have hA12 : G.Adj a₁ a₂ := hM_clique u ha1M ha2M h12
    have hA13 : G.Adj a₁ a₃ := hM_clique u ha1M ha3M h13
    have hA23 : G.Adj a₂ a₃ := hM_clique u ha2M ha3M h23
    set S : Finset V := insert u (nonNeighborFinset G u)
    have hu_notM : u ∉ nonNeighborFinset G u := by rw [mem_nonNeighborFinset]; simp
    have hS_card : S.card = 4 := by rw [Finset.card_insert_of_notMem hu_notM, hu3]
    have hB_card : (Finset.univ \ S).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS_card]
    rcases Finset.card_eq_two.mp hB_card with ⟨x, y, hxy, hBeq⟩
    have hcov : ∀ w : V, w = u ∨ w = a₁ ∨ w = a₂ ∨ w = a₃ ∨ w = x ∨ w = y := by
      intro w
      by_cases hw : w ∈ S
      · rcases Finset.mem_insert.mp hw with rfl | hwM
        · exact Or.inl rfl
        · rw [hAu] at hwM; simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hwB : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
        rw [hBeq] at hwB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
        rcases hwB with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hx_notS : x ∉ S := (Finset.mem_sdiff.mp (by rw [hBeq]; simp)).2
    have hy_notS : y ∉ S := (Finset.mem_sdiff.mp (by rw [hBeq]; simp)).2
    have hxa1 : x ≠ a₁ := fun h => hx_notS (Finset.mem_insert_of_mem (h ▸ ha1M))
    have hxa2 : x ≠ a₂ := fun h => hx_notS (Finset.mem_insert_of_mem (h ▸ ha2M))
    have hxa3 : x ≠ a₃ := fun h => hx_notS (Finset.mem_insert_of_mem (h ▸ ha3M))
    have hya1 : y ≠ a₁ := fun h => hy_notS (Finset.mem_insert_of_mem (h ▸ ha1M))
    have hya2 : y ≠ a₂ := fun h => hy_notS (Finset.mem_insert_of_mem (h ▸ ha2M))
    have hya3 : y ≠ a₃ := fun h => hy_notS (Finset.mem_insert_of_mem (h ▸ ha3M))
    -- Helper: if x misses p, y misses q, u misses r covering {a₁, a₂, a₃}, contradiction!
    have hsplit : ∀ {p q r : V},
        (¬ G.Adj x p) → (¬ G.Adj y q) → (¬ G.Adj u r) →
        (∀ w : V, w ∈ ({x, p, y, q, u, r} : Finset V)) → False :=
      fun h1 h2 h3 hc => hno3 (three_colorable_of_three_nonedges h1 h2 h3 hc)
    -- Symmetric helper for when both x and y miss the same element p of {a₁, a₂, a₃}:
    have hdiag : ∀ {p q r : V},
        x ≠ p → y ≠ p →
        G.Adj q r → ¬ G.Adj u q → ¬ G.Adj u r →
        ¬ G.Adj x p → ¬ G.Adj y p →
        (∀ w : V, w = u ∨ w = p ∨ w = q ∨ w = r ∨ w = x ∨ w = y) → False := by
      intro p q r hxp hyp hqr hnuq hnur hnxp hnyp hcov'
      by_cases hxq : ¬ G.Adj x q
      · exact hsplit hxq hnyp hnur (fun w => by
          rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · by_cases hxr : ¬ G.Adj x r
        · exact hsplit hxr hnyp hnuq (fun w => by
            rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · by_cases hyq : ¬ G.Adj y q
          · exact hsplit hnxp hyq hnur (fun w => by
              rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          · by_cases hyr : ¬ G.Adj y r
            · exact hsplit hnxp hyr hnuq (fun w => by
                rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            · push Not at hxq hxr hyq hyr
              have hXY : G.Adj x y := adj_of_not_hasIndep3 hnoI3 hxp.symm hyp.symm hxy
                (fun h => hnxp (G.symm.symm _ _ h)) (fun h => hnyp (G.symm.symm _ _ h))
              exact hnoK4 (hasClique4_of_quad hXY hxq hxr hyq hyr hqr)
    have hx_miss : ¬ G.Adj x a₁ ∨ ¬ G.Adj x a₂ ∨ ¬ G.Adj x a₃ := by
      by_contra h; push Not at h
      exact hnoK4 (hasClique4_of_quad h.1 h.2.1 h.2.2 hA12 hA13 hA23)
    have hy_miss : ¬ G.Adj y a₁ ∨ ¬ G.Adj y a₂ ∨ ¬ G.Adj y a₃ := by
      by_contra h; push Not at h
      exact hnoK4 (hasClique4_of_quad h.1 h.2.1 h.2.2 hA12 hA13 hA23)
    rcases hx_miss with hxm1 | hxm2 | hxm3 <;> rcases hy_miss with hym1 | hym2 | hym3
    · exact hdiag hxa1 hya1 hA23 hnua2 hnua3 hxm1 hym1 hcov
    · exact hsplit hxm1 hym2 hnua3 (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    · exact hsplit hxm1 hym3 hnua2 (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    · exact hsplit hxm2 hym1 hnua3 (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    · exact hdiag hxa2 hya2 hA13 hnua1 hnua3 hxm2 hym2 (fun w => by
        rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact hsplit hxm2 hym3 hnua1 (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    · exact hsplit hxm3 hym1 hnua2 (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    · exact hsplit hxm3 hym2 hnua1 (fun w => by rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    · exact hdiag hxa3 hya3 hA12 hnua1 hnua2 hxm3 hym3 (fun w => by
        rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · -- Case 2: Every vertex v has 1 ≤ |M(v)| ≤ 2.
    push Not at hdeg3
    have hM_le2 : ∀ v : V, (nonNeighborFinset G v).card ≤ 2 := fun v => by
      have := hM_le3 v; have := hdeg3 v; omega
    by_cases hdeg2 : ∃ u : V, (nonNeighborFinset G u).card = 2
    · rcases hdeg2 with ⟨u, hu2⟩
      rcases Finset.card_eq_two.mp hu2 with ⟨a, b, hab, hAu⟩
      have haM : a ∈ nonNeighborFinset G u := by rw [hAu]; simp
      have hbM : b ∈ nonNeighborFinset G u := by rw [hAu]; simp
      have hnua : ¬ G.Adj u a := ((mem_nonNeighborFinset).mp haM).2
      have hnub : ¬ G.Adj u b := ((mem_nonNeighborFinset).mp hbM).2
      have hAB : G.Adj a b := hM_clique u haM hbM hab
      set S : Finset V := insert u (nonNeighborFinset G u)
      have hu_notM : u ∉ nonNeighborFinset G u := by rw [mem_nonNeighborFinset]; simp
      have hS_card : S.card = 3 := by rw [Finset.card_insert_of_notMem hu_notM, hu2]
      have hT_card : (Finset.univ \ S).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS_card]
      rcases Finset.card_eq_three.mp hT_card with ⟨x, y, z, hxy, hxz, hyz, hTeq⟩
      have hcov : ∀ w : V, w = u ∨ w = a ∨ w = b ∨ w = x ∨ w = y ∨ w = z := by
        intro w
        by_cases hw : w ∈ S
        · rcases Finset.mem_insert.mp hw with rfl | hwM
          · exact Or.inl rfl
          · rw [hAu] at hwM; simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
        · have hwT : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
          rw [hTeq] at hwT; simp only [Finset.mem_insert, Finset.mem_singleton] at hwT
          rcases hwT with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      have hx_notS : x ∉ S := (Finset.mem_sdiff.mp (by rw [hTeq]; simp)).2
      have hy_notS : y ∉ S := (Finset.mem_sdiff.mp (by rw [hTeq]; simp)).2
      have hz_notS : z ∉ S := (Finset.mem_sdiff.mp (by rw [hTeq]; simp)).2
      have hux : G.Adj u x := by
        by_contra hn
        exact hx_notS (Finset.mem_insert_of_mem ((mem_nonNeighborFinset).mpr
          ⟨fun h => hx_notS (h ▸ Finset.mem_insert_self u _), hn⟩))
      have huy : G.Adj u y := by
        by_contra hn
        exact hy_notS (Finset.mem_insert_of_mem ((mem_nonNeighborFinset).mpr
          ⟨fun h => hy_notS (h ▸ Finset.mem_insert_self u _), hn⟩))
      have huz : G.Adj u z := by
        by_contra hn
        exact hz_notS (Finset.mem_insert_of_mem ((mem_nonNeighborFinset).mpr
          ⟨fun h => hz_notS (h ▸ Finset.mem_insert_self u _), hn⟩))
      -- Helper: given a non-edge (p, q) in {x, y, z} and third vertex r, derive contradiction!
      have hnonedge_T : ∀ {p q r : V},
          p ≠ q → p ≠ r → q ≠ r →
          G.Adj u r → ¬ G.Adj p q →
          (∀ w : V, w = u ∨ w = a ∨ w = b ∨ w = p ∨ w = q ∨ w = r) → False := by
        intro p q r hpq hpr hqr hur hnpq hcov'
        by_cases hra : ¬ G.Adj r a
        · exact hno3 (three_colorable_of_three_nonedges hra hnpq hnub
            (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
        · by_cases hrb : ¬ G.Adj r b
          · exact hno3 (three_colorable_of_three_nonedges hrb hnpq hnua
              (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
          · push Not at hra hrb
            have hr_miss : ¬ G.Adj r p ∨ ¬ G.Adj r q := by
              rcases hnohub r with ⟨w, hwr, hnrw⟩
              rcases hcov' w with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd (G.symm.symm _ _ hur) hnrw
              · exact absurd hra hnrw
              · exact absurd hrb hnrw
              · exact Or.inl hnrw
              · exact Or.inr hnrw
              · exact absurd rfl hwr
            rcases hr_miss with hnrp | hnrq
            · have hqr_adj : G.Adj q r := adj_of_not_hasIndep3 hnoI3 hpq hpr hqr hnpq
                (fun h => hnrp (G.symm.symm _ _ h))
              by_cases hqa_n : ¬ G.Adj q a
              · exact hno3 (three_colorable_of_three_nonedges hqa_n hnrp hnub
                  (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
              · by_cases hqb_n : ¬ G.Adj q b
                · exact hno3 (three_colorable_of_three_nonedges hqb_n hnrp hnua
                    (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
                · push Not at hqa_n hqb_n
                  exact hnoK4 (hasClique4_of_quad hqr_adj hqa_n hqb_n hra hrb hAB)
            · have hpr_adj : G.Adj p r := adj_of_not_hasIndep3 hnoI3 hpq.symm hqr hpr
                (fun h => hnpq (G.symm.symm _ _ h)) (fun h => hnrq (G.symm.symm _ _ h))
              by_cases hpa_n : ¬ G.Adj p a
              · exact hno3 (three_colorable_of_three_nonedges hpa_n hnrq hnub
                  (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
              · by_cases hpb_n : ¬ G.Adj p b
                · exact hno3 (three_colorable_of_three_nonedges hpb_n hnrq hnua
                    (fun w => by rcases hcov' w with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))
                · push Not at hpa_n hpb_n
                  exact hnoK4 (hasClique4_of_quad hpr_adj hpa_n hpb_n hra hrb hAB)
      by_cases h1 : ¬ G.Adj x y
      · exact hnonedge_T hxy hxz hyz huz h1 hcov
      · by_cases h2 : ¬ G.Adj x z
        · exact hnonedge_T hxz hxy hyz.symm huy h2 (fun w => by
            rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · by_cases h3 : ¬ G.Adj y z
          · exact hnonedge_T hyz hxy.symm hxz.symm hux h3 (fun w => by
              rcases hcov w with rfl|rfl|rfl|rfl|rfl|rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · push Not at h1 h2 h3
            exact hnoK4 (hasClique4_of_quad hux huy huz h1 h2 h3)
    · -- Subcase 2b: Every vertex has |M(v)| = 1 -> perfect matching of 3 disjoint non-edges!
      push Not at hdeg2
      have hM1 : ∀ v : V, (nonNeighborFinset G v).card = 1 := fun v => by
        have := hM_ge1 v; have := hM_le2 v; have := hdeg2 v; omega
      have huniq : ∀ v w₁ w₂ : V, w₁ ≠ v → ¬ G.Adj v w₁ → w₂ ≠ v → ¬ G.Adj v w₂ → w₁ = w₂ := by
        intro v w₁ w₂ h1 hn1 h2 hn2
        rcases Finset.card_eq_one.mp (hM1 v) with ⟨m, hm⟩
        have hm1 : w₁ ∈ ({m} : Finset V) := hm ▸ (mem_nonNeighborFinset).mpr ⟨h1, hn1⟩
        have hm2 : w₂ ∈ ({m} : Finset V) := hm ▸ (mem_nonNeighborFinset).mpr ⟨h2, hn2⟩
        rw [Finset.mem_singleton] at hm1 hm2; exact hm1.trans hm2.symm
      have hnonempty : (Finset.univ : Finset V).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ, hcard]; omega
      rcases hnonempty with ⟨a₁, _⟩
      rcases hnohub a₁ with ⟨b₁, hb1a1, hna1b1⟩
      set S₁ : Finset V := {a₁, b₁}
      have hS1_card : S₁.card = 2 := Finset.card_pair hb1a1.symm
      have hR1_pos : 0 < (Finset.univ \ S₁).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ, hcard, hS1_card]; omega
      rcases Finset.card_pos.mp hR1_pos with ⟨a₂, ha2R1⟩
      have ha2_notS1 : a₂ ∉ S₁ := (Finset.mem_sdiff.mp ha2R1).2
      have ha2a1 : a₂ ≠ a₁ := fun h => ha2_notS1 (by simp [S₁, h])
      have ha2b1 : a₂ ≠ b₁ := fun h => ha2_notS1 (by simp [S₁, h])
      rcases hnohub a₂ with ⟨b₂, hb2a2, hna2b2⟩
      have hb2_notS1 : b₂ ∉ S₁ := by
        intro hb2S1
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hb2S1
        rcases hb2S1 with h_eq | h_eq
        · rw [h_eq] at hna2b2
          exact ha2b1 (huniq a₁ a₂ b₁ ha2a1 (fun h => hna2b2 (G.symm.symm _ _ h)) hb1a1 hna1b1)
        · rw [h_eq] at hna2b2
          exact ha2a1 (huniq b₁ a₂ a₁ ha2b1 (fun h => hna2b2 (G.symm.symm _ _ h))
            hb1a1.symm (fun h => hna1b1 (G.symm.symm _ _ h)))
      set S₂ : Finset V := {a₁, b₁, a₂, b₂}
      have hS2_card : S₂.card = 4 := by
        have hb2a1 : b₂ ≠ a₁ := fun h => hb2_notS1 (by simp [S₁, h])
        have hb2b1 : b₂ ≠ b₁ := fun h => hb2_notS1 (by simp [S₁, h])
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hb2a2.symm]
        · simp [ha2b1.symm, hb2b1.symm]
        · simp [hb1a1.symm, ha2a1.symm, hb2a1.symm]
      have hR2_card : (Finset.univ \ S₂).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₂), Finset.card_univ, hcard, hS2_card]
      rcases Finset.card_eq_two.mp hR2_card with ⟨a₃, b₃, ha3b3, hR2eq⟩
      have ha3_notS2 : a₃ ∉ S₂ := (Finset.mem_sdiff.mp (by rw [hR2eq]; simp)).2
      have hna3b3 : ¬ G.Adj a₃ b₃ := by
        rcases hnohub a₃ with ⟨w, hwa3, hna3w⟩
        have hw_notS2 : w ∉ S₂ := by
          intro hwS2
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hwS2
          have ha3a1 : a₃ ≠ a₁ := fun h => ha3_notS2 (by simp [S₂, h])
          have ha3b1 : a₃ ≠ b₁ := fun h => ha3_notS2 (by simp [S₂, h])
          have ha3a2 : a₃ ≠ a₂ := fun h => ha3_notS2 (by simp [S₂, h])
          have ha3b2 : a₃ ≠ b₂ := fun h => ha3_notS2 (by simp [S₂, h])
          rcases hwS2 with h_eq | h_eq | h_eq | h_eq
          · rw [h_eq] at hna3w
            exact ha3b1 (huniq a₁ a₃ b₁ ha3a1 (fun h => hna3w (G.symm.symm _ _ h)) hb1a1 hna1b1)
          · rw [h_eq] at hna3w
            exact ha3a1 (huniq b₁ a₃ a₁ ha3b1 (fun h => hna3w (G.symm.symm _ _ h))
              hb1a1.symm (fun h => hna1b1 (G.symm.symm _ _ h)))
          · rw [h_eq] at hna3w
            exact ha3b2 (huniq a₂ a₃ b₂ ha3a2 (fun h => hna3w (G.symm.symm _ _ h)) hb2a2 hna2b2)
          · rw [h_eq] at hna3w
            exact ha3a2 (huniq b₂ a₃ a₂ ha3b2 (fun h => hna3w (G.symm.symm _ _ h))
              hb2a2.symm (fun h => hna2b2 (G.symm.symm _ _ h)))
        have hwR2 : w ∈ Finset.univ \ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notS2⟩
        rw [hR2eq] at hwR2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwR2
        rcases hwR2 with rfl | rfl
        · exact absurd rfl hwa3
        · exact hna3w
      exact hno3 (three_colorable_of_three_nonedges hna1b1 hna2b2 hna3b3 (fun w => by
        by_cases hw : w ∈ S₂
        · simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> simp
        · have hwR2 : w ∈ Finset.univ \ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
          rw [hR2eq] at hwR2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwR2
          rcases hwR2 with rfl | rfl <;> simp))

/-- **Theorem 9 (Book Proof):** Every `K₄`-free graph on `≤ 9` vertices is 4-colorable. -/
theorem k4_free_le_9_four_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 9) :
    Nonempty (G.Coloring (Fin 4)) := by
  classical
  by_cases h8 : Fintype.card V ≤ 8
  · exact k4_free_le_8_four_colorable hnoK4 h8
  · have h9 : Fintype.card V = 9 := by omega
    rcases ramsey_4_3 G (by omega : 9 ≤ Fintype.card V) with hK4 | ⟨I, hI_indep, hI_card⟩
    · exact absurd hK4 hnoK4
    · set Hset : Finset V := Finset.univ \ I
      have hH_card : Fintype.card (Hset : Set V) = 6 := by
        rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I),
            Finset.card_univ, h9, hI_card]
      by_cases hH3 : Nonempty ((G.induce (Hset : Set V)).Coloring (Fin 3))
      · exact colorable_succ_of_indep_compl hI_indep hH3
      · have hH_noK4 : ¬ HasClique (G.induce (Hset : Set V)) 4 := no_clique_induce hnoK4
        have hH_noI3 : ¬ HasIndep (G.induce (Hset : Set V)) 3 :=
          k4_free_6_no_I3_of_not_3col hH_noK4 hH_card hH3
        rcases k4_free_6_not_3col_has_hub hH_noK4 hH_card hH3 with ⟨⟨h, hhH⟩, hhub⟩
        set R : Finset V := Hset.erase h
        have hR_sub : R ⊆ Hset := Finset.erase_subset h Hset
        have hR_card : Fintype.card (R : Set V) = 5 := by
          rw [card_coe_set, Finset.card_erase_of_mem hhH]
          have : Hset.card = 6 := by rw [← card_coe_set]; exact hH_card
          omega
        -- R is triangle-free (since h is adjacent to all of R and G is K₄-free).
        have hR_noK3 : ¬ HasClique (G.induce (R : Set V)) 3 := by
          rintro ⟨K, hK_clq, hK_card⟩
          set K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
          have hh_notK' : h ∉ K' := by
            intro hh
            rcases Finset.mem_map.mp hh with ⟨⟨v, hvR⟩, _, hvh⟩
            dsimp at hvh
            exact (Finset.mem_erase.mp hvR).1 hvh
          apply hnoK4
          refine ⟨insert h K', ?_, ?_⟩
          · intro u hu v hv huv
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huK' <;>
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvK'
            · exact absurd rfl huv
            · rcases Finset.mem_map.mp hvK' with ⟨⟨w, hwR⟩, _, rfl⟩
              exact hhub ⟨w, hR_sub hwR⟩
                (fun heq => (Finset.mem_erase.mp hwR).1 (congrArg Subtype.val heq))
            · rcases Finset.mem_map.mp huK' with ⟨⟨w, hwR⟩, _, rfl⟩
              exact G.symm.symm _ _ (hhub ⟨w, hR_sub hwR⟩
                (fun heq => (Finset.mem_erase.mp hwR).1 (congrArg Subtype.val heq)))
            · rcases Finset.mem_map.mp huK' with ⟨u', hu'K, rfl⟩
              rcases Finset.mem_map.mp hvK' with ⟨v', hv'K, rfl⟩
              exact hK_clq hu'K hv'K (fun h' => huv (congrArg Subtype.val h'))
          · rw [Finset.card_insert_of_notMem hh_notK', Finset.card_map, hK_card]
        -- R is 3-colorable by triangle_free_le_7_three_colorable!
        rcases triangle_free_le_7_three_colorable hR_noK3 (by omega : Fintype.card (R : Set V) ≤ 7) with ⟨cR⟩
        -- For every x ∈ I with G.Adj x h, N(x) ∩ R is independent in H, so |N(x) ∩ R| ≤ 2,
        -- hence there exists a free color j ∈ Fin 3 unused on N(x) ∩ R!
        have hfree : ∀ x : V, x ∈ I → G.Adj x h →
            ∃ j : Fin 3, ∀ r : (R : Set V), G.Adj x r.1 → cR r ≠ j := by
          intro x _ hxh
          set NxR : Finset (R : Set V) := Finset.univ.filter (fun r => G.Adj x r.1)
          have hNxR_le2 : NxR.card ≤ 2 := by
            by_contra hgt
            push Not at hgt
            rcases Finset.exists_subset_card_eq (by omega : 3 ≤ NxR.card) with ⟨J', hJ'sub, hJ'card⟩
            let emb : (R : Set V) ↪ (Hset : Set V) :=
              ⟨fun r => ⟨r.1, hR_sub r.2⟩, fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩
            apply hH_noI3
            refine ⟨J'.map emb, ?_, by rw [Finset.card_map, hJ'card]⟩
            intro u hu v hv _ hadj
            rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨r₁, hr₁J', rfl⟩
            rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨r₂, hr₂J', rfl⟩
            have hr₁N : G.Adj x r₁.1 := (Finset.mem_filter.mp (hJ'sub hr₁J')).2
            have hr₂N : G.Adj x r₂.1 := (Finset.mem_filter.mp (hJ'sub hr₂J')).2
            have hhr₁ : G.Adj h r₁.1 := hhub (emb r₁)
              (fun heq => (Finset.mem_erase.mp r₁.2).1 (congrArg Subtype.val heq))
            have hhr₂ : G.Adj h r₂.1 := hhub (emb r₂)
              (fun heq => (Finset.mem_erase.mp r₂.2).1 (congrArg Subtype.val heq))
            exact hnoK4 (hasClique4_of_quad hxh hr₁N hr₂N hhr₁ hhr₂ hadj)
          have himg_lt : (NxR.image (fun r => cR r)).card < (Finset.univ : Finset (Fin 3)).card := by
            have h1 : (NxR.image (fun r => cR r)).card ≤ NxR.card := Finset.card_image_le
            have h2 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
            omega
          have hne_sdiff : ((Finset.univ : Finset (Fin 3)) \ NxR.image (fun r => cR r)).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            omega
          rcases hne_sdiff with ⟨j, hj⟩
          refine ⟨j, fun r hxr hcr => ?_⟩
          have hj_not : j ∉ NxR.image (fun r => cR r) := (Finset.mem_sdiff.mp hj).2
          exact hj_not (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxr⟩, hcr⟩)
        let f : V → Fin 4 := fun u =>
          if huR : u ∈ R then ⟨(cR ⟨u, huR⟩).val, by omega⟩
          else if huI : u ∈ I then
            if hxh : G.Adj u h then ⟨(Classical.choose (hfree u huI hxh)).val, by omega⟩
            else ⟨3, by decide⟩
          else ⟨3, by decide⟩
        refine ⟨mkColoring f ?_⟩
        intro u v huv hcol
        have hpart : ∀ w : V, w ∈ R ∨ w ∈ I ∨ w = h := by
          intro w
          by_cases hwI : w ∈ I
          · exact Or.inr (Or.inl hwI)
          · have hwH : w ∈ Hset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwI⟩
            by_cases hwh : w = h
            · exact Or.inr (Or.inr hwh)
            · exact Or.inl (Finset.mem_erase.mpr ⟨hwh, hwH⟩)
        have hRI : ∀ w : V, w ∈ R → w ∉ I := fun w hwR hwI =>
          (Finset.mem_sdiff.mp (hR_sub hwR)).2 hwI
        have hhR : h ∉ R := Finset.notMem_erase h Hset
        have hhI : h ∉ I := (Finset.mem_sdiff.mp hhH).2
        rcases hpart u with huR | huI | huh_eq <;> rcases hpart v with hvR | hvI | hvh_eq
        · -- Both in R
          simp only [f, huR, hvR, ↓reduceDIte] at hcol
          have hceq : cR ⟨u, huR⟩ = cR ⟨v, hvR⟩ := Fin.ext (Fin.mk.inj hcol)
          have huvR : (G.induce (R : Set V)).Adj ⟨u, huR⟩ ⟨v, hvR⟩ := huv
          exact cR.valid huvR hceq
        · -- u ∈ R, v ∈ I
          have hvR : v ∉ R := fun h' => hRI v h' hvI
          simp only [f, huR, hvR, hvI, ↓reduceDIte] at hcol
          split_ifs at hcol with hvh
          · have hspec := Classical.choose_spec (hfree v hvI hvh) ⟨u, huR⟩ (G.symm.symm _ _ huv)
            exact hspec (Fin.ext (Fin.mk.inj hcol))
          · have hlt := (cR ⟨u, huR⟩).isLt
            have heq := Fin.mk.inj hcol
            omega
        · -- u ∈ R, v = h
          rw [hvh_eq] at hcol
          simp only [f, huR, hhR, hhI, ↓reduceDIte] at hcol
          have hlt := (cR ⟨u, huR⟩).isLt
          have heq := Fin.mk.inj hcol
          omega
        · -- u ∈ I, v ∈ R
          have huR : u ∉ R := fun h' => hRI u h' huI
          simp only [f, huR, huI, hvR, ↓reduceDIte] at hcol
          split_ifs at hcol with huh
          · have hspec := Classical.choose_spec (hfree u huI huh) ⟨v, hvR⟩ huv
            exact hspec (Fin.ext (Fin.mk.inj hcol).symm)
          · have hlt := (cR ⟨v, hvR⟩).isLt
            have heq := Fin.mk.inj hcol
            omega
        · -- Both in I
          exact hI_indep huI hvI (G.ne_of_adj huv) huv
        · -- u ∈ I, v = h
          rw [hvh_eq] at huv hcol
          have huR : u ∉ R := fun h' => hRI u h' huI
          simp only [f, huR, huI, hhR, hhI, huv, ↓reduceDIte] at hcol
          have hlt := (Classical.choose (hfree u huI huv)).isLt
          have heq := Fin.mk.inj hcol
          omega
        · -- u = h, v ∈ R
          rw [huh_eq] at hcol
          simp only [f, hhR, hhI, hvR, ↓reduceDIte] at hcol
          have hlt := (cR ⟨v, hvR⟩).isLt
          have heq := Fin.mk.inj hcol
          omega
        · -- u = h, v ∈ I
          rw [huh_eq] at huv hcol
          have hvR : v ∉ R := fun h' => hRI v h' hvI
          have hvh : G.Adj v h := G.symm.symm _ _ huv
          simp only [f, hhR, hhI, hvR, hvI, hvh, ↓reduceDIte] at hcol
          have hlt := (Classical.choose (hfree v hvI hvh)).isLt
          have heq := Fin.mk.inj hcol
          omega
        · -- u = h, v = h
          rw [huh_eq, hvh_eq] at huv
          exact G.loopless.irrefl _ huv

/-- **Theorem 10:** Every `K₄`-free graph on `≤ 12` vertices is 5-colorable. -/
theorem k4_free_le_12_five_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 12) :
    Nonempty (G.Coloring (Fin 5)) := by
  by_cases h9 : Fintype.card V ≤ 9
  · exact colorable_mono (by omega) (k4_free_le_9_four_colorable hnoK4 h9)
  · rcases ramsey_4_3 G (by omega : 9 ≤ Fintype.card V) with hK4 | ⟨I, hI_indep, hI_card⟩
    · exact absurd hK4 hnoK4
    · apply colorable_succ_of_indep_compl hI_indep
      apply k4_free_le_9_four_colorable (no_clique_induce hnoK4)
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
      omega

/-- **Theorem 11:** Every `K₄`-free graph on `≤ 15` vertices is 6-colorable. -/
theorem k4_free_le_15_six_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 15) :
    Nonempty (G.Coloring (Fin 6)) := by
  by_cases h12 : Fintype.card V ≤ 12
  · exact colorable_mono (by omega) (k4_free_le_12_five_colorable hnoK4 h12)
  · rcases ramsey_4_3 G (by omega : 9 ≤ Fintype.card V) with hK4 | ⟨I, hI_indep, hI_card⟩
    · exact absurd hK4 hnoK4
    · apply colorable_succ_of_indep_compl hI_indep
      apply k4_free_le_12_five_colorable (no_clique_induce hnoK4)
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
      omega

/-- **Theorem 12 (Unconditional Tihany `(4, 4)` for `α(G) ≤ 3` at `|V| ∈ {14, 15}` and `|V| ≥ 18`):**
Every finite graph with `α(G) ≤ 3`, `χ(G) ≥ 7`, and `|V| = 14 ∨ |V| = 15 ∨ 18 ≤ |V|`
is unconditionally `(4, 4)`-splittable (zero forbidden-hole hypotheses!). -/
theorem tihany_4_4_alpha_le_3_at_14_15_and_ge_18 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hchi7 : ¬ Nonempty (G.Coloring (Fin 6)))
    (hord : Fintype.card V = 14 ∨ Fintype.card V = 15 ∨ 18 ≤ Fintype.card V) :
    IsSplittable G 4 4 := by
  rcases hord with h14 | h15 | h18
  · exact tihany_4_4_alpha_le_3_at_14_and_ge_18 hα hchi7 (Or.inl h14)
  · by_cases hK4 : HasClique G 4
    · exact tihany_4_4_of_has_K4_and_alpha_le_3 hα (by omega) hK4
    · exact absurd (k4_free_le_15_six_colorable hK4 (by omega)) hchi7
  · exact tihany_4_4_alpha_le_3_at_14_and_ge_18 hα hchi7 (Or.inr h18)

end K4FreeNine

end TihanyNineAndFifteen

#print axioms TihanyNineAndFifteen.k4_free_6_no_I3_of_not_3col
#print axioms TihanyNineAndFifteen.k4_free_6_not_3col_has_hub
#print axioms TihanyNineAndFifteen.k4_free_le_9_four_colorable
#print axioms TihanyNineAndFifteen.k4_free_le_12_five_colorable
#print axioms TihanyNineAndFifteen.k4_free_le_15_six_colorable
#print axioms TihanyNineAndFifteen.tihany_4_4_alpha_le_3_at_14_15_and_ge_18

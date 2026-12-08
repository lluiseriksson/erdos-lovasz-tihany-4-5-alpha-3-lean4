import TihanySmall

/-!
# Erdős–Lovász–Tihany Conjecture for All `(s, t)` when `α(G) ≤ 2`

This module gives the first complete, self-contained, axiom-clean Lean 4 + Mathlib
formalization of the theorem of Balogh–Kostochka–Prince–Stiebitz (2009):
for every pair of integers `s, t ≥ 2`, every finite simple graph `G` with
independence number `α(G) ≤ 2`, clique number `ω(G) < s + t - 1`, and chromatic
number `χ(G) ≥ s + t - 1` is `(s, t)`-splittable.

## Proof Architecture (Elementary 5-Line Book Proof)
By strong induction on `k = s + t - 1 ≥ 3`:
1. Pass to a `k`-vertex-critical induced subgraph `H ⊆ G` (`exists_critical_subgraph`).
2. **Small order (`|V(H)| ≤ 2k - 2`):** By Gallai's Theorem (`gallai_join_of_critical_le`),
   `H = A + B` is a nontrivial complete join with `χ(A) + χ(B) = k`. Since `ω(H) < k`,
   one part (say `A`) satisfies `ω(A) < χ(A) < k` (hence `χ(A) ≥ 3`), so the induction
   hypothesis splits `A` into `(s₁, t₁)` with `s₁ = min (χ(A) - 1) s`, and `B` lifts the
   splitting to `(s, t)` via `isSplittable_join` or one-sided join addition.
3. **Large order (`|V(H)| ≥ 2k`):** Any `(2s - 1)`-element subset `S` and its complement `T`
   (`|T| ≥ 2t - 1`) satisfy `χ(S) ≥ s` and `χ(T) ≥ t` since `α(H) ≤ 2`.
4. **Critical boundary (`|V(H)| = 2k - 1 = 2s + 2t - 3`):** Pick any `v ∈ V(H)`. Since
   `α(H) ≤ 2`, its non-neighborhood `M = nonNeighborFinset H v` is a clique!
   - If `|M| ≥ s`, pick a `K_s ⊆ M` as `S`; then `|T| = s + 2t - 3 ≥ 2t - 1`, so `χ(T) ≥ t`.
   - If `|M| < s`, extend `M` inside `V(H) \ {v}` to a `(2s - 1)`-set `S`; then `χ(S) ≥ s`,
     and `v` is universal in `T = V(H) \ S` (`|T \ {v}| = 2t - 3`), giving `χ(T) ≥ t`.
-/

namespace TihanyAlphaTwo

open SimpleGraph TihanyRamsey TihanyJoinSplit GallaiCritical TihanySmall

/-- One-sided join lifting: if `G = G[A] + G[V \ A]` is a join, `G[A]` is `(s₁, t₁)`-splittable,
and `χ(G[V \ A]) ≥ b`, then `G` is `(s₁ + b, t₁)`-splittable. -/
theorem isSplittable_join_add_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {s₁ t₁ b : ℕ}
    (hs1 : 1 ≤ s₁) (hb : 1 ≤ b) (hjoin : IsJoinCut G A)
    (hA_split : IsSplittable (G.induce (A : Set V)) s₁ t₁)
    (hB_chi : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin (b - 1)))) :
    IsSplittable G (s₁ + b) t₁ := by
  classical
  set B : Finset V := Finset.univ \ A
  rcases hA_split with ⟨A₁', A₂', hAdisj', hA1', hA2'⟩
  let embA : (A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set A₁ : Finset V := A₁'.map embA
  set A₂ : Finset V := A₂'.map embA
  have hA1_sub : A₁ ⊆ A := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  have hA2_sub : A₂ ⊆ A := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  have hA1A2_disj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨v, hv, hvu⟩
    have huv : v = u := Subtype.ext hvu
    subst huv
    exact Finset.disjoint_left.mp hAdisj' hu hv
  have hA1_chi : ¬ Nonempty ((G.induce (A₁ : Set V)).Coloring (Fin (s₁ - 1))) := by
    intro ⟨c⟩
    apply hA1'
    refine ⟨SimpleGraph.Coloring.mk (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
    intro u v huv
    exact c.valid huv
  have hA2_chi : ¬ Nonempty ((G.induce (A₂ : Set V)).Coloring (Fin (t₁ - 1))) := by
    intro ⟨c⟩
    apply hA2'
    refine ⟨SimpleGraph.Coloring.mk (fun u => c ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩) ?_⟩
    intro u v huv
    exact c.valid huv
  refine ⟨B ∪ A₁, A₂, ?_, ?_, hA2_chi⟩
  · rw [Finset.disjoint_union_left]
    refine ⟨?_, hA1A2_disj⟩
    rw [Finset.disjoint_left]
    intro x hxB hxA2
    exact (Finset.mem_sdiff.mp hxB).2 (hA2_sub hxA2)
  · have hBA1_chi : ¬ Nonempty ((G.induce ((B ∪ A₁ : Finset V) : Set V)).Coloring (Fin (b + s₁ - 1))) := by
      have hBA1_disj : Disjoint B A₁ := by
        rw [Finset.disjoint_left]
        intro x hxB hxA1
        exact (Finset.mem_sdiff.mp hxB).2 (hA1_sub hxA1)
      have hBA1_adj : ∀ u ∈ B, ∀ v ∈ A₁, G.Adj u v := by
        intro u huB v hvA1
        exact (hjoin v (hA1_sub hvA1) u (Finset.mem_sdiff.mp huB).2).symm
      exact not_colorable_join_subset hBA1_disj hBA1_adj hb hs1 hB_chi hA1_chi
    have heq : s₁ + b - 1 = b + s₁ - 1 := by omega
    rw [heq]
    exact hBA1_chi

/-- Symmetric one-sided join lifting: adds `B` to the right side `T`. -/
theorem isSplittable_join_add_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {s₁ t₁ b : ℕ}
    (ht1 : 1 ≤ t₁) (hb : 1 ≤ b) (hjoin : IsJoinCut G A)
    (hA_split : IsSplittable (G.induce (A : Set V)) s₁ t₁)
    (hB_chi : ¬ Nonempty ((G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin (b - 1)))) :
    IsSplittable G s₁ (t₁ + b) := by
  have hswap : IsSplittable (G.induce (A : Set V)) t₁ s₁ := by
    rcases hA_split with ⟨S, T, hdisj, hS, hT⟩
    exact ⟨T, S, hdisj.symm, hT, hS⟩
  have hres := isSplittable_join_add_left ht1 hb hjoin hswap hB_chi
  rcases hres with ⟨S, T, hdisj, hS, hT⟩
  exact ⟨T, S, hdisj.symm, hT, hS⟩

/-- Every `1`-chromatic graph has a `K_1` and every `2`-chromatic graph has a `K_2`. -/
lemma hasClique_of_chi_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hno : ¬ Nonempty (G.Coloring (Fin (a - 1)))) :
    HasClique G a := by
  interval_cases a
  · -- a = 1: V is nonempty
    have hne : Nonempty V := by
      by_contra h
      apply hno
      refine ⟨SimpleGraph.Coloring.mk (fun v => False.elim (h ⟨v⟩)) ?_⟩
      intro u _ _; exact False.elim (h ⟨u⟩)
    rcases hne with ⟨v⟩
    refine ⟨{v}, ?_, Finset.card_singleton v⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · -- a = 2: G has an edge
    rcases exists_edge_of_not_one_colorable hno with ⟨u, v, huv⟩
    refine ⟨{u, v}, ?_, Finset.card_pair (G.ne_of_adj huv)⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · exact huv.symm
    · exact absurd rfl hxy

/-- In a graph with `α(G) ≤ 2`, the non-neighborhood of any vertex `v` is a clique. -/
lemma isNClique_nonNeighbor_of_alphaLe2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hα : AlphaLe G 2) (v : V) :
    G.IsClique (nonNeighborFinset G v : Set V) := by
  intro x hx y hy hxy
  by_contra hna
  rw [Finset.mem_coe, mem_nonNeighborFinset] at hx hy
  have hI3 : HasIndep G 3 := by
    refine ⟨{v, x, y}, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hx.2
      · exact hy.2
      · exact fun h => hx.2 h.symm
      · exact absurd rfl hab
      · exact hna
      · exact fun h => hy.2 h.symm
      · exact fun h => hna h.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hx.1.symm, hy.1.symm⟩
  rcases hI3 with ⟨I, hIind, hIcard⟩
  have := hα I hIind
  omega

/-- Strong-induction driver for `tihany_all_of_alpha_le_2` on `k = s + t - 1`. -/
private theorem tihany_alpha_le_2_aux :
    ∀ k : ℕ, 3 ≤ k →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : ℕ},
      2 ≤ s → 2 ≤ t → s + t - 1 = k →
      AlphaLe G 2 → ¬ HasClique G k →
      ¬ Nonempty (G.Coloring (Fin (k - 1))) →
      IsSplittable G s t := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk V _ _ G s t hs ht hst hα hnoK hnoCol
    classical
    -- Pass to a k-vertex-critical induced subgraph H = G[U]
    rcases exists_critical_subgraph (by omega) hnoCol with ⟨U, hUcrit⟩
    have hUα : AlphaLe (G.induce (U : Set V)) 2 := TihanyRamsey.alphaLe_induce hα U
    have hUnoK : ¬ HasClique (G.induce (U : Set V)) k :=
      fun h => hnoK (hasClique_of_induce h)
    suffices hUsplit : IsSplittable (G.induce (U : Set V)) s t from
      isSplittable_of_induce hUsplit
    -- Work directly on H = G.induce (U : Set V)
    set H := G.induce (U : Set V)
    by_cases hle : Fintype.card (U : Set V) ≤ 2 * k - 2
    · -- Case 1: |V(H)| ≤ 2k - 2 -> Gallai's theorem yields a nontrivial join H = A + B!
      rcases gallai_join_of_critical_le (by omega) hUcrit hle with ⟨A, hAne, hBne, hjoin⟩
      rcases isVertexCritical_join_parts (by omega) hUcrit hjoin hAne hBne with
        ⟨a, b, ha1, hb1, hab, hAcrit, hBcrit⟩
      -- Helper: if part P (with join cut P, χ(P)=p, χ(Q)=q, p+q=k) is NOT K_p-containing,
      -- then H is (s, t)-splittable by induction on p < k!
      have split_of_left_noK : ∀ {P : Finset (U : Set V)} {p q : ℕ},
          IsJoinCut H P → 1 ≤ p → 1 ≤ q → p + q = k →
          IsVertexCritical (H.induce (P : Set (U : Set V))) p →
          IsVertexCritical (H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))) q →
          ¬ HasClique (H.induce (P : Set (U : Set V))) p →
          IsSplittable H s t := by
        intro P p q hjp hp1 hq1 hpq hPcrit hQcrit hPnoK
        have hp3 : 3 ≤ p := by
          by_contra hlt
          exact hPnoK (hasClique_of_chi_le_two hp1 (by omega) hPcrit.1)
        have hpk : p < k := by omega
        -- Choose s₁ = min (p - 1) s, t₁ = p + 1 - s₁
        set s₁ := min (p - 1) s
        set t₁ := p + 1 - s₁
        have hs1_ge2 : 2 ≤ s₁ := le_min (by omega) hs
        have ht1_ge2 : 2 ≤ t₁ := by
          have : s₁ ≤ p - 1 := min_le_left _ _
          omega
        have hs1_le : s₁ ≤ s := min_le_right _ _
        have ht1_le : t₁ ≤ t := by
          by_cases hcmp : p - 1 ≤ s
          · have : s₁ = p - 1 := min_eq_left hcmp
            omega
          · have : s₁ = s := min_eq_right (by omega)
            omega
        have hst1 : s₁ + t₁ - 1 = p := by omega
        have hPα : AlphaLe (H.induce (P : Set (U : Set V))) 2 := TihanyRamsey.alphaLe_induce hUα P
        have hPsplit : IsSplittable (H.induce (P : Set (U : Set V))) s₁ t₁ :=
          ih p hpk hp3 hs1_ge2 ht1_ge2 hst1 hPα hPnoK hPcrit.1
        set s₂ := s - s₁
        set t₂ := t - t₁
        have hs2t2 : s₂ + t₂ = q := by omega
        by_cases hs2_0 : s₂ = 0
        · have ht2_q : t₂ = q := by omega
          have heq_s : s = s₁ := by omega
          have heq_t : t = t₁ + q := by omega
          rw [heq_s, heq_t]
          exact isSplittable_join_add_right (by omega) hq1 hjp hPsplit hQcrit.1
        · by_cases ht2_0 : t₂ = 0
          · have hs2_q : s₂ = q := by omega
            have heq_s : s = s₁ + q := by omega
            have heq_t : t = t₁ := by omega
            rw [heq_s, heq_t]
            exact isSplittable_join_add_left (by omega) hq1 hjp hPsplit hQcrit.1
          · have hs2_1 : 1 ≤ s₂ := by omega
            have ht2_1 : 1 ≤ t₂ := by omega
            have heq_s : s = s₁ + s₂ := by omega
            have heq_t : t = t₁ + t₂ := by omega
            have hQchi : ¬ Nonempty ((H.induce ((Finset.univ \ P : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (s₂ + t₂ - 1))) := by
              rw [hs2t2]; exact hQcrit.1
            rw [heq_s, heq_t]
            exact isSplittable_join hjp (by omega) (by omega) hs2_1 ht2_1 hPsplit hQchi
      by_cases hAK : HasClique (H.induce (A : Set (U : Set V))) a
      · -- Then B cannot contain a K_b (else A + B contains K_{a+b} = K_k!)
        have hBnoK : ¬ HasClique (H.induce ((Finset.univ \ A : Finset (U : Set V)) : Set (U : Set V))) b := by
          intro hBK
          have hHK : HasClique H (a + b) := hasClique_join_add hjoin hAK hBK
          rw [hab] at hHK
          exact hUnoK hHK
        have hcompl_eq : Finset.univ \ (Finset.univ \ A) = A := by
          ext x; simp
        have hAcrit' : IsVertexCritical (H.induce ((Finset.univ \ (Finset.univ \ A) : Finset (U : Set V)) : Set (U : Set V))) a := by
          rw [hcompl_eq]; exact hAcrit
        exact split_of_left_noK (isJoinCut_compl hjoin) hb1 ha1 (by omega) hBcrit hAcrit' hBnoK
      · exact split_of_left_noK hjoin ha1 hb1 hab hAcrit hBcrit hAK
    · -- Case 2: |V(H)| ≥ 2k - 1
      by_cases hge : 2 * k ≤ Fintype.card (U : Set V)
      · -- Subcase 2a: |V(H)| ≥ 2k -> any (2s - 1)-subset S and complement T work!
        have hle_card : 2 * s - 1 ≤ (Finset.univ : Finset (U : Set V)).card := by
          rw [Finset.card_univ]; omega
        rcases Finset.exists_subset_card_eq hle_card with ⟨S, _, hScard⟩
        refine ⟨S, Finset.univ \ S, Finset.disjoint_sdiff, ?_, ?_⟩
        · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα S)
          rw [card_coe_set, hScard]; omega
        · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα (Finset.univ \ S))
          rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ, hScard]
          omega
      · -- Subcase 2b: |V(H)| = 2k - 1 = 2s + 2t - 3
        have hcard_eq : Fintype.card (U : Set V) = 2 * k - 1 := by omega
        have hpos : 0 < Fintype.card (U : Set V) := by omega
        have hne : Nonempty (U : Set V) := Fintype.card_pos_iff.mp hpos
        rcases hne with ⟨v⟩
        set M : Finset (U : Set V) := nonNeighborFinset H v
        have hM_clique : H.IsClique (M : Set (U : Set V)) :=
          isNClique_nonNeighbor_of_alphaLe2 hUα v
        by_cases hMs : s ≤ M.card
        · -- |M| ≥ s -> pick S ⊆ M of size s (a K_s!) and T = univ \ S (size ≥ 2t - 1)
          rcases Finset.exists_subset_card_eq hMs with ⟨S, hSM, hScard⟩
          have hS_clique : H.IsNClique s S := ⟨hM_clique.subset (Finset.coe_subset.mpr hSM), hScard⟩
          refine ⟨S, Finset.univ \ S, Finset.disjoint_sdiff, ?_, ?_⟩
          · exact not_colorable_induce_of_clique (by omega) hS_clique
          · apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα (Finset.univ \ S))
            rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ S),
              Finset.card_univ, hScard]
            omega
        · -- |M| < s -> extend M inside (univ.erase v) to a (2s - 1)-set S!
          have hv_notM : v ∉ M := by
            rw [mem_nonNeighborFinset]; exact fun h => h.1 rfl
          have hM_sub : M ⊆ Finset.univ.erase v := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨(mem_nonNeighborFinset.mp hx).1, Finset.mem_univ x⟩
          set R := (Finset.univ.erase v) \ M
          have hR_card : R.card = Fintype.card (U : Set V) - 1 - M.card := by
            rw [Finset.card_sdiff_of_subset hM_sub, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ]
          have hneed : 2 * s - 1 - M.card ≤ R.card := by omega
          rcases Finset.exists_subset_card_eq hneed with ⟨S', hS'R, hS'card⟩
          set S := M ∪ S'
          have hMS'_disj : Disjoint M S' :=
            Disjoint.mono_right hS'R disjoint_sdiff_self_right
          have hScard : S.card = 2 * s - 1 := by
            rw [Finset.card_union_of_disjoint hMS'_disj]; omega
          have hv_notS : v ∉ S := by
            rw [Finset.mem_union]; push Not
            refine ⟨hv_notM, fun hv' => ?_⟩
            have := Finset.mem_sdiff.mp (hS'R hv')
            exact (Finset.mem_erase.mp this.1).1 rfl
          set T := Finset.univ \ S
          have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notS⟩
          have hTcard : T.card = 2 * t - 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
            omega
          -- v is adjacent to every u ∈ T.erase v!
          have hv_adj_all : ∀ u ∈ T.erase v, H.Adj v u := by
            intro u hu
            have huv : u ≠ v := (Finset.mem_erase.mp hu).1
            have hu_notS : u ∉ S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2).2
            have hu_notM : u ∉ M := fun hm => hu_notS (Finset.mem_union_left S' hm)
            by_contra hna
            exact hu_notM (mem_nonNeighborFinset.mpr ⟨huv, hna⟩)
          have hTe_card : (T.erase v).card = 2 * t - 3 := by
            rw [Finset.card_erase_of_mem hvT]; omega
          have hTe_chi : ¬ Nonempty ((H.induce ((T.erase v : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin (t - 2))) := by
            apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα (T.erase v))
            rw [card_coe_set, hTe_card]; omega
          have hT_chi : ¬ Nonempty ((H.induce (T : Set (U : Set V))).Coloring (Fin (t - 1))) := by
            have hT_eq : insert v (T.erase v) = T := Finset.insert_erase hvT
            have h1 : ¬ Nonempty ((H.induce ((insert v (T.erase v) : Finset (U : Set V)) : Set (U : Set V))).Coloring (Fin ((t - 2) + 1))) :=
              not_colorable_insert_univ (Finset.notMem_erase v T) hv_adj_all hTe_chi
            have heq : (t - 2) + 1 = t - 1 := by omega
            rw [hT_eq, heq] at h1
            exact h1
          refine ⟨S, T, Finset.disjoint_sdiff, ?_, hT_chi⟩
          apply not_colorable_of_alpha_mul_lt (TihanyRamsey.alphaLe_induce hUα S)
          rw [card_coe_set, hScard]; omega

/-- **Theorem (Balogh–Kostochka–Prince–Stiebitz 2009 — First Lean 4 + Mathlib Formalization):**
For every pair of integers `s, t ≥ 2`, every finite simple graph `G` with `α(G) ≤ 2`,
`ω(G) < s + t - 1`, and `χ(G) ≥ s + t - 1` is `(s, t)`-splittable. -/
theorem tihany_all_of_alpha_le_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hα : AlphaLe G 2) (hnoK : ¬ HasClique G (s + t - 1))
    (hnoCol : ¬ Nonempty (G.Coloring (Fin (s + t - 2)))) :
    IsSplittable G s t := by
  have hk : 3 ≤ s + t - 1 := by omega
  have hnoCol' : ¬ Nonempty (G.Coloring (Fin ((s + t - 1) - 1))) := by
    have : (s + t - 1) - 1 = s + t - 2 := by omega
    rw [this]; exact hnoCol
  exact tihany_alpha_le_2_aux (s + t - 1) hk hs ht rfl hα hnoK hnoCol'

end TihanyAlphaTwo

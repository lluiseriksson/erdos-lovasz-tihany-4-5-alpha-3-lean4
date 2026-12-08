import TihanyDeg78

namespace TihanyDeg6

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyNineAndFifteen
open TihanyJoinSplit TihanySmall TihanyThirteen TihanyTen TihanyDeg78
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cov6_perm_xzy {V : Type*} {v a b c t₅ : V} {f : Fin 5 → V}
    (h : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) :
    ∀ u : V, u = v ∨ u = a ∨ u = c ∨ u = b ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i := fun u => by
  rcases h u with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private lemma cov6_perm_yxz {V : Type*} {v a b c t₅ : V} {f : Fin 5 → V}
    (h : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) :
    ∀ u : V, u = v ∨ u = b ∨ u = a ∨ u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i := fun u => by
  rcases h u with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private lemma cov6_perm_yzx {V : Type*} {v a b c t₅ : V} {f : Fin 5 → V}
    (h : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) :
    ∀ u : V, u = v ∨ u = b ∨ u = c ∨ u = a ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i :=
  cov6_perm_xzy (cov6_perm_yxz h)

private lemma cov6_perm_zxy {V : Type*} {v a b c t₅ : V} {f : Fin 5 → V}
    (h : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) :
    ∀ u : V, u = v ∨ u = c ∨ u = a ∨ u = b ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i :=
  cov6_perm_yxz (cov6_perm_xzy h)

private lemma cov6_perm_zyx {V : Type*} {v a b c t₅ : V} {f : Fin 5 → V}
    (h : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) :
    ∀ u : V, u = v ∨ u = c ∨ u = b ∨ u = a ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i :=
  cov6_perm_xzy (cov6_perm_zxy h)

set_option maxHeartbeats 1600000 in
/-- **Degree `6` case on `10` vertices (`Δ(G) ≤ 6`):**
- If `M(v) = {a, b, c}` is NOT a `K₃` (say `a ≁ b`): at least one non-edge leaves `c` with `deg_{N(v)}(c) ≤ 4`,
  so `triangle_free_6_plus_one_deg4_three_col` 3-colors `N(v) ∪ {c}` and `{v, a, b}` gets color `3`!
- If `M(v) = K₃ = {a, b, c}`:
  - If `N(v)` is `2`-colorable: either some `X_{ij}` lies in one side (apply `three_col_of_bip_and_common_in_side`)
    or `X_{bc} ⊔ X_{ac} ⊔ X_{ab} = N(v)` (direct 4-coloring with `{v}` in color `3`).
  - If `N(v) = C₅ + t₅`: our 30-line 9-coloring boolean proof closes every case! -/
theorem k4_free_10_deg_6 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 10)
    (hmax6 : ∀ u : V, G.degree u ≤ 6) {v : V} (hdeg6 : G.degree v = 6) :
    Nonempty (G.Coloring (Fin 4)) := by
  let N : Finset V := G.neighborFinset v
  let M : Finset V := nonNeighborFinset G v
  have hN6 : N.card = 6 := hdeg6
  have hNM_disj : Disjoint N M := by
    rw [Finset.disjoint_left]; intro x hxN hxM
    exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hxN)
  have hM3 : M.card = 3 := by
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
      Finset.card_univ, hcard, hN6] at hc; omega
  rcases Finset.card_eq_three.mp hM3 with ⟨a, b, c, hab, hac, hbc, hMeq⟩
  have haM : a ∈ M := by rw [hMeq]; simp
  have hbM : b ∈ M := by rw [hMeq]; simp
  have hcM : c ∈ M := by rw [hMeq]; simp
  have hnoK3_N : ∀ p ∈ N, ∀ q ∈ N, ∀ r ∈ N, ¬ (G.Adj p q ∧ G.Adj p r ∧ G.Adj q r) := fun p hp q hq r hr ⟨h1, h2, h3⟩ =>
    hnoK4 (hasClique4_of_quad ((SimpleGraph.mem_neighborFinset G v p).mp hp)
      ((SimpleGraph.mem_neighborFinset G v q).mp hq) ((SimpleGraph.mem_neighborFinset G v r).mp hr) h1 h2 h3)
  -- Helper for M(v) ≠ K₃: if x, y, z partition M with x ≁ y and (N_z ∩ N).card ≤ 4, done via Lemma 5!
  have hnon_k3_helper : ∀ x y z : V, x ∈ M → y ∈ M → z ∈ M →
      x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y → (G.neighborFinset z ∩ N).card ≤ 4 →
      Nonempty (G.Coloring (Fin 4)) := by
    intro x y z hxM' hyM' hzM' hxy hxz hyz hnxy hdz4
    have hvx : ¬ G.Adj v x := (Finset.mem_filter.mp hxM').2.2
    have hvy : ¬ G.Adj v y := (Finset.mem_filter.mp hyM').2.2
    have hMxyz : M = {x, y, z} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton, hM3]
    apply colorable_succ_of_indep_sdiff (I := {v, x, y}) (by
      intro p hp q hq hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hvx hadj
      · exact hvy hadj
      · exact hvx (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
      · exact hnxy hadj
      · exact hvy (G.symm.symm _ _ hadj)
      · exact hnxy (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj)
    let R : Finset V := Finset.univ \ {v, x, y}
    have hR7 : Fintype.card ↥(R : Set V) = 7 := by
      rw [card_coe_set', Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem (by simp [(Finset.mem_filter.mp hxM').2.1.symm, (Finset.mem_filter.mp hyM').2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
      by simp [(Finset.mem_filter.mp hzM').2.1, hxz.symm, hyz.symm]⟩
    apply triangle_free_6_plus_one_deg4_three_col hR7 (c := ⟨z, hzR⟩)
    · rintro ⟨K, hKclq, hK3⟩
      rcases Finset.card_eq_three.mp hK3 with ⟨p, q, r, hpq, hpr, hqr, hKeq⟩
      have hmemN : ∀ t : ↥((Finset.univ.erase (⟨z, hzR⟩ : ↥(R : Set V)) : Finset ↥(R : Set V)) : Set ↥(R : Set V)),
          t.1.1 ∈ N := by
        intro t
        have htz : t.1.1 ≠ z := fun h => (Finset.mem_erase.mp t.2).1 (Subtype.ext h)
        have htnot := (Finset.mem_sdiff.mp t.1.2).2
        by_contra hnN
        have htM : t.1.1 ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => htnot (by simp [h]), fun h => hnN ((SimpleGraph.mem_neighborFinset G v _).mpr h)⟩
        rw [hMxyz] at htM; simp only [Finset.mem_insert, Finset.mem_singleton] at htM
        rcases htM with h | h | h
        · exact htnot (by simp [h])
        · exact htnot (by simp [h])
        · exact htz h
      have hpK : p ∈ (K : Set _) := by rw [hKeq, Finset.mem_coe]; exact Finset.mem_insert_self _ _
      have hqK : q ∈ (K : Set _) := by rw [hKeq, Finset.mem_coe]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hrK : r ∈ (K : Set _) := by rw [hKeq, Finset.mem_coe]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hnoK3_N p.1.1 (hmemN p) q.1.1 (hmemN q) r.1.1 (hmemN r)
        ⟨hKclq hpK hqK hpq, hKclq hpK hrK hpr, hKclq hqK hrK hqr⟩
    · rw [SimpleGraph.degree]
      have hsub : ((G.induce (R : Set V)).neighborFinset ⟨z, hzR⟩).image Subtype.val ⊆ G.neighborFinset z ∩ N := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨⟨t', ht'R⟩, ht'N, rfl⟩
        have hzt : G.Adj z t' := (SimpleGraph.mem_neighborFinset (G.induce (R : Set V)) ⟨z, hzR⟩ ⟨t', ht'R⟩).mp ht'N
        have ht'not := (Finset.mem_sdiff.mp ht'R).2
        have htN : t' ∈ N := by
          by_contra hnN
          have htM : t' ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => ht'not (by simp [h]), fun h => hnN ((SimpleGraph.mem_neighborFinset G v _).mpr h)⟩
          rw [hMxyz] at htM; simp only [Finset.mem_insert, Finset.mem_singleton] at htM
          rcases htM with rfl | rfl | rfl
          · exact ht'not (by simp)
          · exact ht'not (by simp)
          · exact G.loopless.irrefl _ hzt
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z t').mpr hzt, htN⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
      exact hle.trans hdz4
  -- Helper: if x, y ∈ M with x ~ y, then deg_N(x) ≤ 5; if x ~ y and x ~ z, then deg_N(x) ≤ 4!
  have hdegN_le_of_M : ∀ x y : V, x ∈ M → y ∈ M → G.Adj x y → (G.neighborFinset x ∩ N).card ≤ 5 := by
    intro x y _ hyM' hxy
    have hy_notN : y ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hyM'
    have hsub : G.neighborFinset x ∩ N ⊆ (G.neighborFinset x).erase y := fun t ht =>
      Finset.mem_erase.mpr ⟨fun h => hy_notN (h ▸ (Finset.mem_inter.mp ht).2), (Finset.mem_inter.mp ht).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x y).mpr hxy)] at hle
    have := hmax6 x; rw [SimpleGraph.degree] at this; omega
  have hdegN_le4_of_M2 : ∀ x y z : V, x ∈ M → y ∈ M → z ∈ M → y ≠ z → G.Adj x y → G.Adj x z →
      (G.neighborFinset x ∩ N).card ≤ 4 := by
    intro x y z _ hyM' hzM' hyz hxy hxz
    have hy_notN : y ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hyM'
    have hz_notN : z ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hzM'
    have hsub : G.neighborFinset x ∩ N ⊆ ((G.neighborFinset x).erase y).erase z := fun t ht =>
      Finset.mem_erase.mpr ⟨fun h => hz_notN (h ▸ (Finset.mem_inter.mp ht).2),
        Finset.mem_erase.mpr ⟨fun h => hy_notN (h ▸ (Finset.mem_inter.mp ht).2), (Finset.mem_inter.mp ht).1⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyz.symm, (SimpleGraph.mem_neighborFinset G x z).mpr hxz⟩),
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x y).mpr hxy)] at hle
    have := hmax6 x; rw [SimpleGraph.degree] at this; omega
  -- Helper: if x, y, z ∈ M have x ≁ y, x ≁ z, y ~ z, then min(deg_N(y), deg_N(z)) ≤ 4!
  have htwo_nonedges : ∀ x y z : V, x ∈ M → y ∈ M → z ∈ M →
      x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → G.Adj y z →
      Nonempty (G.Coloring (Fin 4)) := by
    intro x y z hxM' hyM' hzM' hxy hxz hyz hnxy hnxz eyz
    have hcomm_le3 : ((G.neighborFinset y ∩ N) ∩ (G.neighborFinset z ∩ N)).card ≤ 3 := by
      apply hα
      intro p hp q hq _ hpq
      exact hnoK4 (hasClique4_of_quad eyz
        ((SimpleGraph.mem_neighborFinset G y p).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp).1).1)
        ((SimpleGraph.mem_neighborFinset G y q).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hq).1).1)
        ((SimpleGraph.mem_neighborFinset G z p).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp).2).1)
        ((SimpleGraph.mem_neighborFinset G z q).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hq).2).1) hpq)
    have hun := Finset.card_union_add_card_inter (G.neighborFinset y ∩ N) (G.neighborFinset z ∩ N)
    have hle6 : ((G.neighborFinset y ∩ N) ∪ (G.neighborFinset z ∩ N)).card ≤ 6 :=
      hN6 ▸ Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    by_cases hdy4 : (G.neighborFinset y ∩ N).card ≤ 4
    · exact hnon_k3_helper x z y hxM' hzM' hyM' hxz hxy hyz.symm hnxz hdy4
    · exact hnon_k3_helper x y z hxM' hyM' hzM' hxy hxz hyz hnxy (by omega)
  -- Case 1: M(v) is NOT a K₃!
  by_cases hM_k3 : G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  swap
  · -- At least one non-edge in M(v) = {a, b, c}!
    by_cases eab : G.Adj a b
    · by_cases eac : G.Adj a c
      · have nbc : ¬ G.Adj b c := fun h => hM_k3 ⟨eab, eac, h⟩
        exact hnon_k3_helper b c a hbM hcM haM hbc hab.symm hac.symm nbc
          (hdegN_le4_of_M2 a b c haM hbM hcM hbc eab eac)
      · by_cases ebc : G.Adj b c
        · exact hnon_k3_helper a c b haM hcM hbM hac hab hbc.symm eac
            (hdegN_le4_of_M2 b a c hbM haM hcM hac (G.symm.symm _ _ eab) ebc)
        · exact htwo_nonedges c a b hcM haM hbM hac.symm hbc.symm hab
            (fun h => eac (G.symm.symm _ _ h)) (fun h => ebc (G.symm.symm _ _ h)) eab
    · by_cases eac : G.Adj a c
      · by_cases ebc : G.Adj b c
        · exact hnon_k3_helper a b c haM hbM hcM hab hac hbc eab
            (hdegN_le4_of_M2 c a b hcM haM hbM hab (G.symm.symm _ _ eac) (G.symm.symm _ _ ebc))
        · exact htwo_nonedges b a c hbM haM hcM hab.symm hbc hac
            (fun h => eab (G.symm.symm _ _ h)) ebc eac
      · by_cases ebc : G.Adj b c
        · exact htwo_nonedges a b c haM hbM hcM hab hac hbc eab eac ebc
        · exfalso
          exact absurd_indep4 hα
            (Finset.mem_filter.mp haM).2.1.symm (Finset.mem_filter.mp hbM).2.1.symm
            (Finset.mem_filter.mp hcM).2.1.symm hab hac hbc
            (Finset.mem_filter.mp haM).2.2 (Finset.mem_filter.mp hbM).2.2
            (Finset.mem_filter.mp hcM).2.2 eab eac ebc
  -- Case 2: M(v) = {a, b, c} IS a K₃!
  rcases hM_k3 with ⟨eab, eac, ebc⟩
  have hda4 : (G.neighborFinset a ∩ N).card ≤ 4 := hdegN_le4_of_M2 a b c haM hbM hcM hbc eab eac
  have hdb4 : (G.neighborFinset b ∩ N).card ≤ 4 := hdegN_le4_of_M2 b a c hbM haM hcM hac (G.symm.symm _ _ eab) ebc
  have hdc4 : (G.neighborFinset c ∩ N).card ≤ 4 := hdegN_le4_of_M2 c a b hcM haM hbM hab (G.symm.symm _ _ eac) (G.symm.symm _ _ ebc)
  have ha_notN : a ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h haM
  have hb_notN : b ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hbM
  have hc_notN : c ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hcM
  -- Split on whether N (6 vertices, triangle-free) is 2-colorable or C₅ + t₅!
  rcases triangle_free_6_two_col_or_c5_clone (no_triangle_of_no_k4_neighbor hnoK4)
    (by rw [card_coe_set', hN6]) with hN2 | ⟨fN, t₅N, hfN_inj, ht5N_ne, hfN_adj, nt0, nt2, nt3⟩
  · rcases hN2 with ⟨cN⟩
    -- Subcase 2a: N is 2-colorable!
    let Xab : Finset V := N.filter (fun u => G.Adj a u ∧ G.Adj b u)
    let Xac : Finset V := N.filter (fun u => G.Adj a u ∧ G.Adj c u)
    let Xbc : Finset V := N.filter (fun u => G.Adj b u ∧ G.Adj c u)
    have htry_pair : ∀ x y z : V, x ∈ M → y ∈ M → z ∈ M → x ≠ y → x ≠ z → y ≠ z →
        x ∉ N → y ∉ N →
        ((∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 0) ∨
         (∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 1)) →
        Nonempty (G.Coloring (Fin 4)) := by
      intro x y z hxM' hyM' hzM' hxy hxz hyz hxN hyN hside
      have hvz : ¬ G.Adj v z := (Finset.mem_filter.mp hzM').2.2
      have hMxyz : M = {x, y, z} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_insert_of_notMem (by simp [hyz]),
            Finset.card_singleton, hM3]
      apply colorable_succ_of_indep_sdiff (I := {v, z}) (by
        intro p hp q hq hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact hvz hadj
        · exact hvz (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj)
      have hrest : Finset.univ \ ({v, z} : Finset V) = insert x (insert y N) := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨htv, htz⟩
          by_cases htN : t ∈ N; · exact Or.inr (Or.inr htN)
          have htM : t ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ t, htv,
            fun h => htN ((SimpleGraph.mem_neighborFinset G v t).mpr h)⟩
          rw [hMxyz] at htM; simp only [Finset.mem_insert, Finset.mem_singleton] at htM
          rcases htM with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl htz
        · rintro (rfl | rfl | htN)
          · exact ⟨(Finset.mem_filter.mp hxM').2.1, hxz⟩
          · exact ⟨(Finset.mem_filter.mp hyM').2.1, hyz⟩
          · exact ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v t).mp htN)).symm,
              fun h => Finset.disjoint_left.mp hNM_disj htN (h ▸ hzM')⟩
      rw [hrest]
      exact three_col_of_bip_and_common_in_side hxN hyN hxy cN hside
    by_cases h1 : (∀ u (hu : u ∈ N), G.Adj a u → G.Adj b u → cN ⟨u, hu⟩ = 0) ∨
                  (∀ u (hu : u ∈ N), G.Adj a u → G.Adj b u → cN ⟨u, hu⟩ = 1)
    · exact htry_pair a b c haM hbM hcM hab hac hbc ha_notN hb_notN h1
    by_cases h2 : (∀ u (hu : u ∈ N), G.Adj a u → G.Adj c u → cN ⟨u, hu⟩ = 0) ∨
                  (∀ u (hu : u ∈ N), G.Adj a u → G.Adj c u → cN ⟨u, hu⟩ = 1)
    · exact htry_pair a c b haM hcM hbM hac hab hbc.symm ha_notN hc_notN h2
    by_cases h3 : (∀ u (hu : u ∈ N), G.Adj b u → G.Adj c u → cN ⟨u, hu⟩ = 0) ∨
                  (∀ u (hu : u ∈ N), G.Adj b u → G.Adj c u → cN ⟨u, hu⟩ = 1)
    · exact htry_pair b c a hbM hcM haM hbc hab.symm hac.symm hb_notN hc_notN h3
    -- Otherwise ALL THREE of Xab, Xac, Xbc have card ≥ 2! Since pairwise disjoint ⊆ N (size 6), Xab ⊔ Xac ⊔ Xbc = N!
    have hge2 : ∀ x y : V,
        ¬ ((∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 0) ∨
           (∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 1)) →
        2 ≤ (N.filter (fun u => G.Adj x u ∧ G.Adj y u)).card := by
      intro x y hno
      push Not at hno
      rcases hno.1 with ⟨u1, hu1N, h1x, h1y, hc1⟩
      rcases hno.2 with ⟨u2, hu2N, h2x, h2y, hc2⟩
      have hne : u1 ≠ u2 := by
        rintro rfl
        generalize h : cN ⟨u1, hu1N⟩ = c0 at hc1 hc2
        fin_cases c0; exact hc1 rfl; exact hc2 rfl
      have hsub : ({u1, u2} : Finset V) ⊆ N.filter (fun u => G.Adj x u ∧ G.Adj y u) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hu1N, h1x, h1y⟩
        · exact Finset.mem_filter.mpr ⟨hu2N, h2x, h2y⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; exact hle
    have hab2 : 2 ≤ Xab.card := hge2 a b h1
    have hac2 : 2 ≤ Xac.card := hge2 a c h2
    have hbc2 : 2 ≤ Xbc.card := hge2 b c h3
    have hd1 : Disjoint Xab Xac := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      exact hnoK4 (hasClique4_of_quad eab eac (Finset.mem_filter.mp hu1).2.1 ebc
        (Finset.mem_filter.mp hu1).2.2 (Finset.mem_filter.mp hu2).2.2)
    have hd2 : Disjoint (Xab ∪ Xac) Xbc := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rcases Finset.mem_union.mp hu1 with h | h
      · exact hnoK4 (hasClique4_of_quad eab eac (Finset.mem_filter.mp h).2.1 ebc
          (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hu2).2.2)
      · exact hnoK4 (hasClique4_of_quad eab eac (Finset.mem_filter.mp h).2.1 ebc
          (Finset.mem_filter.mp hu2).2.1 (Finset.mem_filter.mp h).2.2)
    have hun_eq : (Xab ∪ Xac) ∪ Xbc = N := by
      apply Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ N) (Finset.filter_subset _ N))
          (Finset.filter_subset _ N))
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hN6]; omega
    -- Color 0 = {c} ∪ Xab, Color 1 = {b} ∪ Xac, Color 2 = {a} ∪ Xbc, Color 3 = {v}!
    let col : V → Fin 4 := fun u =>
      if u = v then 3
      else if u = c ∨ u ∈ Xab then 0
      else if u = b ∨ u ∈ Xac then 1
      else 2
    have hcol_def : ∀ u, col u =
        if u = v then 3 else if u = c ∨ u ∈ Xab then 0 else if u = b ∨ u ∈ Xac then 1 else 2 := fun _ => rfl
    refine ⟨mkColoring col ?_⟩
    intro p q hpq heq
    have hX_ind : ∀ x y : V, G.Adj x y → ∀ p ∈ N.filter (fun u => G.Adj x u ∧ G.Adj y u),
        ∀ q ∈ N.filter (fun u => G.Adj x u ∧ G.Adj y u), ¬ G.Adj p q := by
      intro x y exy p hp q hq hadj
      exact hnoK4 (hasClique4_of_quad exy (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1
        (Finset.mem_filter.mp hp).2.2 (Finset.mem_filter.mp hq).2.2 hadj)
    have h0 : ∀ u, col u = 0 → u = c ∨ u ∈ Xab := by
      intro u hu; by_contra h; rw [hcol_def] at hu
      by_cases hv' : u = v; · simp only [hv', ↓reduceIte] at hu; contradiction
      by_cases h1' : u = b ∨ u ∈ Xac <;> simp only [hv', h, h1', ↓reduceIte] at hu <;> contradiction
    have h1' : ∀ u, col u = 1 → u = b ∨ u ∈ Xac := by
      intro u hu; by_contra h; rw [hcol_def] at hu
      by_cases hv' : u = v; · simp only [hv', ↓reduceIte] at hu; contradiction
      by_cases h0' : u = c ∨ u ∈ Xab; · simp only [hv', h0', ↓reduceIte] at hu; contradiction
      simp only [hv', h0', h, ↓reduceIte] at hu; contradiction
    have h2' : ∀ u, col u = 2 → u = a ∨ u ∈ Xbc := by
      intro u hu; rw [hcol_def] at hu
      by_cases hv' : u = v; · simp only [hv', ↓reduceIte] at hu; contradiction
      by_cases h0' : u = c ∨ u ∈ Xab; · simp only [hv', h0', ↓reduceIte] at hu; contradiction
      by_cases h1'' : u = b ∨ u ∈ Xac; · simp only [hv', h0', h1'', ↓reduceIte] at hu; contradiction
      by_cases huN : u ∈ N
      · rw [← hun_eq, Finset.mem_union, Finset.mem_union] at huN
        rcases huN with (h | h) | h
        · exact absurd (Or.inr h) h0'
        · exact absurd (Or.inr h) h1''
        · exact Or.inr h
      · have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv',
          fun h => huN ((SimpleGraph.mem_neighborFinset G v u).mpr h)⟩
        rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
        rcases huM with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd (Or.inl rfl) h1''
        · exact absurd (Or.inl rfl) h0'
    have h3' : ∀ u, col u = 3 → u = v := by
      intro u hu; by_contra h; rw [hcol_def] at hu
      by_cases h0' : u = c ∨ u ∈ Xab; · simp only [h, h0', ↓reduceIte] at hu; contradiction
      by_cases h1'' : u = b ∨ u ∈ Xac <;> simp only [h, h0', h1'', ↓reduceIte] at hu <;> contradiction
    have hcc : ∃ k : Fin 4, col p = k ∧ col q = k := ⟨col p, rfl, heq.symm⟩
    rcases hcc with ⟨k, hcp, hcq⟩
    fin_cases k
    · rcases h0 p hcp with rfl | hp0 <;> rcases h0 q hcq with rfl | hq0
      · exact G.loopless.irrefl _ hpq
      · exact hnoK4 (hasClique4_of_quad eab eac (Finset.mem_filter.mp hq0).2.1 ebc (Finset.mem_filter.mp hq0).2.2 hpq)
      · exact hnoK4 (hasClique4_of_quad eab eac (Finset.mem_filter.mp hp0).2.1 ebc (Finset.mem_filter.mp hp0).2.2 (G.symm.symm _ _ hpq))
      · exact hX_ind a b eab p hp0 q hq0 hpq
    · rcases h1' p hcp with rfl | hp1 <;> rcases h1' q hcq with rfl | hq1
      · exact G.loopless.irrefl _ hpq
      · exact hnoK4 (hasClique4_of_quad eab eac (Finset.mem_filter.mp hq1).2.1 ebc hpq (Finset.mem_filter.mp hq1).2.2)
      · exact hnoK4 (hasClique4_of_quad eab eac (Finset.mem_filter.mp hp1).2.1 ebc (G.symm.symm _ _ hpq) (Finset.mem_filter.mp hp1).2.2)
      · exact hX_ind a c eac p hp1 q hq1 hpq
    · rcases h2' p hcp with rfl | hp2 <;> rcases h2' q hcq with rfl | hq2
      · exact G.loopless.irrefl _ hpq
      · exact hnoK4 (hasClique4_of_quad eab eac hpq ebc (Finset.mem_filter.mp hq2).2.1 (Finset.mem_filter.mp hq2).2.2)
      · exact hnoK4 (hasClique4_of_quad eab eac (G.symm.symm _ _ hpq) ebc (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp2).2.2)
      · exact hX_ind b c ebc p hp2 q hq2 hpq
    · rw [h3' p hcp, h3' q hcq] at hpq; exact G.loopless.irrefl _ hpq
  · -- Subcase 2b: N = C₅ + t₅ (f 0..4 = C₅, t₅ misses f 0, f 2, f 3)!
    let f : Fin 5 → V := fun i => (fN i).1
    let t₅ : V := t₅N.1
    have hf_inj : Function.Injective f := fun i j hij => hfN_inj (Subtype.ext hij)
    have hf_mem : ∀ i : Fin 5, f i ∈ N := fun i => (fN i).2
    have ht5_mem : t₅ ∈ N := t₅N.2
    have ht5_ne : ∀ i : Fin 5, t₅ ≠ f i := fun i h => ht5N_ne i (Subtype.ext h)
    have hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j := hfN_adj
    have hcov_N : ∀ u ∈ N, u = t₅ ∨ ∃ i : Fin 5, u = f i := by
      have himg : insert t₅ ((Finset.univ : Finset (Fin 5)).image f) = N := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ht5_mem
          · rcases Finset.mem_image.mp hz' with ⟨i, _, rfl⟩; exact hf_mem i
        · have ht5_not : t₅ ∉ (Finset.univ : Finset (Fin 5)).image f := by
            intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact ht5_ne i hi.symm
          rw [Finset.card_insert_of_notMem ht5_not, Finset.card_image_of_injective _ hf_inj,
            Finset.card_univ, Fintype.card_fin, hN6]
      intro u hu; rw [← himg, Finset.mem_insert, Finset.mem_image] at hu
      rcases hu with rfl | ⟨i, _, hi⟩; exact Or.inl rfl; exact Or.inr ⟨i, hi.symm⟩
    have hcov_V : ∀ u : V, u = v ∨ u = a ∨ u = b ∨ u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i := by
      intro u; by_cases huv : u = v; · exact Or.inl huv
      by_cases huN : u ∈ N
      · rcases hcov_N u huN with rfl | ⟨i, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))
      · have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv,
          fun h => huN ((SimpleGraph.mem_neighborFinset G v u).mpr h)⟩
        rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
        rcases huM with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    -- Reusable independent-set facts for the 9 explicit 3-colorings of C₅ + t₅:
    have hind_025 : ∀ p ∈ ({f 0, f 2, t₅} : Finset V), ∀ q ∈ ({f 0, f 2, t₅} : Finset V), ¬ G.Adj p q := by
      intro p hp q hq hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact (by decide : ¬ c5Adj 0 2) ((hf_adj 0 2).mp hadj)
      · exact nt0 (G.symm.symm _ _ hadj)
      · exact (by decide : ¬ c5Adj 2 0) ((hf_adj 2 0).mp hadj)
      · exact G.loopless.irrefl _ hadj
      · exact nt2 (G.symm.symm _ _ hadj)
      · exact nt0 hadj
      · exact nt2 hadj
      · exact G.loopless.irrefl _ hadj
    have hind_035 : ∀ p ∈ ({f 0, f 3, t₅} : Finset V), ∀ q ∈ ({f 0, f 3, t₅} : Finset V), ¬ G.Adj p q := by
      intro p hp q hq hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact (by decide : ¬ c5Adj 0 3) ((hf_adj 0 3).mp hadj)
      · exact nt0 (G.symm.symm _ _ hadj)
      · exact (by decide : ¬ c5Adj 3 0) ((hf_adj 3 0).mp hadj)
      · exact G.loopless.irrefl _ hadj
      · exact nt3 (G.symm.symm _ _ hadj)
      · exact nt0 hadj
      · exact nt3 hadj
      · exact G.loopless.irrefl _ hadj
    have hind_pair : ∀ i j : Fin 5, ¬ c5Adj i j → ∀ p ∈ ({f i, f j} : Finset V), ∀ q ∈ ({f i, f j} : Finset V), ¬ G.Adj p q := by
      intro i j hij p hp q hq hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hij ((hf_adj i j).mp hadj)
      · exact hij ((hf_adj i j).mp (G.symm.symm _ _ hadj))
      · exact G.loopless.irrefl _ hadj
    have hind_sing : ∀ w : V, ∀ p ∈ ({w} : Finset V), ∀ q ∈ ({w} : Finset V), ¬ G.Adj p q := by
      intro w p hp q hq hadj; simp only [Finset.mem_singleton] at hp hq; subst hp; subst hq; exact G.loopless.irrefl _ hadj
    have hind_25 : ∀ p ∈ ({f 2, t₅} : Finset V), ∀ q ∈ ({f 2, t₅} : Finset V), ¬ G.Adj p q :=
      fun p hp q hq => hind_025 p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)
    have hind_35 : ∀ p ∈ ({f 3, t₅} : Finset V), ∀ q ∈ ({f 3, t₅} : Finset V), ¬ G.Adj p q :=
      fun p hp q hq => hind_035 p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)
    -- Clean 30-line symmetry-reduced core lemma: given any permutation (x, y, z) of {a, b, c}
    -- where x misses f 1, y misses f 4, and NONE of {x, y, z} misses both f 1 and f 4:
    have hcore_c5 : ∀ x y z : V, x ∈ M → y ∈ M → z ∈ M →
        G.Adj x y → G.Adj x z → G.Adj y z →
        (∀ u : V, u = v ∨ u = x ∨ u = y ∨ u = z ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) →
        ¬ G.Adj x (f 1) → G.Adj x (f 4) → ¬ G.Adj y (f 4) → G.Adj y (f 1) →
        ¬ (¬ G.Adj z (f 1) ∧ ¬ G.Adj z (f 4)) →
        Nonempty (G.Coloring (Fin 4)) := by
      intro x y z hxM' hyM' hzM' exy exz eyz hcov' nx1 ex4 ny4 ey1 hzn14
      have hvx : ¬ G.Adj v x := (Finset.mem_filter.mp hxM').2.2
      have hvy : ¬ G.Adj v y := (Finset.mem_filter.mp hyM').2.2
      have hvz : ¬ G.Adj v z := (Finset.mem_filter.mp hzM').2.2
      -- Helper to lift hcov' to any partition of {f 0..4, t₅} into P₀, P₁, P₂:
      have mk4 : ∀ (p₁ p₂ p₃ : V) (P₀ P₁ P₂ : Finset V),
          ¬ G.Adj v p₃ →
          (∀ u : V, u = v ∨ u = p₁ ∨ u = p₂ ∨ u = p₃ ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) →
          (t₅ ∈ P₀ ∨ t₅ ∈ P₁ ∨ t₅ ∈ P₂) →
          (∀ i : Fin 5, f i ∈ P₀ ∨ f i ∈ P₁ ∨ f i ∈ P₂) →
          (∀ p ∈ P₀, ∀ q ∈ P₀, ¬ G.Adj p q) →
          (∀ p ∈ P₁, ∀ q ∈ P₁, ¬ G.Adj p q) →
          (∀ p ∈ P₂, ∀ q ∈ P₂, ¬ G.Adj p q) →
          (∀ p ∈ P₀, ¬ G.Adj p₁ p) → (∀ p ∈ P₁, ¬ G.Adj p₂ p) →
          Nonempty (G.Coloring (Fin 4)) := by
        intro p₁ p₂ p₃ P₀ P₁ P₂ hvp3 hc ht5m hfm hP0 hP1 hP2 hp1 hp2
        apply four_col_of_3part_and_miss (v := v) (x := p₁) (y := p₂) (z := p₃) hvp3 _ hP0 hP1 hP2 hp1 hp2
        intro u
        rcases hc u with rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rcases ht5m with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · rcases hfm i with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have hcov_yxz := cov6_perm_yxz hcov'
      have hcov_xzy := cov6_perm_xzy hcov'
      have hcov_yzx := cov6_perm_yzx hcov'
      have hcov_zxy := cov6_perm_zxy hcov'
      have hcov_zyx := cov6_perm_zyx hcov'
      -- Step 1: If y misses f 2 => ({x, f 1}, {y, f 2, f 4}, {f 0, f 3, t₅})!
      by_cases ey2 : G.Adj y (f 2)
      swap
      · exact mk4 x y z {f 1} {f 2, f 4} {f 0, f 3, t₅} hvz hcov' (by simp)
          (fun i => by fin_cases i <;> simp) (hind_sing _) (hind_pair 2 4 (by decide)) hind_035
          (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ nx1)
          (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
      -- Step 2: If x misses f 3 => ({y, f 4}, {x, f 1, f 3}, {f 0, f 2, t₅})!
      by_cases ex3 : G.Adj x (f 3)
      swap
      · exact mk4 y x z {f 4} {f 1, f 3} {f 0, f 2, t₅} hvz hcov_yxz (by simp)
          (fun i => by fin_cases i <;> simp) (hind_sing _) (hind_pair 1 3 (by decide)) hind_025
          (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ ny4)
          (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
      -- Now x hits {f 3, f 4} and y hits {f 1, f 2}!
      -- Step 3: Check z on {f 1, f 4}!
      by_cases ez1 : G.Adj z (f 1)
      swap
      · -- z misses f 1 => z hits f 4 => z misses f 3 (else {x, z, f 3, f 4} is K₄!) => ({y, f 4}, {z, f 1, f 3}, {f 0, f 2, t₅})!
        have ez4 : G.Adj z (f 4) := by by_contra h; exact hzn14 ⟨ez1, h⟩
        have nz3 : ¬ G.Adj z (f 3) := fun h => hnoK4 (hasClique4_of_quad exz ex3 ex4 h ez4 ((hf_adj 3 4).mpr (by decide)))
        exact mk4 y z x {f 4} {f 1, f 3} {f 0, f 2, t₅} hvx hcov_yzx (by simp)
          (fun i => by fin_cases i <;> simp) (hind_sing _) (hind_pair 1 3 (by decide)) hind_025
          (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ ny4)
          (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
      by_cases ez4 : G.Adj z (f 4)
      swap
      · -- z misses f 4, hits f 1 => z misses f 2 (else {y, z, f 1, f 2} is K₄!) => ({x, f 1}, {z, f 2, f 4}, {f 0, f 3, t₅})!
        have nz2 : ¬ G.Adj z (f 2) := fun h => hnoK4 (hasClique4_of_quad eyz ey1 ey2 ez1 h ((hf_adj 1 2).mpr (by decide)))
        exact mk4 x z y {f 1} {f 2, f 4} {f 0, f 3, t₅} hvy hcov_xzy (by simp)
          (fun i => by fin_cases i <;> simp) (hind_sing _) (hind_pair 2 4 (by decide)) hind_035
          (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ nx1)
          (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
      -- Now z hits BOTH f 1 and f 4 => z misses BOTH f 2 and f 3!
      have nz2 : ¬ G.Adj z (f 2) := fun h => hnoK4 (hasClique4_of_quad eyz ey1 ey2 ez1 h ((hf_adj 1 2).mpr (by decide)))
      have nz3 : ¬ G.Adj z (f 3) := fun h => hnoK4 (hasClique4_of_quad exz ex3 ex4 h ez4 ((hf_adj 3 4).mpr (by decide)))
      -- Helper for the symmetric final 12 lines once x misses f 2 (with x hitting f 3, f 4, y missing f 4, z hitting f 1, f 4, missing f 2, f 3):
      have hfinal_side : ∀ (x' y' : V) (i0 i1 i2 i3 i4 : Fin 5),
          x' ∈ M → y' ∈ M → G.Adj x' y' → G.Adj x' z → G.Adj y' z →
          (∀ u : V, u = v ∨ u = x' ∨ u = y' ∨ u = z ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) →
          ¬ G.Adj v x' → ¬ G.Adj v y' →
          i0 = 0 → (i1 = 1 ∧ i2 = 2 ∧ i3 = 3 ∧ i4 = 4 ∨ i1 = 4 ∧ i2 = 3 ∧ i3 = 2 ∧ i4 = 1) →
          ¬ G.Adj x' (f i2) → G.Adj x' (f i4) → ¬ G.Adj y' (f i4) →
          G.Adj z (f i4) → ¬ G.Adj z (f i2) → ¬ G.Adj z (f i3) →
          Nonempty (G.Coloring (Fin 4)) := by
        intro x' y' i0 i1 i2 i3 i4 hx' hy' ex'y' ex'z ey'z hcov'' hvx' hvy' hi0 hsym nx'2 ex'4 ny'4 ez4' nz2' nz3'
        subst hi0
        have he04 : G.Adj (f 0) (f i4) := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact (hf_adj _ _).mpr (by decide)
        have hnot_both0 : ¬ (G.Adj x' (f 0) ∧ G.Adj z (f 0)) := fun ⟨h1, h2⟩ =>
          hnoK4 (hasClique4_of_quad ex'z h1 ex'4 h2 ez4' he04)
        have hc_x'zy' := cov6_perm_xzy hcov''
        have hc_zy'x' := cov6_perm_zyx hcov''
        have hc_x'y'z := hcov''
        have hc_zx'y' := cov6_perm_zxy hcov''
        have hind_0i2 : ∀ p ∈ ({f 0, f i2} : Finset V), ∀ q ∈ ({f 0, f i2} : Finset V), ¬ G.Adj p q := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact hind_pair _ _ (by decide)
        have hind_0i3 : ∀ p ∈ ({f 0, f i3} : Finset V), ∀ q ∈ ({f 0, f i3} : Finset V), ¬ G.Adj p q := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact hind_pair _ _ (by decide)
        have hind_i1i4 : ∀ p ∈ ({f i1, f i4} : Finset V), ∀ q ∈ ({f i1, f i4} : Finset V), ¬ G.Adj p q := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact hind_pair _ _ (by decide)
        have hind_i1i3 : ∀ p ∈ ({f i1, f i3} : Finset V), ∀ q ∈ ({f i1, f i3} : Finset V), ¬ G.Adj p q := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact hind_pair _ _ (by decide)
        have hind_i2t5 : ∀ p ∈ ({f i2, t₅} : Finset V), ∀ q ∈ ({f i2, t₅} : Finset V), ¬ G.Adj p q := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hind_25; exact hind_35
        have hind_i3t5 : ∀ p ∈ ({f i3, t₅} : Finset V), ∀ q ∈ ({f i3, t₅} : Finset V), ¬ G.Adj p q := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hind_35; exact hind_25
        have hind_0i2t5 : ∀ p ∈ ({f 0, f i2, t₅} : Finset V), ∀ q ∈ ({f 0, f i2, t₅} : Finset V), ¬ G.Adj p q := by
          rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hind_025; exact hind_035
        have hfm_1 : ∀ i : Fin 5, f i ∈ ({f 0, f i2} : Finset V) ∨ f i ∈ ({f i3, t₅} : Finset V) ∨ f i ∈ ({f i1, f i4} : Finset V) := by
          intro i; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> (fin_cases i <;> simp)
        have hfm_2 : ∀ i : Fin 5, f i ∈ ({f 0, f i2, t₅} : Finset V) ∨ f i ∈ ({f i4} : Finset V) ∨ f i ∈ ({f i1, f i3} : Finset V) := by
          intro i; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> (fin_cases i <;> simp)
        have hfm_3 : ∀ i : Fin 5, f i ∈ ({f 0, f i3} : Finset V) ∨ f i ∈ ({f i2, t₅} : Finset V) ∨ f i ∈ ({f i1, f i4} : Finset V) := by
          intro i; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> (fin_cases i <;> simp)
        have hfm_4 : ∀ i : Fin 5, f i ∈ ({f 0, f i2} : Finset V) ∨ f i ∈ ({f i4, t₅} : Finset V) ∨ f i ∈ ({f i1, f i3} : Finset V) := by
          intro i; rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> (fin_cases i <;> simp)
        by_cases ezt5 : G.Adj z t₅
        swap
        · -- Case 8a: z ≁ t₅!
          by_cases ex'0 : G.Adj x' (f 0)
          · have nz0 : ¬ G.Adj z (f 0) := fun h => hnot_both0 ⟨ex'0, h⟩
            exact mk4 z y' x' {f 0, f i2, t₅} {f i4} {f i1, f i3} hvx' hc_zy'x' (by simp) hfm_2
              hind_0i2t5 (hind_sing _) hind_i1i3
              (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
              (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ ny'4)
          · exact mk4 x' z y' {f 0, f i2} {f i3, t₅} {f i1, f i4} hvy' hc_x'zy' (by simp) hfm_1
              hind_0i2 hind_i3t5 hind_i1i4
              (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
              (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
        -- Case 8b: z ~ t₅!
        by_cases ex't5 : G.Adj x' t₅
        swap
        · -- x' ≁ t₅!
          by_cases ex'0 : G.Adj x' (f 0)
          · have nz0 : ¬ G.Adj z (f 0) := fun h => hnot_both0 ⟨ex'0, h⟩
            exact mk4 z x' y' {f 0, f i3} {f i2, t₅} {f i1, f i4} hvy' hc_zx'y' (by simp) hfm_3
              hind_0i3 hind_i2t5 hind_i1i4
              (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
              (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
          · exact mk4 x' y' z {f 0, f i2, t₅} {f i4} {f i1, f i3} hvz hc_x'y'z (by simp) hfm_2
              hind_0i2t5 (hind_sing _) hind_i1i3
              (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
              (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ ny'4)
        -- Both x' ~ t₅ and z ~ t₅ => f i4 ≁ t₅ (else {x', z, f i4, t₅} is K₄!) AND y' ≁ t₅ (else {x', y', z, t₅} is K₄!)!
        have n4t5 : ¬ G.Adj (f i4) t₅ := fun h => hnoK4 (hasClique4_of_quad ex'z ex'4 ex't5 ez4' ezt5 h)
        have ny't5 : ¬ G.Adj y' t₅ := fun h => hnoK4 (hasClique4_of_quad ex'y' ex'z ex't5 ey'z h ezt5)
        have hind_i4t5 : ∀ p ∈ ({f i4, t₅} : Finset V), ∀ q ∈ ({f i4, t₅} : Finset V), ¬ G.Adj p q := by
          intro p hp q hq hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact n4t5 hadj
          · exact n4t5 (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
        by_cases ex'0 : G.Adj x' (f 0)
        · have nz0 : ¬ G.Adj z (f 0) := fun h => hnot_both0 ⟨ex'0, h⟩
          exact mk4 z y' x' {f 0, f i2} {f i4, t₅} {f i1, f i3} hvx' hc_zy'x' (by simp) hfm_4
            hind_0i2 hind_i4t5 hind_i1i3
            (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
            (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
        · exact mk4 x' y' z {f 0, f i2} {f i4, t₅} {f i1, f i3} hvz hc_x'y'z (by simp) hfm_4
            hind_0i2 hind_i4t5 hind_i1i3
            (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
            (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
      -- Finally: x ≁ f 2 OR y ≁ f 3 (else {x, y, f 2, f 3} is K₄!)!
      by_cases ex2 : G.Adj x (f 2)
      · have ny3 : ¬ G.Adj y (f 3) := fun h =>
          hnoK4 (hasClique4_of_quad exy ex2 ex3 ey2 h ((hf_adj 2 3).mpr (by decide)))
        exact hfinal_side y x 0 4 3 2 1 hyM' hxM' (G.symm.symm _ _ exy) eyz exz hcov_yxz hvy hvx
          rfl (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ny3 ey1 nx1 ez1 nz3 nz2
      · exact hfinal_side x y 0 1 2 3 4 hxM' hyM' exy exz eyz hcov' hvx hvy
          rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ex2 ex4 ny4 ez4 nz2 nz3
    -- Dispatch to hcore_c5: first kill any vertex in {a, b, c} missing BOTH f 1 and f 4!
    have hno_miss14 : ∀ x y z : V, x ∈ M → y ∈ M → z ∈ M →
        G.Adj y z → ¬ G.Adj x (f 1) → ¬ G.Adj x (f 4) →
        (∀ u : V, u = v ∨ u = x ∨ u = y ∨ u = z ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i) →
        Nonempty (G.Coloring (Fin 4)) := by
      intro x y z _ hyM' hzM' eyz nx1 nx4 hcov'
      have hvy : ¬ G.Adj v y := (Finset.mem_filter.mp hyM').2.2
      have hvz : ¬ G.Adj v z := (Finset.mem_filter.mp hzM').2.2
      -- One of {y, z} misses f 2 OR f 3 (else {y, z, f 2, f 3} is K₄!)!
      have hcov_xzy := cov6_perm_xzy hcov'
      have hnot_all : ¬ (G.Adj y (f 2) ∧ G.Adj y (f 3) ∧ G.Adj z (f 2) ∧ G.Adj z (f 3)) :=
        fun ⟨h1, h2, h3, h4⟩ => hnoK4 (hasClique4_of_quad eyz h1 h2 h3 h4 ((hf_adj 2 3).mpr (by decide)))
      by_cases hy2 : G.Adj y (f 2)
      swap
      · apply four_col_of_3part_and_miss (v := v) (x := x) (y := y) (z := z) hvz _
          (hind_pair 1 4 (by decide)) (hind_sing _) hind_035
          (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
          (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ hy2)
        intro u; rcases hcov' u with rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
        · fin_cases i
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
      by_cases hy3 : G.Adj y (f 3)
      swap
      · apply four_col_of_3part_and_miss (v := v) (x := x) (y := y) (z := z) hvz _
          (hind_pair 1 4 (by decide)) (hind_sing _) hind_025
          (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
          (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ hy3)
        intro u; rcases hcov' u with rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
        · fin_cases i
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
      by_cases hz2 : G.Adj z (f 2)
      swap
      · apply four_col_of_3part_and_miss (v := v) (x := x) (y := z) (z := y) hvy _
          (hind_pair 1 4 (by decide)) (hind_sing _) hind_035
          (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
          (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ hz2)
        intro u; rcases hcov_xzy u with rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
        · fin_cases i
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
      have hz3 : ¬ G.Adj z (f 3) := fun h => hnot_all ⟨hy2, hy3, hz2, h⟩
      apply four_col_of_3part_and_miss (v := v) (x := x) (y := z) (z := y) hvy _
        (hind_pair 1 4 (by decide)) (hind_sing _) hind_025
        (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
        (by intro p hp; rw [Finset.mem_singleton] at hp; exact hp ▸ hz3)
      intro u; rcases hcov_xzy u with rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
      · fin_cases i
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
    have hc_bac := cov6_perm_yxz hcov_V
    have hc_cab := cov6_perm_zxy hcov_V
    have hc_acb := cov6_perm_xzy hcov_V
    have hc_bca := cov6_perm_yzx hcov_V
    have hc_cba := cov6_perm_zyx hcov_V
    by_cases ha14 : ¬ G.Adj a (f 1) ∧ ¬ G.Adj a (f 4)
    · exact hno_miss14 a b c haM hbM hcM ebc ha14.1 ha14.2 hcov_V
    by_cases hb14 : ¬ G.Adj b (f 1) ∧ ¬ G.Adj b (f 4)
    · exact hno_miss14 b a c hbM haM hcM eac hb14.1 hb14.2 hc_bac
    by_cases hc14 : ¬ G.Adj c (f 1) ∧ ¬ G.Adj c (f 4)
    · exact hno_miss14 c a b hcM haM hbM eab hc14.1 hc14.2 hc_cab
    -- Someone misses f 1 and someone misses f 4 (since {a,b,c} is K₃ and G is K₄-free)!
    have hmiss1 : ¬ G.Adj a (f 1) ∨ ¬ G.Adj b (f 1) ∨ ¬ G.Adj c (f 1) := by
      by_contra h; push Not at h; exact hnoK4 (hasClique4_of_quad eab eac h.1 ebc h.2.1 h.2.2)
    have hmiss4 : ¬ G.Adj a (f 4) ∨ ¬ G.Adj b (f 4) ∨ ¬ G.Adj c (f 4) := by
      by_contra h; push Not at h; exact hnoK4 (hasClique4_of_quad eab eac h.1 ebc h.2.1 h.2.2)
    rcases hmiss1 with na1 | nb1 | nc1 <;> rcases hmiss4 with na4 | nb4 | nc4
    · exact absurd ⟨na1, na4⟩ ha14
    · exact hcore_c5 a b c haM hbM hcM eab eac ebc hcov_V na1 (by_contra fun h => ha14 ⟨na1, h⟩) nb4 (by_contra fun h => hb14 ⟨h, nb4⟩) hc14
    · exact hcore_c5 a c b haM hcM hbM eac eab (G.symm.symm _ _ ebc) hc_acb na1 (by_contra fun h => ha14 ⟨na1, h⟩) nc4 (by_contra fun h => hc14 ⟨h, nc4⟩) hb14
    · exact hcore_c5 b a c hbM haM hcM (G.symm.symm _ _ eab) ebc eac hc_bac nb1 (by_contra fun h => hb14 ⟨nb1, h⟩) na4 (by_contra fun h => ha14 ⟨h, na4⟩) hc14
    · exact absurd ⟨nb1, nb4⟩ hb14
    · exact hcore_c5 b c a hbM hcM haM ebc (G.symm.symm _ _ eab) (G.symm.symm _ _ eac) hc_bca nb1 (by_contra fun h => hb14 ⟨nb1, h⟩) nc4 (by_contra fun h => hc14 ⟨h, nc4⟩) ha14
    · exact hcore_c5 c a b hcM haM hbM (G.symm.symm _ _ eac) (G.symm.symm _ _ ebc) eab hc_cab nc1 (by_contra fun h => hc14 ⟨nc1, h⟩) na4 (by_contra fun h => ha14 ⟨h, na4⟩) hb14
    · exact hcore_c5 c b a hcM hbM haM (G.symm.symm _ _ ebc) (G.symm.symm _ _ eac) (G.symm.symm _ _ eab) hc_cba nc1 (by_contra fun h => hc14 ⟨nc1, h⟩) nb4 (by_contra fun h => hb14 ⟨h, nb4⟩) ha14
    · exact absurd ⟨nc1, nc4⟩ hc14


end TihanyDeg6

#print axioms TihanyDeg6.k4_free_10_deg_6

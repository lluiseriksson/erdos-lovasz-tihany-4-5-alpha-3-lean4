import TihanyDeg78
import TihanyDeg6
import TihanySeventeen

namespace TihanySixteen

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyNineAndFifteen
open TihanyJoinSplit TihanySmall TihanyThirteen TihanyTen TihanySeventeen TihanyDeg78 TihanyDeg6
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma finset4_perm_xzy {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {a, c, b, d} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma finset4_perm_yxz {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, a, c, d} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma finset4_perm_yzx {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, c, a, d} :=
  (finset4_perm_yxz a b c d).trans (finset4_perm_xzy b a c d)

private lemma finset4_perm_zxy {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {c, a, b, d} :=
  (finset4_perm_xzy a b c d).trans (finset4_perm_yxz a c b d)

private lemma finset4_swap_pairs {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {c, d, a, b} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma finset_pair_union_pair {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b} : Finset α) ∪ {c, d} = {a, b, c, d} := by
  ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-! ### Degree Case `Δ = 5` on `10` Vertices (`maxdeg ≤ 5`) -/

/-- Helper (`C₅ + I₂` with degree sum `≤ 5`): if `N = C₅` (`f : Fin 5 → V`), `p, q ∉ N` with
`p ≠ q`, `¬ G.Adj p q`, `deg_N(p) ≤ 4`, `deg_N(q) ≤ 4`, and `deg_N(p) + deg_N(q) ≤ 5`,
then `N ∪ {p, q}` is `3`-colorable! -/
private lemma c5_plus_i2_three_col_of_sum_le_5 {G : SimpleGraph V}
    {N : Finset V} {f : Fin 5 → V} (hf_inj : Function.Injective f)
    (hf_mem : ∀ i, f i ∈ N) (hf_cov : ∀ u ∈ N, ∃ i, f i = u)
    (hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j)
    {p q : V} (hpN : p ∉ N) (hqN : q ∉ N) (hpq : p ≠ q) (hnpq : ¬ G.Adj p q)
    (hdp : (G.neighborFinset p ∩ N).card ≤ 4)
    (hdq : (G.neighborFinset q ∩ N).card ≤ 4)
    (hsum : (G.neighborFinset p ∩ N).card + (G.neighborFinset q ∩ N).card ≤ 5) :
    Nonempty ((G.induce ((insert p (insert q N) : Finset V) : Set V)).Coloring (Fin 3)) := by
  let S : Finset V := insert p (insert q N)
  have hcovS : ∀ z : ↥(S : Set V), z.1 = p ∨ z.1 = q ∨ ∃ i : Fin 5, z.1 = f i := by
    intro z; have hz := z.2
    simp only [S, Finset.mem_coe, Finset.mem_insert] at hz
    rcases hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hf_cov z.1 h with ⟨i, hi⟩; exact Or.inr (Or.inr ⟨i, hi.symm⟩)
  have hp_ne_f : ∀ i, p ≠ f i := fun i h => hpN (h ▸ hf_mem i)
  have hq_ne_f : ∀ i, q ≠ f i := fun i h => hqN (h ▸ hf_mem i)
  -- Helper: given an explicit 3-partition of S into independent classes (C0, C1, C2):
  -- Case 1: p and q share a common non-neighbor f i in C₅!
  by_cases hcom : ∃ i : Fin 5, ¬ G.Adj p (f i) ∧ ¬ G.Adj q (f i)
  · rcases hcom with ⟨i, hpi, hqi⟩
    let col : ↥(S : Set V) → Fin 3 := fun z =>
      if z.1 = p ∨ z.1 = q ∨ z.1 = f i then 0
      else if z.1 = f (i + 1) ∨ z.1 = f (i + 3) then 1
      else 2
    have hcol_def : ∀ z, col z =
        if z.1 = p ∨ z.1 = q ∨ z.1 = f i then 0
        else if z.1 = f (i + 1) ∨ z.1 = f (i + 3) then 1
        else 2 := fun _ => rfl
    have h0 : ∀ z, col z = 0 → z.1 = p ∨ z.1 = q ∨ z.1 = f i := by
      intro z hz; by_contra h; rw [hcol_def] at hz; simp only [h, ↓reduceIte] at hz
      by_cases h1 : z.1 = f (i + 1) ∨ z.1 = f (i + 3) <;> simp only [h1, ↓reduceIte] at hz <;> contradiction
    have h1 : ∀ z, col z = 1 → z.1 = f (i + 1) ∨ z.1 = f (i + 3) := by
      intro z hz; by_contra h; rw [hcol_def] at hz
      by_cases h0' : z.1 = p ∨ z.1 = q ∨ z.1 = f i; · simp only [h0', ↓reduceIte] at hz; contradiction
      simp only [h0', h, ↓reduceIte] at hz; contradiction
    have h2 : ∀ z, col z = 2 → z.1 = f (i + 2) ∨ z.1 = f (i + 4) := by
      intro z hz; rw [hcol_def] at hz
      by_cases h0' : z.1 = p ∨ z.1 = q ∨ z.1 = f i; · simp only [h0', ↓reduceIte] at hz; contradiction
      by_cases h1' : z.1 = f (i + 1) ∨ z.1 = f (i + 3); · simp only [h0', h1', ↓reduceIte] at hz; contradiction
      rcases hcovS z with h | h | ⟨j, hj⟩
      · exact absurd (Or.inl h) h0'
      · exact absurd (Or.inr (Or.inl h)) h0'
      · have hj0 : j ≠ i := fun h => h0' (Or.inr (Or.inr (hj.trans (congrArg f h))))
        have hj1 : j ≠ i + 1 := fun h => h1' (Or.inl (hj.trans (congrArg f h)))
        have hj3 : j ≠ i + 3 := fun h => h1' (Or.inr (hj.trans (congrArg f h)))
        have h24 : j = i + 2 ∨ j = i + 4 := c5_rem_24 i j hj0 hj1 hj3
        rcases h24 with rfl | rfl; exact Or.inl hj; exact Or.inr hj
    refine ⟨mkColoring col ?_⟩
    intro x y hadj heq
    change G.Adj x.1 y.1 at hadj
    have hc : ∃ k : Fin 3, col x = k ∧ col y = k := ⟨col x, rfl, heq.symm⟩
    rcases hc with ⟨k, hcx, hcy⟩
    fin_cases k
    · rcases h0 x hcx with hx | hx | hx <;> rcases h0 y hcy with hy | hy | hy <;>
        rw [hx, hy] at hadj
      · exact G.loopless.irrefl _ hadj
      · exact hnpq hadj
      · exact hpi hadj
      · exact hnpq (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
      · exact hqi hadj
      · exact hpi (G.symm.symm _ _ hadj)
      · exact hqi (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
    · rcases h1 x hcx with hx | hx <;> rcases h1 y hcy with hy | hy <;> rw [hx, hy] at hadj
      · exact G.loopless.irrefl _ hadj
      · exact c5_nadj_1_3 i ((hf_adj _ _).mp hadj)
      · exact c5_nadj_3_1 i ((hf_adj _ _).mp hadj)
      · exact G.loopless.irrefl _ hadj
    · rcases h2 x hcx with hx | hx <;> rcases h2 y hcy with hy | hy <;> rw [hx, hy] at hadj
      · exact G.loopless.irrefl _ hadj
      · exact c5_nadj_2_4 i ((hf_adj _ _).mp hadj)
      · exact c5_nadj_4_2 i ((hf_adj _ _).mp hadj)
      · exact G.loopless.irrefl _ hadj
  -- Case 2: NO common non-neighbor => Np ∪ Nq = N and |Np| + |Nq| ≤ 5 = |N| => Np, Nq DISJOINT partition of N!
  push Not at hcom
  let Np : Finset V := G.neighborFinset p ∩ N
  let Nq : Finset V := G.neighborFinset q ∩ N
  have hN5 : N.card = 5 := by
    have himg : (Finset.univ : Finset (Fin 5)).image f = N := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ hf_mem i, fun hu => hf_cov u hu⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hunion : Np ∪ Nq = N := by
    ext u; simp only [Np, Nq, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨_, hu⟩ | ⟨_, hu⟩) <;> exact hu
    · intro hu
      rcases hf_cov u hu with ⟨i, rfl⟩
      by_cases hp : G.Adj p (f i)
      · exact Or.inl ⟨hp, hu⟩
      · exact Or.inr ⟨hcom i hp, hu⟩
  have hNp_le4 : Np.card ≤ 4 := hdp
  have hNq_le4 : Nq.card ≤ 4 := hdq
  have hsum_le5 : Np.card + Nq.card ≤ 5 := hsum
  have hdisj : Disjoint Np Nq := by
    have hcu := Finset.card_union_add_card_inter Np Nq
    rw [hunion, hN5] at hcu
    have h0 : (Np ∩ Nq).card = 0 := by omega
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
  have hsum5 : Np.card + Nq.card = 5 := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hN5] at this; omega
  -- Helper when the smaller side (x, y) has 1 ≤ |Nx| ≤ 2 and Nx ∩ Ny = ∅:
  have hdisj_color : ∀ (x y : V), (x = p ∧ y = q ∨ x = q ∧ y = p) →
      (G.neighborFinset x ∩ N).card ≤ 2 → 1 ≤ (G.neighborFinset x ∩ N).card →
      Disjoint (G.neighborFinset x ∩ N) (G.neighborFinset y ∩ N) →
      Nonempty ((G.induce (S : Set V)).Coloring (Fin 3)) := by
    intro x y hxy hdx2 hdx1 hdj
    have hcov_xy : ∀ z : ↥(S : Set V), z.1 = x ∨ z.1 = y ∨ ∃ i : Fin 5, z.1 = f i := fun z => by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcovS z
      · rcases hcovS z with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
    have hny_of_x : ∀ i : Fin 5, G.Adj x (f i) → ¬ G.Adj y (f i) := fun i hxi hyi =>
      Finset.disjoint_left.mp hdj
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr hxi, hf_mem i⟩)
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y _).mpr hyi, hf_mem i⟩)
    -- Construct coloring from i ∈ Fin 5 with x ~ f i (so y ≁ f i) and a non-adj pair {j1, j2} disjoint from {i} that x misses!
    have hmk_from : ∀ (i j₁ j₂ : Fin 5), G.Adj x (f i) → ¬ G.Adj x (f j₁) → ¬ G.Adj x (f j₂) →
        j₁ ≠ i → j₂ ≠ i → j₁ ≠ j₂ → ¬ c5Adj j₁ j₂ →
        (∀ a b : Fin 5, a ≠ i → a ≠ j₁ → a ≠ j₂ → b ≠ i → b ≠ j₁ → b ≠ j₂ → ¬ c5Adj a b) →
        Nonempty ((G.induce (S : Set V)).Coloring (Fin 3)) := by
      intro i j₁ j₂ hxi hxj1 hxj2 hj1i hj2i hj12 hnj12 hrest_ind
      have hyi : ¬ G.Adj y (f i) := hny_of_x i hxi
      let col : ↥(S : Set V) → Fin 3 := fun z =>
        if z.1 = x ∨ z.1 = f j₁ ∨ z.1 = f j₂ then 0
        else if z.1 = y ∨ z.1 = f i then 1
        else 2
      have hcol_def : ∀ z, col z =
          if z.1 = x ∨ z.1 = f j₁ ∨ z.1 = f j₂ then 0
          else if z.1 = y ∨ z.1 = f i then 1
          else 2 := fun _ => rfl
      have h0 : ∀ z, col z = 0 → z.1 = x ∨ z.1 = f j₁ ∨ z.1 = f j₂ := by
        intro z hz; by_contra h; rw [hcol_def] at hz; simp only [h, ↓reduceIte] at hz
        by_cases h1 : z.1 = y ∨ z.1 = f i <;> simp only [h1, ↓reduceIte] at hz <;> contradiction
      have h1 : ∀ z, col z = 1 → z.1 = y ∨ z.1 = f i := by
        intro z hz; by_contra h; rw [hcol_def] at hz
        by_cases h0' : z.1 = x ∨ z.1 = f j₁ ∨ z.1 = f j₂; · simp only [h0', ↓reduceIte] at hz; contradiction
        simp only [h0', h, ↓reduceIte] at hz; contradiction
      have h2 : ∀ z, col z = 2 → ∃ k : Fin 5, z.1 = f k ∧ k ≠ i ∧ k ≠ j₁ ∧ k ≠ j₂ := by
        intro z hz; rw [hcol_def] at hz
        by_cases h0' : z.1 = x ∨ z.1 = f j₁ ∨ z.1 = f j₂; · simp only [h0', ↓reduceIte] at hz; contradiction
        by_cases h1' : z.1 = y ∨ z.1 = f i; · simp only [h0', h1', ↓reduceIte] at hz; contradiction
        rcases hcov_xy z with h | h | ⟨k, hk⟩
        · exact absurd (Or.inl h) h0'
        · exact absurd (Or.inl h) h1'
        · exact ⟨k, hk, fun h => h1' (Or.inr (hk.trans (congrArg f h))),
            fun h => h0' (Or.inr (Or.inl (hk.trans (congrArg f h)))),
            fun h => h0' (Or.inr (Or.inr (hk.trans (congrArg f h))))⟩
      refine ⟨mkColoring col ?_⟩
      intro u w hadj heq
      change G.Adj u.1 w.1 at hadj
      have hc : ∃ k : Fin 3, col u = k ∧ col w = k := ⟨col u, rfl, heq.symm⟩
      rcases hc with ⟨k, hcu, hcw⟩
      fin_cases k
      · rcases h0 u hcu with hu | hu | hu <;> rcases h0 w hcw with hw | hw | hw <;> rw [hu, hw] at hadj
        · exact G.loopless.irrefl _ hadj
        · exact hxj1 hadj
        · exact hxj2 hadj
        · exact hxj1 (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
        · exact hnj12 ((hf_adj j₁ j₂).mp hadj)
        · exact hxj2 (G.symm.symm _ _ hadj)
        · exact hnj12 ((hf_adj j₁ j₂).mp (G.symm.symm _ _ hadj))
        · exact G.loopless.irrefl _ hadj
      · rcases h1 u hcu with hu | hu <;> rcases h1 w hcw with hw | hw <;> rw [hu, hw] at hadj
        · exact G.loopless.irrefl _ hadj
        · exact hyi hadj
        · exact hyi (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
      · rcases h2 u hcu with ⟨a, ha, ha1, ha2, ha3⟩
        rcases h2 w hcw with ⟨b, hb, hb1, hb2, hb3⟩
        rw [ha, hb] at hadj
        exact hrest_ind a b ha1 ha2 ha3 hb1 hb2 hb3 ((hf_adj a b).mp hadj)
    -- Now pick the 1 or 2 elements of Nx = G.neighborFinset x ∩ N!
    rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ N).card) with ⟨u, hu⟩
    rcases hf_cov u (Finset.mem_inter.mp hu).2 with ⟨i, rfl⟩
    have hxi : G.Adj x (f i) := (SimpleGraph.mem_neighborFinset G x _).mp (Finset.mem_inter.mp hu).1
    by_cases hcard1 : (G.neighborFinset x ∩ N).card = 1
    · have huniq : ∀ j : Fin 5, G.Adj x (f j) → j = i := by
        intro j hxj
        have hj : f j ∈ G.neighborFinset x ∩ N :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr hxj, hf_mem j⟩
        have hsub : ({f i} : Finset V) = G.neighborFinset x ∩ N :=
          Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu) (by rw [hcard1, Finset.card_singleton])
        rw [← hsub, Finset.mem_singleton] at hj
        exact hf_inj hj
      have hne := c5_add_ne_self i
      exact hmk_from i (i + 1) (i + 3) hxi (fun h => hne.1 (huniq _ h))
        (fun h => hne.2.2.1 (huniq _ h))
        hne.1 hne.2.2.1 hne.2.2.2.2.2.1 (c5_nadj_1_3 i)
        (fun a b ha1 ha2 ha3 hb1 hb2 hb3 => c5_rem_of_i_i1_i3 i a b ha1 ha2 ha3 hb1 hb2 hb3)
    · have hcard2 : (G.neighborFinset x ∩ N).card = 2 := by omega
      rcases Finset.card_eq_two.mp hcard2 with ⟨u₁, u₂, hu12, hNeq⟩
      rcases hf_cov u₁ (Finset.mem_inter.mp (by rw [hNeq]; simp)).2 with ⟨i₁, hi1⟩
      rcases hf_cov u₂ (Finset.mem_inter.mp (by rw [hNeq]; simp)).2 with ⟨i₂, hi2⟩
      have hne12 : i₁ ≠ i₂ := fun h => hu12 (hi1.symm.trans (by rw [h, hi2]))
      have hxi1 : G.Adj x (f i₁) := (SimpleGraph.mem_neighborFinset G x _).mp
        (Finset.mem_inter.mp (by rw [hNeq, ← hi1]; simp)).1
      have hxi2 : G.Adj x (f i₂) := (SimpleGraph.mem_neighborFinset G x _).mp
        (Finset.mem_inter.mp (by rw [hNeq, ← hi2]; simp)).1
      have hnot_other : ∀ j : Fin 5, j ≠ i₁ → j ≠ i₂ → ¬ G.Adj x (f j) := by
        intro j hj1 hj2 hxj
        have hj : f j ∈ G.neighborFinset x ∩ N :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr hxj, hf_mem j⟩
        rw [hNeq, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h
        · exact hj1 (hf_inj (h.trans hi1.symm))
        · exact hj2 (hf_inj (h.trans hi2.symm))
      -- Pure Fin 5 theorem: for any distinct i₁, i₂ ∈ Fin 5, one of them (say i₀) leaves a non-adjacent pair
      -- {j₁, j₂} disjoint from {i₁, i₂} such that the remaining 2 vertices of Fin 5 \ {i₀, j₁, j₂} are non-adjacent!
      rcases c5_pick_i0_pair i₁ i₂ hne12 with ⟨i₀, j₁, j₂, hi0, hj1a, hj1b, hj2a, hj2b, hj10, hj20, hj12, hnj, hrest⟩
      exact hmk_from i₀ j₁ j₂ (by rcases hi0 with rfl | rfl; exact hxi1; exact hxi2)
        (hnot_other j₁ hj1a hj1b) (hnot_other j₂ hj2a hj2b) hj10 hj20 hj12 hnj hrest
  have hNp_eq : (G.neighborFinset p ∩ N).card = Np.card := rfl
  have hNq_eq : (G.neighborFinset q ∩ N).card = Nq.card := rfl
  by_cases hp2 : Np.card ≤ 2
  · exact hdisj_color p q (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) hdisj
  · exact hdisj_color q p (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) hdisj.symm

/-- Helper (`C₅ + edge` when `x` misses a non-adjacent pair of `C₅`):
if `N = C₅` (`f : Fin 5 → V`), `x ~ y` outside `N`, `¬ HasClique G 4`, `deg_N(y) ≤ 3`, and
`∃ i : Fin 5, ¬ G.Adj x (f i) ∧ ¬ G.Adj x (f (i + 2))`, then `N ∪ {x, y}` is `3`-colorable! -/
private lemma c5_plus_edge_three_col_of_miss_nonadj {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4)
    {N : Finset V} {f : Fin 5 → V} (hf_inj : Function.Injective f)
    (hf_mem : ∀ i, f i ∈ N) (hf_cov : ∀ u ∈ N, ∃ i, f i = u)
    (hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j)
    {x y : V} (_hxN : x ∉ N) (_hyN : y ∉ N) (exy : G.Adj x y)
    (hdy : (G.neighborFinset y ∩ N).card ≤ 3)
    {i : Fin 5} (hxi : ¬ G.Adj x (f i)) (hxi2 : ¬ G.Adj x (f (i + 2))) :
    Nonempty ((G.induce ((insert x (insert y N) : Finset V) : Set V)).Coloring (Fin 3)) := by
  let S : Finset V := insert x (insert y N)
  have hcovS : ∀ z : ↥(S : Set V), z.1 = x ∨ z.1 = y ∨ ∃ j : Fin 5, z.1 = f j := by
    intro z; have hz := z.2
    simp only [S, Finset.mem_coe, Finset.mem_insert] at hz
    rcases hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hf_cov z.1 h with ⟨j, hj⟩; exact Or.inr (Or.inr ⟨j, hj.symm⟩)
  -- Helper: if x misses {f a, f (a+2)} AND y misses f b with b ∈ {a+3, a+4}, then S is 3-colorable!
  have htry : ∀ a b : Fin 5, ¬ G.Adj x (f a) → ¬ G.Adj x (f (a + 2)) →
      (b = a + 3 ∨ b = a + 4) → ¬ G.Adj y (f b) →
      Nonempty ((G.induce (S : Set V)).Coloring (Fin 3)) := by
    intro a b hxa hxa2 hb hyb
    let col : ↥(S : Set V) → Fin 3 := fun z =>
      if z.1 = x ∨ z.1 = f a ∨ z.1 = f (a + 2) then 0
      else if z.1 = y ∨ z.1 = f b then 1
      else 2
    have hcol_def : ∀ z, col z =
        if z.1 = x ∨ z.1 = f a ∨ z.1 = f (a + 2) then 0
        else if z.1 = y ∨ z.1 = f b then 1
        else 2 := fun _ => rfl
    have h0 : ∀ z, col z = 0 → z.1 = x ∨ z.1 = f a ∨ z.1 = f (a + 2) := by
      intro z hz; by_contra h; rw [hcol_def] at hz; simp only [h, ↓reduceIte] at hz
      by_cases h1 : z.1 = y ∨ z.1 = f b <;> simp only [h1, ↓reduceIte] at hz <;> contradiction
    have h1 : ∀ z, col z = 1 → z.1 = y ∨ z.1 = f b := by
      intro z hz; by_contra h; rw [hcol_def] at hz
      by_cases h0' : z.1 = x ∨ z.1 = f a ∨ z.1 = f (a + 2); · simp only [h0', ↓reduceIte] at hz; contradiction
      simp only [h0', h, ↓reduceIte] at hz; contradiction
    have h2 : ∀ z, col z = 2 → ∃ k : Fin 5, z.1 = f k ∧ k ≠ a ∧ k ≠ a + 2 ∧ k ≠ b := by
      intro z hz; rw [hcol_def] at hz
      by_cases h0' : z.1 = x ∨ z.1 = f a ∨ z.1 = f (a + 2); · simp only [h0', ↓reduceIte] at hz; contradiction
      by_cases h1' : z.1 = y ∨ z.1 = f b; · simp only [h0', h1', ↓reduceIte] at hz; contradiction
      rcases hcovS z with h | h | ⟨k, hk⟩
      · exact absurd (Or.inl h) h0'
      · exact absurd (Or.inl h) h1'
      · exact ⟨k, hk, fun h => h0' (Or.inr (Or.inl (hk.trans (congrArg f h)))),
          fun h => h0' (Or.inr (Or.inr (hk.trans (congrArg f h)))),
          fun h => h1' (Or.inr (hk.trans (congrArg f h)))⟩
    have hrest_ind : ∀ p q : Fin 5, p ≠ a → p ≠ a + 2 → p ≠ b → q ≠ a → q ≠ a + 2 → q ≠ b → ¬ c5Adj p q :=
      fun p q hp1 hp2 hp3 hq1 hq2 hq3 => c5_rem_of_a_a2_b a b p q hb hp1 hp2 hp3 hq1 hq2 hq3
    refine ⟨mkColoring col ?_⟩
    intro u w hadj heq
    change G.Adj u.1 w.1 at hadj
    have hc : ∃ k : Fin 3, col u = k ∧ col w = k := ⟨col u, rfl, heq.symm⟩
    rcases hc with ⟨k, hcu, hcw⟩
    fin_cases k
    · rcases h0 u hcu with hu | hu | hu <;> rcases h0 w hcw with hw | hw | hw <;> rw [hu, hw] at hadj
      · exact G.loopless.irrefl _ hadj
      · exact hxa hadj
      · exact hxa2 hadj
      · exact hxa (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
      · exact c5_nadj_add2 a ((hf_adj _ _).mp hadj)
      · exact hxa2 (G.symm.symm _ _ hadj)
      · exact c5_nadj_add2_rev a ((hf_adj _ _).mp hadj)
      · exact G.loopless.irrefl _ hadj
    · rcases h1 u hcu with hu | hu <;> rcases h1 w hcw with hw | hw <;> rw [hu, hw] at hadj
      · exact G.loopless.irrefl _ hadj
      · exact hyb hadj
      · exact hyb (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
    · rcases h2 u hcu with ⟨p, hp, hp1, hp2, hp3⟩
      rcases h2 w hcw with ⟨q, hq, hq1, hq2, hq3⟩
      rw [hp, hq] at hadj
      exact hrest_ind p q hp1 hp2 hp3 hq1 hq2 hq3 ((hf_adj p q).mp hadj)
  by_cases hy3 : G.Adj y (f (i + 3))
  swap; · exact htry i (i + 3) hxi hxi2 (Or.inl rfl) hy3
  by_cases hy4 : G.Adj y (f (i + 4))
  swap; · exact htry i (i + 4) hxi hxi2 (Or.inr rfl) hy4
  -- Now y hits BOTH f (i+3) and f (i+4). By ¬ K₄, x must miss f (i+3) OR f (i+4)!
  have hnot_x34 : ¬ (G.Adj x (f (i + 3)) ∧ G.Adj x (f (i + 4))) := fun ⟨hx3, hx4⟩ =>
    hnoK4 (hasClique4_of_quad exy hx3 hx4 hy3 hy4 ((hf_adj _ _).mpr (c5_adj_3_4 i)))
  -- Helper: y cannot hit 4 distinct indices of C₅ (since deg_N(y) ≤ 3)!
  have hnot_y4 : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj y (f a) → G.Adj y (f b) → G.Adj y (f c) → G.Adj y (f d) → False := by
    intro a b c d hab hac had hbc hbd hcd ha hb hc hd
    have hsub : ({f a, f b, f c, f d} : Finset V) ⊆ G.neighborFinset y ∩ N := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y _).mpr (by assumption), hf_mem _⟩
    have hc4 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hf_inj.ne hab, hf_inj.ne hac, hf_inj.ne had]),
      Finset.card_insert_of_notMem (by simp [hf_inj.ne hbc, hf_inj.ne hbd]),
      Finset.card_insert_of_notMem (by simp [hf_inj.ne hcd]), Finset.card_singleton] at hc4
    omega
  have hne := c5_add_ne_self i
  have har := c5_arith_aux i
  by_cases hx3 : G.Adj x (f (i + 3))
  · have hx4 : ¬ G.Adj x (f (i + 4)) := fun h => hnot_x34 ⟨hx3, h⟩
    -- x misses {f (i+2), f (i+4)}; remaining edge is {f i, f (i+1)}!
    by_cases hy0 : G.Adj y (f i)
    swap
    · exact htry (i + 2) i hxi2 (by rw [har.1]; exact hx4)
        (Or.inl har.2.1) hy0
    by_cases hy1 : G.Adj y (f (i + 1))
    swap
    · exact htry (i + 2) (i + 1) hxi2 (by rw [har.1]; exact hx4)
        (Or.inr har.2.2.1) hy1
    exact absurd (hnot_y4 i (i + 1) (i + 3) (i + 4) hne.1.symm hne.2.2.1.symm
      hne.2.2.2.1.symm hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2
      hy0 hy1 hy3 hy4) id
  · -- x misses {f (i+3), f i} = {f (i+3), f ((i+3)+2)}; remaining edge is {f (i+1), f (i+2)}!
    by_cases hy1 : G.Adj y (f (i + 1))
    swap
    · exact htry (i + 3) (i + 1) hx3 (by rw [har.2.2.2.1]; exact hxi)
        (Or.inl har.2.2.2.2.1) hy1
    by_cases hy2 : G.Adj y (f (i + 2))
    swap
    · exact htry (i + 3) (i + 2) hx3 (by rw [har.2.2.2.1]; exact hxi)
        (Or.inr har.2.2.2.2.2.1) hy2
    exact absurd (hnot_y4 (i + 1) (i + 2) (i + 3) (i + 4) hne.2.2.2.2.1 hne.2.2.2.2.2.1
      hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2
      hy1 hy2 hy3 hy4) id

set_option maxHeartbeats 1600000 in
/-- **Degree `5` case on `10` vertices (`Δ(G) ≤ 5`):**
Let `deg(v) = 5`, `|N(v)| = 5`, `|M(v)| = 4`.
- **Case 1 (`M(v)` is `K₃`-free):**
  - If `N(v)` is `2`-colorable: `M(v)` 2-colors (`|M| = 4`, `K₃`-free) into `{2, 3}` with `v` in `2`, `N` in `{0, 1}`.
  - If `N(v) = C₅`: every `u ∈ C₅` has `deg_M(u) ≤ 5 - 1 - 2 = 2` ⇒ `e(N, M) ≤ 10`, and every `w ∈ M`
    has `deg_M(w) ≥ 1` (else `I₄` with `v`) ⇒ `deg_N(w) ≤ 4`. Any 2-coloring of `M` splits `M` into two
    `I₂`'s `P₁, P₂` (since `α(M) ≤ 2`), one of which has `deg_N`-sum `≤ 5` ⇒ `c5_plus_i2_three_col_of_sum_le_5`!
- **Case 2 (`M(v)` has a `K₃ = {a, b, c}` + `d`):**
  - **Subcase 2a (`d` misses ONLY `c`):** `deg_N(a), deg_N(b) ≤ 2`, Color `3 = {v, c, d}`, and `N ∪ {a, b}` 3-colors
    (both for bipartite `N` and for `C₅` via `c5_plus_edge_three_col_of_miss_nonadj`).
  - **Subcase 2b (`d` misses TWO of `{a, b, c}`, say `d ≁ b, d ≁ c`):** `deg_N(a), deg_N(b), deg_N(c) ≤ 3`;
    at least one of `N ∪ {a, b}` or `N ∪ {a, c}` 3-colors (bipartite: `X_{ab} ∩ X_{ac} = ∅` ⇒ `deg_N(a) ≥ 4`
    contradiction; `C₅`: both Moser spindles force `{b, c, f(i+3), f(i+4)} = K₄`!). -/
private lemma k4_free_10_deg_5 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 10)
    (hmax5 : ∀ u : V, G.degree u ≤ 5) {v : V} (hdeg5 : G.degree v = 5) :
    Nonempty (G.Coloring (Fin 4)) := by
  let N : Finset V := G.neighborFinset v
  let M : Finset V := nonNeighborFinset G v
  have hN5 : N.card = 5 := hdeg5
  have hNM_disj : Disjoint N M := by
    rw [Finset.disjoint_left]; intro x hxN hxM
    exact (Finset.mem_filter.mp hxM).2.2 ((SimpleGraph.mem_neighborFinset G v x).mp hxN)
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
  have hM4 : M.card = 4 := by
    have hc := congrArg Finset.card huniv
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hNM_disj,
      Finset.card_univ, hcard, hN5] at hc; omega
  have hnoK3_N : ¬ HasClique (G.induce (N : Set V)) 3 := by
    rintro ⟨T, hT, hT3⟩
    rcases Finset.card_eq_three.mp hT3 with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    exact hnoK4 (hasClique4_of_quad
      ((SimpleGraph.mem_neighborFinset G v p.1).mp p.2)
      ((SimpleGraph.mem_neighborFinset G v q.1).mp q.2)
      ((SimpleGraph.mem_neighborFinset G v r.1).mp r.2)
      (hT (by simp) (by simp) hpq) (hT (by simp) (by simp) hpr) (hT (by simp) (by simp) hqr))
  have hN_dich := triangle_free_5_two_col_or_c5 (G := G.induce (N : Set V)) hnoK3_N (by rw [card_coe_set', hN5])
  -- Helper: lift a 3-coloring of N ∪ {x, y} to a 4-coloring of G when {v, z, w} is independent and M = {x, y, z, w}:
  have hlift3 : ∀ x y z w : V, M = {x, y, z, w} → x ≠ y → ¬ G.Adj z w →
      Nonempty ((G.induce ((insert x (insert y N) : Finset V) : Set V)).Coloring (Fin 3)) →
      Nonempty (G.Coloring (Fin 4)) := by
    intro x y z w hMeq hxy hnzw h3
    have hzM : z ∈ M := by rw [hMeq]; simp
    have hwM : w ∈ M := by rw [hMeq]; simp
    have hxM : x ∈ M := by rw [hMeq]; simp
    have hyM : y ∈ M := by rw [hMeq]; simp
    have hI : ∀ p ∈ ({v, z, w} : Finset V), ∀ q ∈ ({v, z, w} : Finset V), ¬ G.Adj p q := by
      intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact G.loopless.irrefl _
      · exact (Finset.mem_filter.mp hzM).2.2
      · exact (Finset.mem_filter.mp hwM).2.2
      · exact fun h => (Finset.mem_filter.mp hzM).2.2 (G.symm.symm _ _ h)
      · exact G.loopless.irrefl _
      · exact hnzw
      · exact fun h => (Finset.mem_filter.mp hwM).2.2 (G.symm.symm _ _ h)
      · exact fun h => hnzw (G.symm.symm _ _ h)
      · exact G.loopless.irrefl _
    apply colorable_succ_of_indep_sdiff (I := {v, z, w}) hI
    rcases h3 with ⟨c3⟩
    have hsub : (Finset.univ \ ({v, z, w} : Finset V)) ⊆ insert x (insert y N) := by
      intro u hu
      have hu1 := Finset.mem_sdiff.mp hu
      have hnot : u ≠ v ∧ u ≠ z ∧ u ≠ w := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hu1.2
      have huU : u ∈ insert v (N ∪ M) := by rw [huniv]; exact Finset.mem_univ u
      simp only [Finset.mem_insert, Finset.mem_union] at huU
      rcases huU with rfl | huN | huM
      · exact absurd rfl hnot.1
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huN)
      · rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
        rcases huM with rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact absurd rfl hnot.2.1
        · exact absurd rfl hnot.2.2
    exact ⟨mkColoring (fun u => c3 ⟨u.1, hsub u.2⟩) (fun {u₁ u₂} hadj => c3.valid (v := ⟨u₁.1, hsub u₁.2⟩) (w := ⟨u₂.1, hsub u₂.2⟩) hadj)⟩
  -- Helper: degree of w ∈ M inside N satisfies deg_N(w) + deg_M(w) ≤ 5!
  have hdeg_split : ∀ w ∈ M, (G.neighborFinset w ∩ N).card + (G.neighborFinset w ∩ M).card ≤ 5 := by
    intro w hwM
    have hdj : Disjoint (G.neighborFinset w ∩ N) (G.neighborFinset w ∩ M) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hNM_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hle := Finset.card_le_card (Finset.union_subset
      (Finset.inter_subset_left (s₁ := G.neighborFinset w) (s₂ := N))
      (Finset.inter_subset_left (s₁ := G.neighborFinset w) (s₂ := M)))
    rw [Finset.card_union_of_disjoint hdj] at hle
    exact le_trans hle (hmax5 w)
  -- Split on whether M is K₃-free!
  by_cases hK3M : HasClique (G.induce (M : Set V)) 3
  · -- === CASE 2: M contains a K₃ = {a, b, c} plus a 4th vertex d ===
    rcases hK3M with ⟨T, hT, hT3⟩
    rcases Finset.card_eq_three.mp hT3 with ⟨a', b', c', hab', hac', hbc', rfl⟩
    let a := a'.1; let b := b'.1; let c := c'.1
    have haM : a ∈ M := a'.2; have hbM : b ∈ M := b'.2; have hcM : c ∈ M := c'.2
    have hab : a ≠ b := fun h => hab' (Subtype.ext h)
    have hac : a ≠ c := fun h => hac' (Subtype.ext h)
    have hbc : b ≠ c := fun h => hbc' (Subtype.ext h)
    have eab : G.Adj a b := hT (by simp) (by simp) hab'
    have eac : G.Adj a c := hT (by simp) (by simp) hac'
    have ebc : G.Adj b c := hT (by simp) (by simp) hbc'
    have hMsub : ({a, b, c} : Finset V) ⊆ M := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hSdiff1 : (M \ {a, b, c}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hMsub, hM4,
        Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    rcases Finset.card_eq_one.mp hSdiff1 with ⟨d, hd_eq⟩
    have hd_in : d ∈ M \ {a, b, c} := by rw [hd_eq]; simp
    have hdM : d ∈ M := (Finset.mem_sdiff.mp hd_in).1
    have hd_ne : d ≠ a ∧ d ≠ b ∧ d ≠ c := by
      have := (Finset.mem_sdiff.mp hd_in).2
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using this
    have hM_eq : M = {a, b, c, d} := by
      ext u; constructor
      · intro hu
        by_cases h3 : u ∈ ({a, b, c} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · have : u ∈ M \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hu, h3⟩
          rw [hd_eq, Finset.mem_singleton] at this
          simp [this]
      · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
    -- Helper for Subcase 2a: x, y, z a permutation of {a, b, c} with d ≁ z, d ~ x, d ~ y (so deg_N(x), deg_N(y) ≤ 2)!
    have hsub2a : ∀ x y z : V, M = {x, y, z, d} → x ≠ y → x ≠ z → y ≠ z →
        d ≠ x → d ≠ y → d ≠ z → G.Adj x y → G.Adj x z → G.Adj y z →
        G.Adj d x → G.Adj d y → ¬ G.Adj d z → Nonempty (G.Coloring (Fin 4)) := by
      intro x y z hMeq hxy hxz hyz hdx hdy hdz exy exz eyz edx edy ndz
      have hxM : x ∈ M := by rw [hMeq]; simp
      have hyM : y ∈ M := by rw [hMeq]; simp
      have hzM : z ∈ M := by rw [hMeq]; simp
      have hxN : x ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hxM
      have hyN : y ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hyM
      have hdegMx : 3 ≤ (G.neighborFinset x ∩ M).card := by
        have hsub : ({y, z, d} : Finset V) ⊆ G.neighborFinset x ∩ M := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h <;> rw [h]
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x y).mpr exy, hyM⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr exz, hzM⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x d).mpr (G.symm.symm _ _ edx), hdM⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hyz, hdy.symm]),
          Finset.card_insert_of_notMem (by simp [hdz.symm]), Finset.card_singleton] at hc; exact hc
      have hdegMy : 3 ≤ (G.neighborFinset y ∩ M).card := by
        have hsub : ({x, z, d} : Finset V) ⊆ G.neighborFinset y ∩ M := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h | h <;> rw [h]
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y x).mpr (G.symm.symm _ _ exy), hxM⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr eyz, hzM⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y d).mpr (G.symm.symm _ _ edy), hdM⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hxz, hdx.symm]),
          Finset.card_insert_of_notMem (by simp [hdz.symm]), Finset.card_singleton] at hc; exact hc
      have hdxN : (G.neighborFinset x ∩ N).card ≤ 2 := by have := hdeg_split x hxM; omega
      have hdyN : (G.neighborFinset y ∩ N).card ≤ 2 := by have := hdeg_split y hyM; omega
      apply hlift3 x y z d hMeq hxy (fun h => ndz (G.symm.symm _ _ h))
      rcases hN_dich with hN2 | ⟨f, hf_inj, hf_adj⟩
      · rcases hN2 with ⟨cN⟩
        -- N is 2-colorable!
        by_cases hside0 : ∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 0
        · exact three_col_of_bip_and_common_in_side hxN hyN hxy cN (Or.inl hside0)
        by_cases hside1 : ∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 1
        · exact three_col_of_bip_and_common_in_side hxN hyN hxy cN (Or.inr hside1)
        push Not at hside0 hside1
        rcases hside0 with ⟨u₁, hu1N, hxu1, hyu1, hcu1⟩
        rcases hside1 with ⟨u₀, hu0N, hxu0, hyu0, hcu0⟩
        have hu01 : u₀ ≠ u₁ := fun h => by
          have heq' : cN ⟨u₀, hu0N⟩ = cN ⟨u₁, hu1N⟩ := congrArg cN (Subtype.ext h)
          have hfin2 : ∀ k : Fin 2, k ≠ 1 → k = 0 := by decide
          exact hcu1 (heq'.symm.trans (hfin2 _ hcu0))
        have hnu01 : ¬ G.Adj u₀ u₁ := fun h => hnoK4 (hasClique4_of_quad exy hxu0 hxu1 hyu0 hyu1 h)
        -- Since deg_N(x), deg_N(y) ≤ 2, N(x) ∩ N = {u₀, u₁} = N(y) ∩ N!
        have hx_eq : G.neighborFinset x ∩ N = {u₀, u₁} := by
          apply (Finset.eq_of_subset_of_card_le _ _).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> rw [h]
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₀).mpr hxu0, hu0N⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hxu1, hu1N⟩
          · rw [Finset.card_insert_of_notMem (by simp [hu01]), Finset.card_singleton]; exact hdxN
        have hy_eq : G.neighborFinset y ∩ N = {u₀, u₁} := by
          apply (Finset.eq_of_subset_of_card_le _ _).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> rw [h]
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y u₀).mpr hyu0, hu0N⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y u₁).mpr hyu1, hu1N⟩
          · rw [Finset.card_insert_of_notMem (by simp [hu01]), Finset.card_singleton]; exact hdyN
        -- Color {u₀, u₁} with 2, x with 0, y with 1, and N \ {u₀, u₁} with cN ∈ {0, 1}!
        let col : ↥((insert x (insert y N) : Finset V) : Set V) → Fin 3 := fun z =>
          if z.1 = u₀ ∨ z.1 = u₁ then 2
          else if z.1 = x then 0
          else if z.1 = y then 1
          else if hzN : z.1 ∈ N then if cN ⟨z.1, hzN⟩ = 0 then 0 else 1
          else 2
        have hcol_def : ∀ z, col z =
            if z.1 = u₀ ∨ z.1 = u₁ then 2
            else if z.1 = x then 0
            else if z.1 = y then 1
            else if hzN : z.1 ∈ N then if cN ⟨z.1, hzN⟩ = 0 then 0 else 1
            else 2 := fun _ => rfl
        have hmemN : ∀ z : ↥((insert x (insert y N) : Finset V) : Set V), z.1 ≠ x → z.1 ≠ y → z.1 ∈ N := by
          intro z hzx hzy; have hz := z.2; simp only [Finset.mem_coe, Finset.mem_insert] at hz
          rcases hz with h | h | h; exact absurd h hzx; exact absurd h hzy; exact h
        refine ⟨mkColoring col ?_⟩
        intro p q hadj heq
        change G.Adj p.1 q.1 at hadj
        have h2 : ∀ z, col z = 2 → z.1 = u₀ ∨ z.1 = u₁ := by
          intro z hz; by_contra h; rw [hcol_def] at hz; simp only [h, ↓reduceIte] at hz
          by_cases hzx : z.1 = x; · simp only [hzx, ↓reduceIte] at hz; contradiction
          by_cases hzy : z.1 = y
          · simp only [hzx, ↓reduceIte] at hz; simp only [hzy, ↓reduceIte] at hz; contradiction
          have hzN := hmemN z hzx hzy; simp only [hzx, hzy, hzN, ↓reduceIte, ↓reduceDIte] at hz
          by_cases hc : cN ⟨z.1, hzN⟩ = 0 <;> simp only [hc, ↓reduceIte] at hz <;> contradiction
        have h0 : ∀ z, col z = 0 → z.1 = x ∨ ∃ hz : z.1 ∈ N, z.1 ≠ u₀ ∧ z.1 ≠ u₁ ∧ cN ⟨z.1, hz⟩ = 0 := by
          intro z hz; rw [hcol_def] at hz
          by_cases hu : z.1 = u₀ ∨ z.1 = u₁; · simp only [hu, ↓reduceIte] at hz; contradiction
          by_cases hzx : z.1 = x; · exact Or.inl hzx
          by_cases hzy : z.1 = y
          · simp only [hu, hzx, ↓reduceIte] at hz; simp only [hzy, ↓reduceIte] at hz; contradiction
          have hzN := hmemN z hzx hzy; simp only [hu, hzx, hzy, hzN, ↓reduceIte, ↓reduceDIte] at hz
          by_cases hc : cN ⟨z.1, hzN⟩ = 0
          · exact Or.inr ⟨hzN, fun h => hu (Or.inl h), fun h => hu (Or.inr h), hc⟩
          · simp only [hc, ↓reduceIte] at hz; contradiction
        have h1 : ∀ z, col z = 1 → z.1 = y ∨ ∃ hz : z.1 ∈ N, z.1 ≠ u₀ ∧ z.1 ≠ u₁ ∧ cN ⟨z.1, hz⟩ = 1 := by
          intro z hz; rw [hcol_def] at hz
          by_cases hu : z.1 = u₀ ∨ z.1 = u₁; · simp only [hu, ↓reduceIte] at hz; contradiction
          by_cases hzx : z.1 = x
          · simp only [hu, ↓reduceIte] at hz; simp only [hzx, ↓reduceIte] at hz; contradiction
          by_cases hzy : z.1 = y; · exact Or.inl hzy
          have hzN := hmemN z hzx hzy; simp only [hu, hzx, hzy, hzN, ↓reduceIte, ↓reduceDIte] at hz
          by_cases hc : cN ⟨z.1, hzN⟩ = 0
          · simp only [hc, ↓reduceIte] at hz; contradiction
          · refine Or.inr ⟨hzN, fun h => hu (Or.inl h), fun h => hu (Or.inr h), ?_⟩
            generalize hk : cN ⟨z.1, hzN⟩ = k0 at hc ⊢; fin_cases k0; exact absurd rfl hc; rfl
        have hnx_other : ∀ u ∈ N, u ≠ u₀ → u ≠ u₁ → ¬ G.Adj x u := fun u huN h0' h1' hadj' => by
          have : u ∈ G.neighborFinset x ∩ N := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u).mpr hadj', huN⟩
          rw [hx_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl; exact h0' rfl; exact h1' rfl
        have hny_other : ∀ u ∈ N, u ≠ u₀ → u ≠ u₁ → ¬ G.Adj y u := fun u huN h0' h1' hadj' => by
          have : u ∈ G.neighborFinset y ∩ N := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y u).mpr hadj', huN⟩
          rw [hy_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl; exact h0' rfl; exact h1' rfl
        have hc : ∃ k : Fin 3, col p = k ∧ col q = k := ⟨col p, rfl, heq.symm⟩
        rcases hc with ⟨k, hcp, hcq⟩
        fin_cases k
        · rcases h0 p hcp with hp | ⟨hpN, hp0, hp1, hpc⟩ <;> rcases h0 q hcq with hq | ⟨hqN, hq0, hq1, hqc⟩
          · rw [hp, hq] at hadj; exact G.loopless.irrefl _ hadj
          · rw [hp] at hadj; exact hnx_other q.1 hqN hq0 hq1 hadj
          · rw [hq] at hadj; exact hnx_other p.1 hpN hp0 hp1 (G.symm.symm _ _ hadj)
          · exact cN.valid (v := ⟨p.1, hpN⟩) (w := ⟨q.1, hqN⟩) hadj (hpc.trans hqc.symm)
        · rcases h1 p hcp with hp | ⟨hpN, hp0, hp1, hpc⟩ <;> rcases h1 q hcq with hq | ⟨hqN, hq0, hq1, hqc⟩
          · rw [hp, hq] at hadj; exact G.loopless.irrefl _ hadj
          · rw [hp] at hadj; exact hny_other q.1 hqN hq0 hq1 hadj
          · rw [hq] at hadj; exact hny_other p.1 hpN hp0 hp1 (G.symm.symm _ _ hadj)
          · exact cN.valid (v := ⟨p.1, hpN⟩) (w := ⟨q.1, hqN⟩) hadj (hpc.trans hqc.symm)
        · rcases h2 p hcp with hp | hp <;> rcases h2 q hcq with hq | hq <;> rw [hp, hq] at hadj
          · exact G.loopless.irrefl _ hadj
          · exact hnu01 hadj
          · exact hnu01 (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
      · -- N = C₅! Since deg_N(x) ≤ 2, x misses ≥ 3 vertices of C₅ => misses a non-adjacent pair {f i, f (i+2)}!
        let g : Fin 5 → V := fun i => (f i).1
        have hg_inj : Function.Injective g := fun i j h => hf_inj (Subtype.ext h)
        have hg_mem : ∀ i, g i ∈ N := fun i => (f i).2
        have hg_cov : ∀ u ∈ N, ∃ i, g i = u := by
          have himg : (Finset.univ : Finset (Fin 5)).image g = N := by
            apply Finset.eq_of_subset_of_card_le
            · intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hg_mem i
            · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin, hN5]
          intro u hu; rw [← himg] at hu; rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩; exact ⟨i, hi⟩
        have hg_adj : ∀ i j : Fin 5, G.Adj (g i) (g j) ↔ c5Adj i j := fun i j => hf_adj i j
        have hex_miss : ∃ i : Fin 5, ¬ G.Adj x (g i) ∧ ¬ G.Adj x (g (i + 2)) := by
          by_contra hnone; push Not at hnone
          -- If x hits ≥ 1 of every non-adjacent pair (i, i+2), then x hits ≥ 3 vertices of Fin 5 (since no 3-clique in C₅)!
          let Mx : Finset (Fin 5) := Finset.univ.filter (fun i => G.Adj x (g i))
          have hMx_le2 : Mx.card ≤ 2 := by
            have hsub : Mx.image g ⊆ G.neighborFinset x ∩ N := by
              intro u hu; rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr (Finset.mem_filter.mp hi).2, hg_mem i⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hg_inj] at hc; omega
          rcases c5_miss_nonadj_of_le2 Mx hMx_le2 with ⟨i, hi1, hi2⟩
          have h1' : ¬ G.Adj x (g i) := by simpa [Mx] using hi1
          have h2' : ¬ G.Adj x (g (i + 2)) := by simpa [Mx] using hi2
          exact h2' (hnone i h1')
        rcases hex_miss with ⟨i, hxi, hxi2⟩
        exact c5_plus_edge_three_col_of_miss_nonadj hnoK4 hg_inj hg_mem hg_cov hg_adj hxN hyN exy (by omega) hxi hxi2
    -- Helper for Subcase 2b: x, y, z a permutation of {a, b, c} with d ≁ y and d ≁ z!
    have hsub2b : ∀ x y z : V, M = {x, y, z, d} → x ≠ y → x ≠ z → y ≠ z →
        G.Adj x y → G.Adj x z → G.Adj y z →
        ¬ G.Adj d y → ¬ G.Adj d z → Nonempty (G.Coloring (Fin 4)) := by
      intro x y z hMeq hxy hxz hyz exy exz eyz ndy ndz
      have hxM : x ∈ M := by rw [hMeq]; simp
      have hyM : y ∈ M := by rw [hMeq]; simp
      have hzM : z ∈ M := by rw [hMeq]; simp
      have hxN : x ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hxM
      have hyN : y ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hyM
      have hzN : z ∉ N := fun h => Finset.disjoint_left.mp hNM_disj h hzM
      have hdxN : (G.neighborFinset x ∩ N).card ≤ 3 := by
        have h2 : ({y, z} : Finset V) ⊆ G.neighborFinset x ∩ M := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h <;> rw [h]
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x y).mpr exy, hyM⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr exz, hzM⟩
        have hc := Finset.card_le_card h2
        rw [Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at hc
        have := hdeg_split x hxM; omega
      have hdyN : (G.neighborFinset y ∩ N).card ≤ 3 := by
        have h2 : ({x, z} : Finset V) ⊆ G.neighborFinset y ∩ M := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h <;> rw [h]
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y x).mpr (G.symm.symm _ _ exy), hxM⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr eyz, hzM⟩
        have hc := Finset.card_le_card h2
        rw [Finset.card_insert_of_notMem (by simp [hxz]), Finset.card_singleton] at hc
        have := hdeg_split y hyM; omega
      have hdzN : (G.neighborFinset z ∩ N).card ≤ 3 := by
        have h2 : ({x, y} : Finset V) ⊆ G.neighborFinset z ∩ M := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h <;> rw [h]
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z x).mpr (G.symm.symm _ _ exz), hxM⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z y).mpr (G.symm.symm _ _ eyz), hyM⟩
        have hc := Finset.card_le_card h2
        rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton] at hc
        have := hdeg_split z hzM; omega
      have hMeq_xzy : M = {x, z, y, d} := hMeq.trans (finset4_perm_xzy x y z d)
      rcases hN_dich with hN2 | ⟨f, hf_inj, hf_adj⟩
      · rcases hN2 with ⟨cN⟩
        -- N is 2-colorable!
        by_cases hxy0 : ∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 0
        · exact hlift3 x y z d hMeq hxy (fun h => ndz (G.symm.symm _ _ h))
            (three_col_of_bip_and_common_in_side hxN hyN hxy cN (Or.inl hxy0))
        by_cases hxy1 : ∀ u (hu : u ∈ N), G.Adj x u → G.Adj y u → cN ⟨u, hu⟩ = 1
        · exact hlift3 x y z d hMeq hxy (fun h => ndz (G.symm.symm _ _ h))
            (three_col_of_bip_and_common_in_side hxN hyN hxy cN (Or.inr hxy1))
        by_cases hxz0 : ∀ u (hu : u ∈ N), G.Adj x u → G.Adj z u → cN ⟨u, hu⟩ = 0
        · exact hlift3 x z y d hMeq_xzy hxz (fun h => ndy (G.symm.symm _ _ h))
            (three_col_of_bip_and_common_in_side hxN hzN hxz cN (Or.inl hxz0))
        by_cases hxz1 : ∀ u (hu : u ∈ N), G.Adj x u → G.Adj z u → cN ⟨u, hu⟩ = 1
        · exact hlift3 x z y d hMeq_xzy hxz (fun h => ndy (G.symm.symm _ _ h))
            (three_col_of_bip_and_common_in_side hxN hzN hxz cN (Or.inr hxz1))
        -- Otherwise X_{xy} has ≥ 2 vertices and X_{xz} has ≥ 2 vertices, disjoint in N(x) ∩ N => deg_N(x) ≥ 4!
        push Not at hxy0 hxy1 hxz0 hxz1
        rcases hxy0 with ⟨u₁, hu1N, hxu1, hyu1, hcu1⟩
        rcases hxy1 with ⟨u₀, hu0N, hxu0, hyu0, hcu0⟩
        rcases hxz0 with ⟨w₁, hw1N, hxw1, hzw1, hcw1⟩
        rcases hxz1 with ⟨w₀, hw0N, hxw0, hzw0, hcw0⟩
        have hu01 : u₀ ≠ u₁ := fun h => by
          have : cN ⟨u₀, hu0N⟩ = cN ⟨u₁, hu1N⟩ := congrArg cN (Subtype.ext h)
          generalize hc : cN ⟨u₀, hu0N⟩ = k0 at hcu0 this; fin_cases k0; exact hcu1 this.symm; exact hcu0 rfl
        have hw01 : w₀ ≠ w₁ := fun h => by
          have : cN ⟨w₀, hw0N⟩ = cN ⟨w₁, hw1N⟩ := congrArg cN (Subtype.ext h)
          generalize hc : cN ⟨w₀, hw0N⟩ = k0 at hcw0 this; fin_cases k0; exact hcw1 this.symm; exact hcw0 rfl
        have hdisj_uw : ∀ u w, G.Adj x u → G.Adj y u → G.Adj x w → G.Adj z w → u ≠ w := fun u w h1 h2 _ h4 heq =>
          hnoK4 (hasClique4_of_quad exy exz h1 eyz h2 (heq ▸ h4))
        have hsub4 : ({u₀, u₁, w₀, w₁} : Finset V) ⊆ G.neighborFinset x ∩ N := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;>
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr (by assumption), by assumption⟩
        have hc4 := Finset.card_le_card hsub4
        rw [Finset.card_insert_of_notMem (by simp [hu01, hdisj_uw u₀ w₀ hxu0 hyu0 hxw0 hzw0, hdisj_uw u₀ w₁ hxu0 hyu0 hxw1 hzw1]),
          Finset.card_insert_of_notMem (by simp [hdisj_uw u₁ w₀ hxu1 hyu1 hxw0 hzw0, hdisj_uw u₁ w₁ hxu1 hyu1 hxw1 hzw1]),
          Finset.card_insert_of_notMem (by simp [hw01]), Finset.card_singleton] at hc4
        omega
      · -- N = C₅! Use c5_plus_edge_three_col_of_miss_nonadj on (x, y), (y, x), (x, z), (z, x)!
        let g : Fin 5 → V := fun i => (f i).1
        have hg_inj : Function.Injective g := fun i j h => hf_inj (Subtype.ext h)
        have hg_mem : ∀ i, g i ∈ N := fun i => (f i).2
        have hg_cov : ∀ u ∈ N, ∃ i, g i = u := by
          have himg : (Finset.univ : Finset (Fin 5)).image g = N := by
            apply Finset.eq_of_subset_of_card_le
            · intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hg_mem i
            · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin, hN5]
          intro u hu; rw [← himg] at hu; rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩; exact ⟨i, hi⟩
        have hg_adj : ∀ i j : Fin 5, G.Adj (g i) (g j) ↔ c5Adj i j := fun i j => hf_adj i j
        have hmiss_consec : ∀ u : V, (G.neighborFinset u ∩ N).card ≤ 3 →
            (∀ i : Fin 5, ¬ (¬ G.Adj u (g i) ∧ ¬ G.Adj u (g (i + 2)))) →
            ∃ i : Fin 5, G.Adj u (g i) ∧ G.Adj u (g (i + 1)) ∧ G.Adj u (g (i + 2)) ∧
              ¬ G.Adj u (g (i + 3)) ∧ ¬ G.Adj u (g (i + 4)) := by
          intro u hdu hno
          let S : Finset (Fin 5) := Finset.univ.filter (fun i => G.Adj u (g i))
          have hSle3 : S.card ≤ 3 := by
            have hsub : S.image g ⊆ G.neighborFinset u ∩ N := by
              intro w hw; rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u _).mpr (Finset.mem_filter.mp hi).2, hg_mem i⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_image_of_injective _ hg_inj] at hc; omega
          have hnoS : ∀ i : Fin 5, i ∈ S ∨ i + 2 ∈ S := fun i => by
            by_contra h; push Not at h
            exact hno i ⟨by simpa [S] using h.1, by simpa [S] using h.2⟩
          rcases c5_consec3_of_le3 S hSle3 hnoS with ⟨i, h1, h2, h3, h4, h5⟩
          exact ⟨i, by simpa [S] using h1, by simpa [S] using h2, by simpa [S] using h3,
            by simpa [S] using h4, by simpa [S] using h5⟩
        by_cases hx_na : ∃ i : Fin 5, ¬ G.Adj x (g i) ∧ ¬ G.Adj x (g (i + 2))
        · rcases hx_na with ⟨i, h1, h2⟩
          exact hlift3 x y z d hMeq hxy (fun h => ndz (G.symm.symm _ _ h))
            (c5_plus_edge_three_col_of_miss_nonadj hnoK4 hg_inj hg_mem hg_cov hg_adj hxN hyN exy hdyN h1 h2)
        by_cases hy_na : ∃ i : Fin 5, ¬ G.Adj y (g i) ∧ ¬ G.Adj y (g (i + 2))
        · rcases hy_na with ⟨i, h1, h2⟩
          have h3 := c5_plus_edge_three_col_of_miss_nonadj hnoK4 hg_inj hg_mem hg_cov hg_adj hyN hxN
            (G.symm.symm _ _ exy) hdxN h1 h2
          have hMeq_yx : M = {y, x, z, d} := hMeq.trans (finset4_perm_yxz x y z d)
          exact hlift3 y x z d hMeq_yx hxy.symm (fun h => ndz (G.symm.symm _ _ h)) h3
        by_cases hz_na : ∃ i : Fin 5, ¬ G.Adj z (g i) ∧ ¬ G.Adj z (g (i + 2))
        · rcases hz_na with ⟨i, h1, h2⟩
          have h3 := c5_plus_edge_three_col_of_miss_nonadj hnoK4 hg_inj hg_mem hg_cov hg_adj hzN hxN
            (G.symm.symm _ _ exz) hdxN h1 h2
          have hMeq_zx : M = {z, x, y, d} := hMeq.trans (finset4_perm_zxy x y z d)
          exact hlift3 z x y d hMeq_zx hxz.symm (fun h => ndy (G.symm.symm _ _ h)) h3
        -- All three of x, y, z have consecutive-3 neighborhoods in C₅!
        push Not at hx_na hy_na hz_na
        rcases hmiss_consec x hdxN (fun i ⟨h1, h2⟩ => h2 (hx_na i h1)) with ⟨ix, hx0, hx1, hx2, _, _⟩
        rcases hmiss_consec y hdyN (fun i ⟨h1, h2⟩ => h2 (hy_na i h1)) with ⟨iy, hy0, hy1, hy2, _, _⟩
        rcases hmiss_consec z hdzN (fun i ⟨h1, h2⟩ => h2 (hz_na i h1)) with ⟨iz, hz0, hz1, hz2, _, _⟩
        -- Neither iy nor iz can share an edge of C₅ with ix (else K₄ with x!), so BOTH must hit {ix+3, ix+4}!
        have hno_edge : ∀ u : V, G.Adj x u → ∀ iu : Fin 5,
            G.Adj u (g iu) → G.Adj u (g (iu + 1)) → G.Adj u (g (iu + 2)) →
            G.Adj u (g (ix + 3)) ∧ G.Adj u (g (ix + 4)) := by
          intro u exu iu hu0 hu1 hu2
          have hne_pair : ∀ a b : Fin 5, (a = ix ∧ b = ix + 1 ∨ a = ix + 1 ∧ b = ix + 2) →
              (a = iu ∨ a = iu + 1 ∨ a = iu + 2) → (b = iu ∨ b = iu + 1 ∨ b = iu + 2) → False := by
            intro a b hab ha hb
            have hxa : G.Adj x (g a) := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx0; exact hx1
            have hxb : G.Adj x (g b) := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx1; exact hx2
            have hua : G.Adj u (g a) := by rcases ha with rfl | rfl | rfl; exact hu0; exact hu1; exact hu2
            have hub : G.Adj u (g b) := by rcases hb with rfl | rfl | rfl; exact hu0; exact hu1; exact hu2
            have eab : G.Adj (g a) (g b) := (hg_adj a b).mpr (by
              rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact c5_adj_succ1 ix
              · rw [h1, h2, (c5_arith_aux ix).2.2.2.2.2.2]; exact c5_adj_succ1 (ix + 1))
            exact hnoK4 (hasClique4_of_quad exu hxa hxb hua hub eab)
          have hres := c5_no_shared_edge_hits_34 ix iu
            (fun ⟨h1, h2⟩ => hne_pair ix (ix + 1) (Or.inl ⟨rfl, rfl⟩) h1 h2)
            (fun ⟨h1, h2⟩ => hne_pair (ix + 1) (ix + 2) (Or.inr ⟨rfl, rfl⟩) h1 h2)
          exact ⟨by rcases hres.1 with h | h | h <;> rw [h]; exact hu0; exact hu1; exact hu2,
                 by rcases hres.2 with h | h | h <;> rw [h]; exact hu0; exact hu1; exact hu2⟩
        have hy34 := hno_edge y exy iy hy0 hy1 hy2
        have hz34 := hno_edge z exz iz hz0 hz1 hz2
        exact absurd (hasClique4_of_quad eyz hy34.1 hy34.2 hz34.1 hz34.2
          ((hg_adj (ix + 3) (ix + 4)).mpr (c5_adj_3_4 ix))) hnoK4
    -- Dispatch Subcase 2a vs 2b on which of {a, b, c} vertex d is adjacent to!
    have hM_acb : M = {a, c, b, d} := hM_eq.trans (finset4_perm_xzy a b c d)
    have hM_bac : M = {b, a, c, d} := hM_eq.trans (finset4_perm_yxz a b c d)
    have hM_bca : M = {b, c, a, d} := hM_eq.trans (finset4_perm_yzx a b c d)
    have hM_cab : M = {c, a, b, d} := hM_eq.trans (finset4_perm_zxy a b c d)
    by_cases hda : G.Adj d a <;> by_cases hdb : G.Adj d b <;> by_cases hdc : G.Adj d c
    · exact absurd (hasClique4_of_quad eab eac (G.symm.symm _ _ hda) ebc (G.symm.symm _ _ hdb) (G.symm.symm _ _ hdc)) hnoK4
    · exact hsub2a a b c hM_eq hab hac hbc hd_ne.1 hd_ne.2.1 hd_ne.2.2 eab eac ebc hda hdb hdc
    · exact hsub2a a c b hM_acb hac hab hbc.symm hd_ne.1 hd_ne.2.2 hd_ne.2.1 eac eab (G.symm.symm _ _ ebc) hda hdc hdb
    · exact hsub2b a b c hM_eq hab hac hbc eab eac ebc hdb hdc
    · exact hsub2a b c a hM_bca hbc hab.symm hac.symm hd_ne.2.1 hd_ne.2.2 hd_ne.1 ebc (G.symm.symm _ _ eab) (G.symm.symm _ _ eac) hdb hdc hda
    · exact hsub2b b a c hM_bac hab.symm hbc hac (G.symm.symm _ _ eab) ebc eac hda hdc
    · exact hsub2b c a b hM_cab hac.symm hbc.symm hab (G.symm.symm _ _ eac) (G.symm.symm _ _ ebc) eab hda hdb
    · exact hsub2b a b c hM_eq hab hac hbc eab eac ebc hdb hdc
  · -- === CASE 1: M is K₃-free (|M| = 4) ===
    -- M is 2-colorable!
    rcases triangle_free_le_4_two_colorable hK3M (by rw [card_coe_set', hM4]) with ⟨cM⟩
    rcases hN_dich with hN2 | ⟨f, hf_inj, hf_adj⟩
    · rcases hN2 with ⟨cN⟩
      -- Subcase 1a: N is 2-colorable => N gets {0, 1}, M gets {2, 3}, v gets 2!
      let col : V → Fin 4 := fun u =>
        if huN : u ∈ N then if cN ⟨u, huN⟩ = 0 then 0 else 1
        else if huM : u ∈ M then if cM ⟨u, huM⟩ = 0 then 2 else 3
        else 2
      have hcol_def : ∀ u, col u =
          if huN : u ∈ N then if cN ⟨u, huN⟩ = 0 then 0 else 1
          else if huM : u ∈ M then if cM ⟨u, huM⟩ = 0 then 2 else 3
          else 2 := fun _ => rfl
      refine ⟨mkColoring col ?_⟩
      intro x y hadj heq
      have h0 : ∀ u, col u = 0 → ∃ hu : u ∈ N, cN ⟨u, hu⟩ = 0 := by
        intro u hu; rw [hcol_def] at hu
        by_cases huN : u ∈ N
        · simp only [huN, ↓reduceDIte] at hu
          by_cases hc : cN ⟨u, huN⟩ = 0; exact ⟨huN, hc⟩; simp only [hc, ↓reduceIte] at hu; contradiction
        · by_cases huM : u ∈ M
          · simp only [huN, huM, ↓reduceDIte] at hu
            by_cases hc : cM ⟨u, huM⟩ = 0 <;> simp only [hc, ↓reduceIte] at hu <;> contradiction
          · simp only [huN, huM, ↓reduceDIte] at hu; contradiction
      have h1 : ∀ u, col u = 1 → ∃ hu : u ∈ N, cN ⟨u, hu⟩ = 1 := by
        intro u hu; rw [hcol_def] at hu
        by_cases huN : u ∈ N
        · simp only [huN, ↓reduceDIte] at hu
          by_cases hc : cN ⟨u, huN⟩ = 0
          · simp only [hc, ↓reduceIte] at hu; contradiction
          · refine ⟨huN, ?_⟩; generalize hk : cN ⟨u, huN⟩ = k0 at hc ⊢; fin_cases k0; exact absurd rfl hc; rfl
        · by_cases huM : u ∈ M
          · simp only [huN, huM, ↓reduceDIte] at hu
            by_cases hc : cM ⟨u, huM⟩ = 0 <;> simp only [hc, ↓reduceIte] at hu <;> contradiction
          · simp only [huN, huM, ↓reduceDIte] at hu; contradiction
      have h2 : ∀ u, col u = 2 → u = v ∨ ∃ hu : u ∈ M, cM ⟨u, hu⟩ = 0 := by
        intro u hu; rw [hcol_def] at hu
        by_cases huN : u ∈ N
        · simp only [huN, ↓reduceDIte] at hu
          by_cases hc : cN ⟨u, huN⟩ = 0 <;> simp only [hc, ↓reduceIte] at hu <;> contradiction
        · by_cases huM : u ∈ M
          · simp only [huN, huM, ↓reduceDIte] at hu
            by_cases hc : cM ⟨u, huM⟩ = 0; exact Or.inr ⟨huM, hc⟩; simp only [hc, ↓reduceIte] at hu; contradiction
          · have huU : u ∈ insert v (N ∪ M) := by rw [huniv]; exact Finset.mem_univ u
            simp only [Finset.mem_insert, Finset.mem_union] at huU
            rcases huU with rfl | h | h; exact Or.inl rfl; exact absurd h huN; exact absurd h huM
      have h3 : ∀ u, col u = 3 → ∃ hu : u ∈ M, cM ⟨u, hu⟩ = 1 := by
        intro u hu; rw [hcol_def] at hu
        by_cases huN : u ∈ N
        · simp only [huN, ↓reduceDIte] at hu
          by_cases hc : cN ⟨u, huN⟩ = 0 <;> simp only [hc, ↓reduceIte] at hu <;> contradiction
        · by_cases huM : u ∈ M
          · simp only [huN, huM, ↓reduceDIte] at hu
            by_cases hc : cM ⟨u, huM⟩ = 0
            · simp only [hc, ↓reduceIte] at hu; contradiction
            · refine ⟨huM, ?_⟩; generalize hk : cM ⟨u, huM⟩ = k0 at hc ⊢; fin_cases k0; exact absurd rfl hc; rfl
          · simp only [huN, huM, ↓reduceDIte] at hu; contradiction
      have hc : ∃ k : Fin 4, col x = k ∧ col y = k := ⟨col x, rfl, heq.symm⟩
      rcases hc with ⟨k, hcx, hcy⟩
      fin_cases k
      · rcases h0 x hcx with ⟨hxN, hxc⟩; rcases h0 y hcy with ⟨hyN, hyc⟩
        exact cN.valid (v := ⟨x, hxN⟩) (w := ⟨y, hyN⟩) hadj (hxc.trans hyc.symm)
      · rcases h1 x hcx with ⟨hxN, hxc⟩; rcases h1 y hcy with ⟨hyN, hyc⟩
        exact cN.valid (v := ⟨x, hxN⟩) (w := ⟨y, hyN⟩) hadj (hxc.trans hyc.symm)
      · rcases h2 x hcx with rfl | ⟨hxM, hxc⟩ <;> rcases h2 y hcy with rfl | ⟨hyM, hyc⟩
        · exact G.loopless.irrefl _ hadj
        · exact (Finset.mem_filter.mp hyM).2.2 hadj
        · exact (Finset.mem_filter.mp hxM).2.2 (G.symm.symm _ _ hadj)
        · exact cM.valid (v := ⟨x, hxM⟩) (w := ⟨y, hyM⟩) hadj (hxc.trans hyc.symm)
      · rcases h3 x hcx with ⟨hxM, hxc⟩; rcases h3 y hcy with ⟨hyM, hyc⟩
        exact cM.valid (v := ⟨x, hxM⟩) (w := ⟨y, hyM⟩) hadj (hxc.trans hyc.symm)
    · -- Subcase 1b: N = C₅! Pure double-counting + c5_plus_i2_three_col_of_sum_le_5!
      let g : Fin 5 → V := fun i => (f i).1
      have hg_inj : Function.Injective g := fun i j h => hf_inj (Subtype.ext h)
      have hg_mem : ∀ i, g i ∈ N := fun i => (f i).2
      have hg_cov : ∀ u ∈ N, ∃ i, g i = u := by
        have himg : (Finset.univ : Finset (Fin 5)).image g = N := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu; rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hg_mem i
          · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin, hN5]
        intro u hu; rw [← himg] at hu; rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      have hg_adj : ∀ i j : Fin 5, G.Adj (g i) (g j) ↔ c5Adj i j := fun i j => hf_adj i j
      -- 1) Every u ∈ C₅ has deg_M(u) ≤ 2 (since deg_G(u) ≤ 5, adj to v + 2 neighbors in C₅)!
      have hdegM_u : ∀ u ∈ N, (G.neighborFinset u ∩ M).card ≤ 2 := by
        intro u huN
        rcases hg_cov u huN with ⟨i, rfl⟩
        have h3sub : ({v, g (i + 1), g (i + 4)} : Finset V) ⊆ G.neighborFinset (g i) \ M := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzv | hzg1 | hzg4
          · rw [hzv]
            exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              (G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset G v _).mp (hg_mem i))),
              fun h => (Finset.mem_filter.mp h).2.1 rfl⟩
          · rw [hzg1]
            exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              ((hg_adj i (i + 1)).mpr (c5_adj_succ1 i)),
              fun h => Finset.disjoint_left.mp hNM_disj (hg_mem (i + 1)) h⟩
          · rw [hzg4]
            exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              ((hg_adj i (i + 4)).mpr (c5_adj_succ4 i)),
              fun h => Finset.disjoint_left.mp hNM_disj (hg_mem (i + 4)) h⟩
        have hv_ne_g : ∀ j, v ≠ g j := fun j h =>
          G.loopless.irrefl v (h ▸ (SimpleGraph.mem_neighborFinset G v _).mp (hg_mem j))
        have h3card : ({v, g (i + 1), g (i + 4)} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hv_ne_g]),
            Finset.card_insert_of_notMem (by simp [hg_inj.ne (c5_succ1_ne_succ4 i)]),
            Finset.card_singleton]
        have hle := Finset.card_le_card h3sub
        rw [h3card] at hle
        have htot := Finset.card_sdiff_add_card_inter (G.neighborFinset (g i)) M
        have h5 := hmax5 (g i); rw [SimpleGraph.degree] at h5
        omega
      -- 2) Double counting: ∑_{w ∈ M} deg_N(w) = ∑_{u ∈ N} deg_M(u) ≤ 5 * 2 = 10!
      have he_le10 : ∑ w ∈ M, (G.neighborFinset w ∩ N).card ≤ 10 := by
        have hdc : ∑ w ∈ M, (G.neighborFinset w ∩ N).card = ∑ u ∈ N, (G.neighborFinset u ∩ M).card := by
          calc ∑ w ∈ M, (G.neighborFinset w ∩ N).card
              = ∑ w ∈ M, ∑ u ∈ N, if G.Adj w u then 1 else 0 := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext u; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
            _ = ∑ u ∈ N, ∑ w ∈ M, if G.Adj w u then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ N, (G.neighborFinset u ∩ M).card := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
                exact ⟨fun ⟨h1, h2⟩ => ⟨G.symm.symm _ _ h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, G.symm.symm _ _ h1⟩⟩
        rw [hdc]
        calc ∑ u ∈ N, (G.neighborFinset u ∩ M).card ≤ ∑ _u ∈ N, 2 := Finset.sum_le_sum hdegM_u
          _ = N.card * 2 := by simp
          _ = 10 := by rw [hN5]
      -- 3) Every w ∈ M has deg_M(w) ≥ 1 (else M \ {w} is K₃-free of size 3 => has non-edge {x, y} => {v, w, x, y} = I₄)!
      have hdegN_le4 : ∀ w ∈ M, (G.neighborFinset w ∩ N).card ≤ 4 := by
        intro w hwM
        have hdegM_pos : 1 ≤ (G.neighborFinset w ∩ M).card := by
          by_contra h0; push Not at h0
          have h0' : (G.neighborFinset w ∩ M).card = 0 := by omega
          have hno_adj_M : ∀ u ∈ M, ¬ G.Adj w u := fun u hu hadj => by
            have : u ∈ G.neighborFinset w ∩ M := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).mpr hadj, hu⟩
            rw [Finset.card_eq_zero.mp h0'] at this; exact Finset.notMem_empty u this
          have hMe3 : (M.erase w).card = 3 := by rw [Finset.card_erase_of_mem hwM, hM4]
          rcases Finset.card_eq_three.mp hMe3 with ⟨a, b, c, hab, hac, hbc, heq⟩
          have haM : a ∈ M := Finset.mem_of_mem_erase (by rw [heq]; simp)
          have hbM : b ∈ M := Finset.mem_of_mem_erase (by rw [heq]; simp)
          have hcM : c ∈ M := Finset.mem_of_mem_erase (by rw [heq]; simp)
          have hwa : w ≠ a := (Finset.ne_of_mem_erase (by rw [heq]; simp)).symm
          have hwb : w ≠ b := (Finset.ne_of_mem_erase (by rw [heq]; simp)).symm
          have hwc : w ≠ c := (Finset.ne_of_mem_erase (by rw [heq]; simp)).symm
          -- Since M is K₃-free, one pair among {a, b, c} is non-adjacent!
          have hnot_tri : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun ⟨e1, e2, e3⟩ => by
            apply hK3M
            refine ⟨{⟨a, haM⟩, ⟨b, hbM⟩, ⟨c, hcM⟩}, ?_, ?_⟩
            · intro p hp q hq hpq
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
              rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
              · exact absurd rfl hpq
              · exact e1
              · exact e2
              · exact G.symm.symm _ _ e1
              · exact absurd rfl hpq
              · exact e3
              · exact G.symm.symm _ _ e2
              · exact G.symm.symm _ _ e3
              · exact absurd rfl hpq
            · rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hab, hac]),
                Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hbc]), Finset.card_singleton]
          have hvw : v ≠ w := (Finset.mem_filter.mp hwM).2.1.symm
          have hva : v ≠ a := (Finset.mem_filter.mp haM).2.1.symm
          have hvb : v ≠ b := (Finset.mem_filter.mp hbM).2.1.symm
          have hvc : v ≠ c := (Finset.mem_filter.mp hcM).2.1.symm
          by_cases eab : G.Adj a b
          · by_cases eac : G.Adj a c
            · exact absurd_indep4 hα hvw hvb hvc hwb hwc hbc
                (Finset.mem_filter.mp hwM).2.2 (Finset.mem_filter.mp hbM).2.2 (Finset.mem_filter.mp hcM).2.2
                (hno_adj_M b hbM) (hno_adj_M c hcM) (fun ebc => hnot_tri ⟨eab, eac, ebc⟩)
            · exact absurd_indep4 hα hvw hva hvc hwa hwc hac
                (Finset.mem_filter.mp hwM).2.2 (Finset.mem_filter.mp haM).2.2 (Finset.mem_filter.mp hcM).2.2
                (hno_adj_M a haM) (hno_adj_M c hcM) eac
          · exact absurd_indep4 hα hvw hva hvb hwa hwb hab
              (Finset.mem_filter.mp hwM).2.2 (Finset.mem_filter.mp haM).2.2 (Finset.mem_filter.mp hbM).2.2
              (hno_adj_M a haM) (hno_adj_M b hbM) eab
        have := hdeg_split w hwM; omega
      -- 4) Split M into its two cM-color classes P₀, P₁; both are independent so |P₀|, |P₁| ≤ 2 (α(M) ≤ 2) => |P₀| = |P₁| = 2!
      let P₀ : Finset V := M.filter (fun u => ∃ hu : u ∈ M, cM ⟨u, hu⟩ = 0)
      let P₁ : Finset V := M.filter (fun u => ∃ hu : u ∈ M, cM ⟨u, hu⟩ = 1)
      have hP_disj : Disjoint P₀ P₁ := by
        rw [Finset.disjoint_left]; intro u h0 h1
        rcases (Finset.mem_filter.mp h0).2 with ⟨hu, hc0⟩
        rcases (Finset.mem_filter.mp h1).2 with ⟨_, hc1⟩
        rw [hc0] at hc1; contradiction
      have hP_union : P₀ ∪ P₁ = M := by
        ext u; simp only [P₀, P₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        · intro hu
          generalize hk : cM ⟨u, hu⟩ = k0
          fin_cases k0
          · exact Or.inl ⟨hu, hu, hk⟩
          · exact Or.inr ⟨hu, hu, hk⟩
      have hP0_ind : ∀ p ∈ P₀, ∀ q ∈ P₀, ¬ G.Adj p q := by
        intro p hp q hq hadj
        rcases (Finset.mem_filter.mp hp).2 with ⟨hpM, hpc⟩
        rcases (Finset.mem_filter.mp hq).2 with ⟨hqM, hqc⟩
        exact cM.valid (v := ⟨p, hpM⟩) (w := ⟨q, hqM⟩) hadj (hpc.trans hqc.symm)
      have hP1_ind : ∀ p ∈ P₁, ∀ q ∈ P₁, ¬ G.Adj p q := by
        intro p hp q hq hadj
        rcases (Finset.mem_filter.mp hp).2 with ⟨hpM, hpc⟩
        rcases (Finset.mem_filter.mp hq).2 with ⟨hqM, hqc⟩
        exact cM.valid (v := ⟨p, hpM⟩) (w := ⟨q, hqM⟩) hadj (hpc.trans hqc.symm)
      have hP_le2 : ∀ P : Finset V, P ⊆ M → (∀ p ∈ P, ∀ q ∈ P, ¬ G.Adj p q) → P.card ≤ 2 := by
        intro P hPM hPind
        have hvP : v ∉ P := fun h => (Finset.mem_filter.mp (hPM h)).2.1 rfl
        have hind : G.IsIndepSet ((insert v P : Finset V) : Set V) := by
          intro p hp q hq _ hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hp hq
          rcases hp with rfl | hp <;> rcases hq with rfl | hq
          · exact G.loopless.irrefl _ hadj
          · exact (Finset.mem_filter.mp (hPM hq)).2.2 hadj
          · exact (Finset.mem_filter.mp (hPM hp)).2.2 (G.symm.symm _ _ hadj)
          · exact hPind p hp q hq hadj
        have hle := hα (insert v P) hind
        rw [Finset.card_insert_of_notMem hvP] at hle; omega
      have hP0_le2 : P₀.card ≤ 2 := hP_le2 P₀ (Finset.filter_subset _ _) hP0_ind
      have hP1_le2 : P₁.card ≤ 2 := hP_le2 P₁ (Finset.filter_subset _ _) hP1_ind
      have hP_sum : P₀.card + P₁.card = 4 := by
        have := Finset.card_union_of_disjoint hP_disj; rw [hP_union, hM4] at this; exact this.symm
      have hP0_eq2 : P₀.card = 2 := by omega
      have hP1_eq2 : P₁.card = 2 := by omega
      rcases Finset.card_eq_two.mp hP0_eq2 with ⟨x₁, x₂, hx12, hP0eq⟩
      rcases Finset.card_eq_two.mp hP1_eq2 with ⟨y₁, y₂, hy12, hP1eq⟩
      have hM_xy : M = {x₁, x₂, y₁, y₂} := by
        rw [← hP_union, hP0eq, hP1eq]; exact finset_pair_union_pair x₁ x₂ y₁ y₂
      have hM_yx : M = {y₁, y₂, x₁, x₂} := hM_xy.trans (finset4_swap_pairs x₁ x₂ y₁ y₂)
      have hsum_split : (G.neighborFinset x₁ ∩ N).card + (G.neighborFinset x₂ ∩ N).card +
          ((G.neighborFinset y₁ ∩ N).card + (G.neighborFinset y₂ ∩ N).card) ≤ 10 := by
        have hs := Finset.sum_union hP_disj (f := fun w => (G.neighborFinset w ∩ N).card)
        rw [hP_union] at hs
        rw [hP0eq, Finset.sum_pair hx12, hP1eq, Finset.sum_pair hy12] at hs
        omega
      have hx1M : x₁ ∈ M := by rw [hM_xy]; simp
      have hx2M : x₂ ∈ M := by rw [hM_xy]; simp
      have hy1M : y₁ ∈ M := by rw [hM_xy]; simp
      have hy2M : y₂ ∈ M := by rw [hM_xy]; simp
      have hnx12 : ¬ G.Adj x₁ x₂ := hP0_ind x₁ (by rw [hP0eq]; simp) x₂ (by rw [hP0eq]; simp)
      have hny12 : ¬ G.Adj y₁ y₂ := hP1_ind y₁ (by rw [hP1eq]; simp) y₂ (by rw [hP1eq]; simp)
      by_cases hle5 : (G.neighborFinset x₁ ∩ N).card + (G.neighborFinset x₂ ∩ N).card ≤ 5
      · exact hlift3 x₁ x₂ y₁ y₂ hM_xy hx12 hny12
          (c5_plus_i2_three_col_of_sum_le_5 hg_inj hg_mem hg_cov hg_adj
            (fun h => Finset.disjoint_left.mp hNM_disj h hx1M)
            (fun h => Finset.disjoint_left.mp hNM_disj h hx2M)
            hx12 hnx12 (hdegN_le4 x₁ hx1M) (hdegN_le4 x₂ hx2M) hle5)
      · exact hlift3 y₁ y₂ x₁ x₂ hM_yx hy12 hnx12
          (c5_plus_i2_three_col_of_sum_le_5 hg_inj hg_mem hg_cov hg_adj
            (fun h => Finset.disjoint_left.mp hNM_disj h hy1M)
            (fun h => Finset.disjoint_left.mp hNM_disj h hy2M)
            hy12 hny12 (hdegN_le4 y₁ hy1M) (hdegN_le4 y₂ hy2M) (by omega))

/-! ### Complete Unconditional Theorems: `n = 10`, `n = 13`, `n = 16`, and ALL `α(G) ≤ 3`! -/

/-- **Book Coloring Theorem (`n = 10`, `K₄`-free, `α ≤ 3`):**
Every `(K₄, I₄)`-free graph on `10` vertices is `4`-colorable! -/
theorem k4_free_10_alpha_le_3_four_colorable {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 10) :
    Nonempty (G.Coloring (Fin 4)) := by
  -- Every vertex has degree ≤ 8 (if deg(v) = 9, N(v) is triangle-free of size 9 => R(3,4) = 9 gives I₄!).
  have hmax8 : ∀ u : V, G.degree u ≤ 8 := by
    intro u
    by_contra h9; push Not at h9
    have hdeg9 : (G.neighborFinset u).card = 9 := by
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw; exact Finset.mem_erase.mpr
          ⟨fun h => G.loopless.irrefl u (h ▸ (SimpleGraph.mem_neighborFinset G u w).mp hw), Finset.mem_univ w⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard] at hle
      rw [SimpleGraph.degree] at h9
      omega
    have hnoK3 : ¬ HasClique (G.induce ((G.neighborFinset u : Finset V) : Set V)) 3 := by
      rintro ⟨T, hT, hT3⟩
      rcases Finset.card_eq_three.mp hT3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
      exact hnoK4 (hasClique4_of_quad
        ((SimpleGraph.mem_neighborFinset G u a.1).mp a.2)
        ((SimpleGraph.mem_neighborFinset G u b.1).mp b.2)
        ((SimpleGraph.mem_neighborFinset G u c.1).mp c.2)
        (hT (by simp) (by simp) hab) (hT (by simp) (by simp) hac) (hT (by simp) (by simp) hbc))
    rcases ramsey_3_4 (G := G.induce ((G.neighborFinset u : Finset V) : Set V))
        (by rw [card_coe_set', hdeg9]) with hK3 | hI4
    · exact hnoK3 hK3
    · rcases hI4 with ⟨I, hI, hI4⟩
      have hI' : G.IsIndepSet (I.image Subtype.val : Set V) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        exact hI ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
      have hc := hα (I.image Subtype.val) hI'
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hI4] at hc
      omega
  by_cases h8 : ∃ v : V, G.degree v = 8
  · rcases h8 with ⟨v, hv⟩; exact k4_free_10_deg_8 hnoK4 hcard hv
  push Not at h8
  have hmax7 : ∀ u : V, G.degree u ≤ 7 := fun u => by have := hmax8 u; have := h8 u; omega
  by_cases h7 : ∃ v : V, G.degree v = 7
  · rcases h7 with ⟨v, hv⟩; exact k4_free_10_deg_7 hα hnoK4 hcard hv
  push Not at h7
  have hmax6 : ∀ u : V, G.degree u ≤ 6 := fun u => by have := hmax7 u; have := h7 u; omega
  by_cases h6 : ∃ v : V, G.degree v = 6
  · rcases h6 with ⟨v, hv⟩; exact k4_free_10_deg_6 hα hnoK4 hcard hmax6 hv
  push Not at h6
  have hmax5 : ∀ u : V, G.degree u ≤ 5 := fun u => by have := hmax6 u; have := h6 u; omega
  by_cases h5 : ∃ v : V, G.degree v = 5
  · rcases h5 with ⟨v, hv⟩; exact k4_free_10_deg_5 hα hnoK4 hcard hmax5 hv
  push Not at h5
  have hmax4 : ∀ u : V, G.degree u ≤ 4 := fun u => by have := hmax5 u; have := h5 u; omega
  exact k4_free_10_maxdeg_le_4_four_colorable hnoK4 hcard hmax4

/-- **5-Colorability at `n = 13` (`K₄`-free, `α ≤ 3`):** 5 lines via `ramsey_4_3`! -/
theorem k4_free_13_alpha_le_3_five_colorable {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 13) :
    Nonempty (G.Coloring (Fin 5)) := by
  rcases ramsey_4_3 (G := G) (by omega) with hK4 | ⟨I, hI, hI3⟩
  · exact absurd hK4 hnoK4
  · apply colorable_succ_of_indep_sdiff (I := I) (fun x hx y hy hadj => by
      by_cases hxy : x = y
      · exact G.loopless.irrefl _ (hxy ▸ hadj)
      · exact hI hx hy hxy hadj)
    apply k4_free_10_alpha_le_3_four_colorable (TihanyRamsey.alphaLe_induce hα _) (no_clique_induce hnoK4)
    rw [card_coe_set', Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcard, hI3]

/-- **6-Colorability at `n = 16` (`K₄`-free, `α ≤ 3`):** 5 lines via `ramsey_4_3`! -/
theorem k4_free_16_alpha_le_3_six_colorable {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 16) :
    Nonempty (G.Coloring (Fin 6)) := by
  rcases ramsey_4_3 (G := G) (by omega) with hK4 | ⟨I, hI, hI3⟩
  · exact absurd hK4 hnoK4
  · apply colorable_succ_of_indep_sdiff (I := I) (fun x hx y hy hadj => by
      by_cases hxy : x = y
      · exact G.loopless.irrefl _ (hxy ▸ hadj)
      · exact hI hx hy hxy hadj)
    apply k4_free_13_alpha_le_3_five_colorable (TihanyRamsey.alphaLe_induce hα _) (no_clique_induce hnoK4)
    rw [card_coe_set', Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcard, hI3]

/-- **Universal Sharp Chromatic Ceiling for `(K₄, I₄)`-Free Graphs:**
For **EVERY** finite simple graph `G` with `α(G) ≤ 3` and `ω(G) ≤ 3`, `χ(G) ≤ 6`!
Sharp via the Paley graph `QR(17)` (`|V| = 17`, `α = 3`, `ω = 3`, `χ = 6`). -/
theorem k4_free_alpha_le_3_six_colorable {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK4 : ¬ HasClique G 4) :
    Nonempty (G.Coloring (Fin 6)) := by
  have hle17 : Fintype.card V ≤ 17 := (k4_free_alpha_le_3_bounds hα hnoK4).1
  by_cases h17 : Fintype.card V = 17
  · exact k4_free_17_six_colorable hα hnoK4 h17
  by_cases h16 : Fintype.card V = 16
  · exact k4_free_16_alpha_le_3_six_colorable hα hnoK4 h16
  exact k4_free_le_15_six_colorable hnoK4 (by omega)

/-- **MAIN UNCONDITIONAL THEOREM (`tihany_4_4_of_alpha_le_3` — Erdős–Lovász–Tihany `(4, 4)` for `α(G) ≤ 3`):**
For **EVERY** finite simple graph `G` with independence number `α(G) ≤ 3`, clique number `ω(G) ≤ 6`,
and chromatic number `χ(G) ≥ 7`, there exists a vertex partition `V = A ⊔ B` such that
`χ(G[A]) ≥ 4` and `χ(G[B]) ≥ 4` (`IsSplittable G 4 4`).

- **ZERO** forbidden-hole or forbidden-subgraph assumptions
- **ZERO** order exceptions
- **ZERO** computer enumeration / `native_decide`
- **ZERO** `sorry`
- Strictly standard axioms `[propext, Classical.choice, Quot.sound]`! -/
theorem tihany_4_4_of_alpha_le_3 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7)
    (hchi7 : ¬ Nonempty (G.Coloring (Fin 6))) :
    IsSplittable G 4 4 := by
  by_cases h16 : Fintype.card V = 16
  · by_cases hK4 : HasClique G 4
    · exact tihany_4_4_of_has_K4_and_alpha_le_3 hα (by omega) hK4
    · exact absurd (k4_free_16_alpha_le_3_six_colorable hα hK4 h16) hchi7
  · exact tihany_4_4_alpha_le_3_except_16 hα hnoK7 hchi7 h16

end TihanySixteen

#print axioms TihanySixteen.k4_free_10_alpha_le_3_four_colorable
#print axioms TihanySixteen.k4_free_13_alpha_le_3_five_colorable
#print axioms TihanySixteen.k4_free_16_alpha_le_3_six_colorable
#print axioms TihanySixteen.k4_free_alpha_le_3_six_colorable
#print axioms TihanySixteen.tihany_4_4_of_alpha_le_3




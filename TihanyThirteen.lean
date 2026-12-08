import TihanySmall

/-!
# TihanyThirteen: Pure Book Proof of Erdős–Lovász–Tihany (4, 4) for `α(G) ≤ 3` at `|V| = 13`

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

Proves **unconditionally** (`tihany_4_4_alpha_le_3_at_13`, zero forbidden-hole hypotheses,
zero brute-force search!) that every finite graph `G` on `13` vertices with `α(G) ≤ 3`,
`ω(G) ≤ 6`, and `χ(G) ≥ 7` is `(4, 4)`-splittable, via a 3-step Erdős Book proof:

1. **Clique-Absorption Lemma (`exists_complete_to_K4_of_3col`):** If `K` is a `K₄` and `V \ K`
   is 3-colored into `T₀ ⊔ T₁ ⊔ T₂` (three `I₃`'s), then EVERY color class `T_j` contains a
   vertex complete to `K` (else an elementary 6-coloring of `G` or an `I₄` arises).
2. **`K₆`-free case (`ω ≤ 5`):**
   - If `ω ≤ 4`: `K₄` exists (`13 ≤ 15`), and Lemma 1 immediately produces a `K₅` (contradiction).
   - If `ω = 5` (`Q = K₅`): deleting each `Q \ {v}` (`v ∈ Q`) gives `2` vertices in `V \ Q`
     complete to `Q \ {v}`; these 5 sets are pairwise disjoint (`¬ K₆`), giving `5 · 2 = 10 ≤ 8 = |V \ Q|`.
3. **`ω = 6` case (`Q = K₆`, `R = V \ Q`, `|R| = 7`):**
   - Let `S₅ = {z ∈ R : |Q \ N(z)| = 1}`. Any two vertices of `S₅` are non-adjacent (either same
     missed vertex ⇒ `K₇`, or distinct missed vertices ⇒ forced to the 3rd color in `R ∪ {v, w}`),
     so `S₅` is an independent set, hence `|S₅| ≤ 3` and `|W| ≤ 3`.
   - Every unordered pair `{v, w} ⊆ Q \ W` has a unique private cover `w_{v,w} ∈ R \ S₅` missing
     exactly `{v, w}`, forcing `C(6 - |W|, 2) ≤ 7 - |S₅|`, hence `|W| = |S₅| = 3`.
   - Pick `v₁, v₂, v₃ ∈ W`, `z₃ ∈ S₅` missing `v₃`, and the 3 covers `w₄₅, w₄₆, w₅₆ ∈ R \ S₅`
     for the 3 pairs of `Q \ W`: all 4 vertices `{z₃, w₄₅, w₄₆, w₅₆}` are adjacent to both `v₁, v₂`,
     hence forced to the same 3rd color in `R ∪ {v₁, v₂}` — an `I₄`, contradicting `α(G) ≤ 3`!

Combined with `TihanySmall`, this leaves ONLY `(K₄, I₄)`-free graphs at `|V| ∈ {16, 17}`!
All proofs compile in Lean v4.31.0 + Mathlib v4.31.0 with zero `sorry`, zero `native_decide`,
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TihanyThirteen

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyNineAndFifteen TihanyJoinSplit TihanySmall
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_coe_set' {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card ↥(S : Set α) = S.card := by simp

omit [Fintype V] in
/-- Helper: in a 3-coloring `c` of a 9-vertex set `R` with `α(G) ≤ 3`, every color class
has cardinality exactly `3`. -/
private lemma colorClass_card_eq_three {G : SimpleGraph V} {R : Finset V}
    (hα : AlphaLe G 3) (hRcard : R.card = 9)
    (c : (G.induce (R : Set V)).Coloring (Fin 3)) (j : Fin 3) :
    (R.filter (fun v => ∃ hv : v ∈ R, c ⟨v, hv⟩ = j)).card = 3 := by
  let cls : Fin 3 → Finset V := fun i => R.filter (fun v => ∃ hv : v ∈ R, c ⟨v, hv⟩ = i)
  have hle : ∀ i : Fin 3, (cls i).card ≤ 3 := fun i => hα (cls i) (by
    intro u hu v hv _ hadj
    rcases (Finset.mem_filter.mp hu).2 with ⟨huR, hcu⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨hvR, hcv⟩
    exact c.valid (v := ⟨u, huR⟩) (w := ⟨v, hvR⟩) hadj (hcu.trans hcv.symm))
  have hsum : (cls 0).card + (cls 1).card + (cls 2).card = 9 := by
    have h1 : ∑ i : Fin 3, (cls i).card = R.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
        constructor
        · rintro ⟨_, hvR, _⟩; exact hvR
        · intro hvR; exact ⟨c ⟨v, hvR⟩, hvR, hvR, rfl⟩
      · intro i _ i' _ hii'
        change Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨_, hci⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨_, hci'⟩
        exact hii' (hci.symm.trans hci')
    rw [Fin.sum_univ_three] at h1
    omega
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have h03 : (cls 0).card = 3 := by omega
  have h13 : (cls 1).card = 3 := by omega
  have h23 : (cls 2).card = 3 := by omega
  fin_cases j
  · exact h03
  · exact h13
  · exact h23

/-- **Lemma 1 (Clique-Absorption Lemma):**
If `|V| = 13`, `α(G) ≤ 3`, `χ(G) ≥ 7`, `K` is a `K₄`, and `c` is a 3-coloring of `V \ K`,
then for EVERY color `j : Fin 3`, there exists a vertex `a ∈ V \ K` of color `j` that is
adjacent to ALL four vertices of `K`. -/
lemma exists_complete_to_K4_of_3col {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hcard : Fintype.card V = 13)
    (hchi7 : ¬ Nonempty (G.Coloring (Fin 6)))
    {K : Finset V} (hKcard : K.card = 4)
    (c : (G.induce ((Finset.univ \ K : Finset V) : Set V)).Coloring (Fin 3))
    (j : Fin 3) :
    ∃ (a : V) (ha : a ∈ Finset.univ \ K), c ⟨a, ha⟩ = j ∧ ∀ u ∈ K, G.Adj a u := by
  let R : Finset V := Finset.univ \ K
  by_contra hno
  have hno' : ∀ (a : V) (ha : a ∈ R), c ⟨a, ha⟩ = j → ∃ u ∈ K, ¬ G.Adj a u := by
    intro a ha hca; by_contra hall; push Not at hall; exact hno ⟨a, ha, hca, hall⟩
  have hRcard : R.card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, hcard, hKcard]
  set T : Finset V := R.filter (fun v => ∃ hv : v ∈ R, c ⟨v, hv⟩ = j)
  have hTcard : T.card = 3 := colorClass_card_eq_three hα hRcard c j
  -- Extract the 3 distinct elements x, y, z of T!
  rcases Finset.card_eq_three.mp hTcard with ⟨x, y, z, hxy, hxz, hyz, hTeq⟩
  have hxT : x ∈ T := by rw [hTeq]; simp
  have hyT : y ∈ T := by rw [hTeq]; simp
  have hzT : z ∈ T := by rw [hTeq]; simp
  have hT_indep : ∀ p ∈ T, ∀ q ∈ T, ¬ G.Adj p q := by
    intro p hp q hq hadj
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpR, hcp⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨hqR, hcq⟩
    exact c.valid (v := ⟨p, hpR⟩) (w := ⟨q, hqR⟩) hadj (hcp.trans hcq.symm)
  -- For each w ∈ T, S w := {u ∈ K | ¬ G.Adj u w} is nonempty!
  let S : V → Finset V := fun w => K.filter (fun u => ¬ G.Adj w u)
  have hS_ne : ∀ w ∈ T, (S w).Nonempty := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hwR, hcw⟩
    rcases hno' w hwR hcw with ⟨u, huK, hnadj⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨huK, hnadj⟩⟩
  -- Helper: the other two colors j₁, j₂ ∈ Fin 3 \ {j}
  have hother : ∃ j₁ j₂ : Fin 3, j₁ ≠ j ∧ j₂ ≠ j ∧ j₁ ≠ j₂ ∧ ∀ i : Fin 3, i = j ∨ i = j₁ ∨ i = j₂ := by
    fin_cases j
    · exact ⟨1, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
  rcases hother with ⟨j₁, j₂, hj1, hj2, hj12, hall3⟩
  -- Helper: if ∃ u₁ ∈ S a ∩ S b and ∃ u₂ ∈ S d with u₁ ≠ u₂ (for {a, b, d} = {x, y, z}),
  -- then {u₁, a, b}, {u₂, d}, {u₃}, {u₄}, cls j₁, cls j₂ is a 6-coloring of G!
  have hno_21 : ∀ a b d : V, a ∈ T → b ∈ T → d ∈ T → a ≠ b → a ≠ d → b ≠ d →
      ∀ u₁ ∈ S a, u₁ ∈ S b → ∀ u₂ ∈ S d, u₁ ≠ u₂ → False := by
    intro a b d haT hbT hdT hab had hbd u₁ hu1a hu1b u₂ hu2d hu12
    have hu1K : u₁ ∈ K := (Finset.mem_filter.mp hu1a).1
    have hu2K : u₂ ∈ K := (Finset.mem_filter.mp hu2d).1
    have hKrem_card : ((K.erase u₁).erase u₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2K⟩),
          Finset.card_erase_of_mem hu1K, hKcard]
    rcases Finset.card_eq_two.mp hKrem_card with ⟨u₃, u₄, hu34, hKrem_eq⟩
    have hK_cases : ∀ u ∈ K, u = u₁ ∨ u = u₂ ∨ u = u₃ ∨ u = u₄ := by
      intro u hu
      by_cases h1 : u = u₁; · exact Or.inl h1
      by_cases h2 : u = u₂; · exact Or.inr (Or.inl h2)
      have hmem : u ∈ (K.erase u₁).erase u₂ := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩
      rw [hKrem_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
    have hT_cases : ∀ w ∈ T, w = a ∨ w = b ∨ w = d := by
      have hsub : ({a, b, d} : Finset V) ⊆ T := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl; exact haT; exact hbT; exact hdT
      have hcard3 : ({a, b, d} : Finset V).card = 3 := by simp [hab, had, hbd]
      have heq : ({a, b, d} : Finset V) = T := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro w hw; rw [← heq] at hw; simpa using hw
    -- Build the 6-coloring of G!
    apply hchi7
    let col : V → Fin 6 := fun v =>
      if hvK : v ∈ K then
        if v = u₁ then 0 else if v = u₂ then 1 else if v = u₃ then 2 else 3
      else
        have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩
        if c ⟨v, hvR⟩ = j₁ then 4
        else if c ⟨v, hvR⟩ = j₂ then 5
        else if v = d then 1 else 0
    refine ⟨mkColoring col ?_⟩
    intro p q hpq hcol
    have hp_not_K_T : ∀ v : V, v ∉ K → (hvR : v ∈ R) → c ⟨v, hvR⟩ ≠ j₁ → c ⟨v, hvR⟩ ≠ j₂ → v ∈ T :=
      fun v _ hvR h1 h2 => Finset.mem_filter.mpr ⟨hvR, hvR, by rcases hall3 (c ⟨v, hvR⟩) with h | h | h; exact h; exact absurd h h1; exact absurd h h2⟩
    have hn_u1a : ¬ G.Adj a u₁ := (Finset.mem_filter.mp hu1a).2
    have hn_u1b : ¬ G.Adj b u₁ := (Finset.mem_filter.mp hu1b).2
    have hn_u2d : ¬ G.Adj d u₂ := (Finset.mem_filter.mp hu2d).2
    have hu3_ne1 : u₃ ≠ u₁ := by
      have : u₃ ∈ (K.erase u₁).erase u₂ := by rw [hKrem_eq]; simp
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1
    have hu3_ne2 : u₃ ≠ u₂ := by
      have : u₃ ∈ (K.erase u₁).erase u₂ := by rw [hKrem_eq]; simp
      exact (Finset.mem_erase.mp this).1
    have hu4_ne1 : u₄ ≠ u₁ := by
      have : u₄ ∈ (K.erase u₁).erase u₂ := by rw [hKrem_eq]; simp
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1
    have hu4_ne2 : u₄ ≠ u₂ := by
      have : u₄ ∈ (K.erase u₁).erase u₂ := by rw [hKrem_eq]; simp
      exact (Finset.mem_erase.mp this).1
    have hu3K : u₃ ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rw [hKrem_eq]; simp : u₃ ∈ (K.erase u₁).erase u₂))
    have hu4K : u₄ ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rw [hKrem_eq]; simp : u₄ ∈ (K.erase u₁).erase u₂))
    have hcol_u1 : col u₁ = 0 := by simp [col, hu1K]
    have hcol_u2 : col u₂ = 1 := by simp [col, hu2K, hu12.symm]
    have hcol_u3 : col u₃ = 2 := by simp [col, hu3K, hu3_ne1, hu3_ne2]
    have hcol_u4 : col u₄ = 3 := by simp [col, hu4K, hu4_ne1, hu4_ne2, hu34.symm]
    have hcol_j1 : ∀ v : V, (hvK : v ∉ K) → c ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩⟩ = j₁ → col v = 4 := by
      intro v hvK h1; simp [col, hvK, h1]
    have hcol_j2 : ∀ v : V, (hvK : v ∉ K) → c ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩⟩ = j₂ → col v = 5 := by
      intro v hvK h2; simp [col, hvK, h2, hj12.symm]
    have hcol_T : ∀ v ∈ T, col v = if v = d then 1 else 0 := by
      intro v hvT
      rcases (Finset.mem_filter.mp hvT).2 with ⟨hvR, hcv⟩
      have hvK : v ∉ K := (Finset.mem_sdiff.mp hvR).2
      simp [col, hvK, hcv, hj1.symm, hj2.symm]
    have hcol_a : col a = 0 := by rw [hcol_T a haT]; simp [had]
    have hcol_b : col b = 0 := by rw [hcol_T b hbT]; simp [hbd]
    have hcol_d : col d = 1 := by rw [hcol_T d hdT]; simp
    have hcol_K_val : ∀ v ∈ K, (v = u₁ ∧ col v = 0) ∨ (v = u₂ ∧ col v = 1) ∨ (v = u₃ ∧ col v = 2) ∨ (v = u₄ ∧ col v = 3) := by
      intro v hvK; rcases hK_cases v hvK with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hcol_u1⟩
      · exact Or.inr (Or.inl ⟨rfl, hcol_u2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hcol_u3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hcol_u4⟩))
    have hcol_R_val : ∀ v : V, (hvK : v ∉ K) →
        (∃ hvR : v ∈ R, c ⟨v, hvR⟩ = j₁ ∧ col v = 4) ∨
        (∃ hvR : v ∈ R, c ⟨v, hvR⟩ = j₂ ∧ col v = 5) ∨
        (v ∈ T ∧ ((v = a ∧ col v = 0) ∨ (v = b ∧ col v = 0) ∨ (v = d ∧ col v = 1))) := by
      intro v hvK
      have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩
      by_cases h1 : c ⟨v, hvR⟩ = j₁
      · exact Or.inl ⟨hvR, h1, hcol_j1 v hvK h1⟩
      · by_cases h2 : c ⟨v, hvR⟩ = j₂
        · exact Or.inr (Or.inl ⟨hvR, h2, hcol_j2 v hvK h2⟩)
        · have hvT : v ∈ T := hp_not_K_T v hvK hvR h1 h2
          rcases hT_cases v hvT with rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨hvT, Or.inl ⟨rfl, hcol_a⟩⟩)
          · exact Or.inr (Or.inr ⟨hvT, Or.inr (Or.inl ⟨rfl, hcol_b⟩)⟩)
          · exact Or.inr (Or.inr ⟨hvT, Or.inr (Or.inr ⟨rfl, hcol_d⟩)⟩)
    by_cases hpK : p ∈ K <;> by_cases hqK : q ∈ K
    · rcases hcol_K_val p hpK with ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ <;>
        rcases hcol_K_val q hqK with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
      all_goals try exact G.loopless.irrefl _ hpq
      all_goals (rw [hp0] at hcol; try rw [hq0] at hcol)
      all_goals exact absurd hcol (by decide)
    · rcases hcol_K_val p hpK with ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ <;>
        rcases hcol_R_val q hqK with ⟨_, _, hq0⟩ | ⟨_, _, hq0⟩ | ⟨_, ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩⟩
      all_goals (rw [hp0] at hcol; try rw [hq0] at hcol)
      all_goals try exact absurd hcol (by decide)
      · exact hn_u1a (G.symm.symm _ _ hpq)
      · exact hn_u1b (G.symm.symm _ _ hpq)
      · exact hn_u2d (G.symm.symm _ _ hpq)
    · rcases hcol_R_val p hpK with ⟨_, _, hp0⟩ | ⟨_, _, hp0⟩ | ⟨_, ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩⟩ <;>
        rcases hcol_K_val q hqK with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
      all_goals (rw [hp0] at hcol; try rw [hq0] at hcol)
      all_goals try exact absurd hcol (by decide)
      · exact hn_u1a hpq
      · exact hn_u1b hpq
      · exact hn_u2d hpq
    · rcases hcol_R_val p hpK with ⟨hpR, hp1, hp0⟩ | ⟨hpR, hp2, hp0⟩ | ⟨hpT, ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩⟩ <;>
        rcases hcol_R_val q hqK with ⟨hqR, hq1, hq0⟩ | ⟨hqR, hq2, hq0⟩ | ⟨hqT, ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩⟩
      all_goals try (rw [hp0] at hcol; try rw [hq0] at hcol; exact absurd hcol (by decide))
      · exact c.valid (v := ⟨p, hpR⟩) (w := ⟨q, hqR⟩) hpq (hp1.trans hq1.symm)
      · exact c.valid (v := ⟨p, hpR⟩) (w := ⟨q, hqR⟩) hpq (hp2.trans hq2.symm)
      all_goals exact hT_indep _ hpT _ hqT hpq
  -- Helper: if u₁ ∈ S x ∩ S y ∩ S z, then insert u₁ T is an I₄, contradicting α(G) ≤ 3!
  have hno_3 : ∀ u₁ : V, u₁ ∈ S x → u₁ ∈ S y → u₁ ∈ S z → False := by
    intro u₁ h1 h2 h3
    have hu1K : u₁ ∈ K := (Finset.mem_filter.mp h1).1
    have hu1_notT : u₁ ∉ T := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hu1K
    have hind : G.IsIndepSet ((insert u₁ T : Finset V) : Set V) := by
      intro p hp q hq _ hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hp hq
      rcases hp with rfl | hpT <;> rcases hq with rfl | hqT
      · exact G.loopless.irrefl _ hadj
      · rw [hTeq] at hqT; simp only [Finset.mem_insert, Finset.mem_singleton] at hqT
        rcases hqT with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp h1).2 (G.symm.symm _ _ hadj)
        · exact (Finset.mem_filter.mp h2).2 (G.symm.symm _ _ hadj)
        · exact (Finset.mem_filter.mp h3).2 (G.symm.symm _ _ hadj)
      · rw [hTeq] at hpT; simp only [Finset.mem_insert, Finset.mem_singleton] at hpT
        rcases hpT with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp h1).2 hadj
        · exact (Finset.mem_filter.mp h2).2 hadj
        · exact (Finset.mem_filter.mp h3).2 hadj
      · exact hT_indep p hpT q hqT hadj
    have hle := hα (insert u₁ T) hind
    rw [Finset.card_insert_of_notMem hu1_notT, hTcard] at hle
    omega
  -- Now S x, S y, S z must be pairwise disjoint!
  have hdisj_xy : Disjoint (S x) (S y) := by
    rw [Finset.disjoint_left]; intro u₁ hu1x hu1y
    rcases hS_ne z hzT with ⟨u₂, hu2z⟩
    by_cases h12 : u₁ = u₂
    · exact hno_3 u₁ hu1x hu1y (h12 ▸ hu2z)
    · exact hno_21 x y z hxT hyT hzT hxy hxz hyz u₁ hu1x hu1y u₂ hu2z h12
  have hdisj_xz : Disjoint (S x) (S z) := by
    rw [Finset.disjoint_left]; intro u₁ hu1x hu1z
    rcases hS_ne y hyT with ⟨u₂, hu2y⟩
    by_cases h12 : u₁ = u₂
    · exact hno_3 u₁ hu1x (h12 ▸ hu2y) hu1z
    · exact hno_21 x z y hxT hzT hyT hxz hxy hyz.symm u₁ hu1x hu1z u₂ hu2y h12
  have hdisj_yz : Disjoint (S y) (S z) := by
    rw [Finset.disjoint_left]; intro u₁ hu1y hu1z
    rcases hS_ne x hxT with ⟨u₂, hu2x⟩
    by_cases h12 : u₁ = u₂
    · exact hno_3 u₁ (h12 ▸ hu2x) hu1y hu1z
    · exact hno_21 y z x hyT hzT hxT hyz hxy.symm hxz.symm u₁ hu1y hu1z u₂ hu2x h12
  -- Pick distinct u₁ ∈ S x, u₂ ∈ S y, u₃ ∈ S z -> {u₁, x}, {u₂, y}, {u₃, z}, {u₄}, cls j₁, cls j₂ is a 6-coloring!
  rcases hS_ne x hxT with ⟨u₁, hu1x⟩
  rcases hS_ne y hyT with ⟨u₂, hu2y⟩
  rcases hS_ne z hzT with ⟨u₃, hu3z⟩
  have hu12 : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj_xy hu1x (h ▸ hu2y)
  have hu13 : u₁ ≠ u₃ := fun h => Finset.disjoint_left.mp hdisj_xz hu1x (h ▸ hu3z)
  have hu23 : u₂ ≠ u₃ := fun h => Finset.disjoint_left.mp hdisj_yz hu2y (h ▸ hu3z)
  have hu1K : u₁ ∈ K := (Finset.mem_filter.mp hu1x).1
  have hu2K : u₂ ∈ K := (Finset.mem_filter.mp hu2y).1
  have hu3K : u₃ ∈ K := (Finset.mem_filter.mp hu3z).1
  have hKrem_card : (((K.erase u₁).erase u₂).erase u₃).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu23.symm, Finset.mem_erase.mpr ⟨hu13.symm, hu3K⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2K⟩),
        Finset.card_erase_of_mem hu1K, hKcard]
  rcases Finset.card_eq_one.mp hKrem_card with ⟨u₄, hu4_eq⟩
  have hu4_in : u₄ ∈ ((K.erase u₁).erase u₂).erase u₃ := by rw [hu4_eq]; simp
  have hu4_ne3 : u₄ ≠ u₃ := (Finset.mem_erase.mp hu4_in).1
  have hu4_ne2 : u₄ ≠ u₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_in).2).1
  have hu4_ne1 : u₄ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_in).2).2).1
  have hK_cases : ∀ u ∈ K, u = u₁ ∨ u = u₂ ∨ u = u₃ ∨ u = u₄ := by
    intro u hu
    by_cases h1 : u = u₁; · exact Or.inl h1
    by_cases h2 : u = u₂; · exact Or.inr (Or.inl h2)
    by_cases h3 : u = u₃; · exact Or.inr (Or.inr (Or.inl h3))
    have hmem : u ∈ ((K.erase u₁).erase u₂).erase u₃ :=
      Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩⟩
    rw [hu4_eq] at hmem; exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hmem)))
  have hT_cases : ∀ w ∈ T, w = x ∨ w = y ∨ w = z := by
    intro w hw; rw [hTeq] at hw; simpa using hw
  apply hchi7
  let col : V → Fin 6 := fun v =>
    if hvK : v ∈ K then
      if v = u₁ then 0 else if v = u₂ then 1 else if v = u₃ then 2 else 3
    else
      have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩
      if c ⟨v, hvR⟩ = j₁ then 4
      else if c ⟨v, hvR⟩ = j₂ then 5
      else if v = x then 0 else if v = y then 1 else 2
  refine ⟨mkColoring col ?_⟩
  intro p q hpq hcol
  have hp_not_K_T : ∀ v : V, v ∉ K → (hvR : v ∈ R) → c ⟨v, hvR⟩ ≠ j₁ → c ⟨v, hvR⟩ ≠ j₂ → v ∈ T :=
    fun v _ hvR h1 h2 => Finset.mem_filter.mpr ⟨hvR, hvR, by rcases hall3 (c ⟨v, hvR⟩) with h | h | h; exact h; exact absurd h h1; exact absurd h h2⟩
  have hn1 : ¬ G.Adj x u₁ := (Finset.mem_filter.mp hu1x).2
  have hn2 : ¬ G.Adj y u₂ := (Finset.mem_filter.mp hu2y).2
  have hn3 : ¬ G.Adj z u₃ := (Finset.mem_filter.mp hu3z).2
  have hu4K : u₄ ∈ K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu4_in))
  have hcol_u1 : col u₁ = 0 := by simp [col, hu1K]
  have hcol_u2 : col u₂ = 1 := by simp [col, hu2K, hu12.symm]
  have hcol_u3 : col u₃ = 2 := by simp [col, hu3K, hu13.symm, hu23.symm]
  have hcol_u4 : col u₄ = 3 := by simp [col, hu4K, hu4_ne1, hu4_ne2, hu4_ne3]
  have hcol_j1 : ∀ v : V, (hvK : v ∉ K) → c ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩⟩ = j₁ → col v = 4 := by
    intro v hvK h1; simp [col, hvK, h1]
  have hcol_j2 : ∀ v : V, (hvK : v ∉ K) → c ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩⟩ = j₂ → col v = 5 := by
    intro v hvK h2; simp [col, hvK, h2, hj12.symm]
  have hcol_T : ∀ v ∈ T, col v = if v = x then 0 else if v = y then 1 else 2 := by
    intro v hvT
    rcases (Finset.mem_filter.mp hvT).2 with ⟨hvR, hcv⟩
    have hvK : v ∉ K := (Finset.mem_sdiff.mp hvR).2
    simp [col, hvK, hcv, hj1.symm, hj2.symm]
  have hcol_x : col x = 0 := by rw [hcol_T x hxT]; simp
  have hcol_y : col y = 1 := by rw [hcol_T y hyT]; simp [hxy.symm]
  have hcol_z : col z = 2 := by rw [hcol_T z hzT]; simp [hxz.symm, hyz.symm]
  have hcol_K_val : ∀ v ∈ K, (v = u₁ ∧ col v = 0) ∨ (v = u₂ ∧ col v = 1) ∨ (v = u₃ ∧ col v = 2) ∨ (v = u₄ ∧ col v = 3) := by
    intro v hvK; rcases hK_cases v hvK with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hcol_u1⟩
    · exact Or.inr (Or.inl ⟨rfl, hcol_u2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hcol_u3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hcol_u4⟩))
  have hcol_R_val : ∀ v : V, (hvK : v ∉ K) →
      (∃ hvR : v ∈ R, c ⟨v, hvR⟩ = j₁ ∧ col v = 4) ∨
      (∃ hvR : v ∈ R, c ⟨v, hvR⟩ = j₂ ∧ col v = 5) ∨
      (v ∈ T ∧ ((v = x ∧ col v = 0) ∨ (v = y ∧ col v = 1) ∨ (v = z ∧ col v = 2))) := by
    intro v hvK
    have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩
    by_cases h1 : c ⟨v, hvR⟩ = j₁
    · exact Or.inl ⟨hvR, h1, hcol_j1 v hvK h1⟩
    · by_cases h2 : c ⟨v, hvR⟩ = j₂
      · exact Or.inr (Or.inl ⟨hvR, h2, hcol_j2 v hvK h2⟩)
      · have hvT : v ∈ T := hp_not_K_T v hvK hvR h1 h2
        rcases hT_cases v hvT with rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨hvT, Or.inl ⟨rfl, hcol_x⟩⟩)
        · exact Or.inr (Or.inr ⟨hvT, Or.inr (Or.inl ⟨rfl, hcol_y⟩)⟩)
        · exact Or.inr (Or.inr ⟨hvT, Or.inr (Or.inr ⟨rfl, hcol_z⟩)⟩)
  by_cases hpK : p ∈ K <;> by_cases hqK : q ∈ K
  · rcases hcol_K_val p hpK with ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ <;>
      rcases hcol_K_val q hqK with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
    all_goals try exact G.loopless.irrefl _ hpq
    all_goals (rw [hp0] at hcol; try rw [hq0] at hcol)
    all_goals exact absurd hcol (by decide)
  · rcases hcol_K_val p hpK with ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ <;>
      rcases hcol_R_val q hqK with ⟨_, _, hq0⟩ | ⟨_, _, hq0⟩ | ⟨_, ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩⟩
    all_goals (rw [hp0] at hcol; try rw [hq0] at hcol)
    all_goals try exact absurd hcol (by decide)
    · exact hn1 (G.symm.symm _ _ hpq)
    · exact hn2 (G.symm.symm _ _ hpq)
    · exact hn3 (G.symm.symm _ _ hpq)
  · rcases hcol_R_val p hpK with ⟨_, _, hp0⟩ | ⟨_, _, hp0⟩ | ⟨_, ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩⟩ <;>
      rcases hcol_K_val q hqK with ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩
    all_goals (rw [hp0] at hcol; try rw [hq0] at hcol)
    all_goals try exact absurd hcol (by decide)
    · exact hn1 hpq
    · exact hn2 hpq
    · exact hn3 hpq
  · rcases hcol_R_val p hpK with ⟨hpR, hp1, hp0⟩ | ⟨hpR, hp2, hp0⟩ | ⟨hpT, ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩ | ⟨rfl, hp0⟩⟩ <;>
      rcases hcol_R_val q hqK with ⟨hqR, hq1, hq0⟩ | ⟨hqR, hq2, hq0⟩ | ⟨hqT, ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩ | ⟨rfl, hq0⟩⟩
    all_goals try (rw [hp0] at hcol; try rw [hq0] at hcol; exact absurd hcol (by decide))
    · exact c.valid (v := ⟨p, hpR⟩) (w := ⟨q, hqR⟩) hpq (hp1.trans hq1.symm)
    · exact c.valid (v := ⟨p, hpR⟩) (w := ⟨q, hqR⟩) hpq (hp2.trans hq2.symm)
    all_goals exact hT_indep _ hpT _ hqT hpq

/-- Helper: if `G` is not `(4, 4)`-splittable, every `K₄` has a 3-colorable complement. -/
private lemma compl_three_colorable_of_not_split {G : SimpleGraph V}
    (hnosplit : ¬ IsSplittable G 4 4) {K : Finset V}
    (hKcl : G.IsClique (K : Set V)) (hKcard : K.card = 4) :
    Nonempty ((G.induce ((Finset.univ \ K : Finset V) : Set V)).Coloring (Fin 3)) := by
  by_contra hno3
  exact hnosplit ⟨K, Finset.univ \ K, Finset.disjoint_sdiff,
    not_colorable_of_clique (by decide) hKcl hKcard, hno3⟩

/-- **Main Theorem (Unconditional Tihany `(4, 4)` for `α(G) ≤ 3` at `|V| = 13`):**
Every finite graph `G` on `13` vertices with `α(G) ≤ 3`, `ω(G) ≤ 6`, and `χ(G) ≥ 7`
is unconditionally `(4, 4)`-splittable (pure Book proof, zero brute force!). -/
theorem tihany_4_4_alpha_le_3_at_13 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7)
    (hchi7 : ¬ Nonempty (G.Coloring (Fin 6))) (hcard : Fintype.card V = 13) :
    IsSplittable G 4 4 := by
  by_contra hnosplit
  -- Step 1: G has a K₄ (by k4_free_le_15_six_colorable) -> hence has a K₅ (by Lemma 1)!
  have hK4 : HasClique G 4 := by
    by_contra hnoK4; exact hchi7 (k4_free_le_15_six_colorable hnoK4 (by omega))
  have hK5 : HasClique G 5 := by
    rcases hK4 with ⟨K, hKcl, hKcard⟩
    rcases compl_three_colorable_of_not_split hnosplit hKcl hKcard with ⟨c⟩
    rcases exists_complete_to_K4_of_3col hα hcard hchi7 hKcard c 0 with ⟨a, haR, _, hadj⟩
    have ha_notK : a ∉ K := (Finset.mem_sdiff.mp haR).2
    refine ⟨insert a K, ?_, by rw [Finset.card_insert_of_notMem ha_notK, hKcard]⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | huK <;> rcases hv with rfl | hvK
    · exact absurd rfl huv
    · exact hadj v hvK
    · exact G.symm.symm _ _ (hadj u huK)
    · exact hKcl huK hvK huv
  -- Step 2: G must have a K₆ (else the 5 sets A(v) ⊆ V \ Q are pairwise disjoint of size ≥ 2 => 10 ≤ 8)!
  have hK6 : HasClique G 6 := by
    by_contra hnoK6
    rcases hK5 with ⟨Q, hQcl, hQcard⟩
    set R : Finset V := Finset.univ \ Q
    have hRcard : R.card = 8 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, hcard, hQcard]
    let A : V → Finset V := fun v => R.filter (fun z => ∀ u ∈ Q.erase v, G.Adj z u)
    have hA_ge2 : ∀ v ∈ Q, 2 ≤ (A v).card := by
      intro v hvQ
      have hKv_cl : G.IsClique ((Q.erase v : Finset V) : Set V) :=
        fun a ha b hb hab => hQcl (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
      have hKv_card : (Q.erase v).card = 4 := by rw [Finset.card_erase_of_mem hvQ, hQcard]
      rcases compl_three_colorable_of_not_split hnosplit hKv_cl hKv_card with ⟨c⟩
      have hv_in : v ∈ Finset.univ \ Q.erase v :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.notMem_erase v Q⟩
      have h2col : ∃ j₁ j₂ : Fin 3, j₁ ≠ c ⟨v, hv_in⟩ ∧ j₂ ≠ c ⟨v, hv_in⟩ ∧ j₁ ≠ j₂ := by
        generalize hj0 : c ⟨v, hv_in⟩ = j₀
        fin_cases j₀
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      rcases h2col with ⟨j₁, j₂, hj1, hj2, hj12⟩
      rcases exists_complete_to_K4_of_3col hα hcard hchi7 hKv_card c j₁ with ⟨a₁, ha1, hca1, hadj1⟩
      rcases exists_complete_to_K4_of_3col hα hcard hchi7 hKv_card c j₂ with ⟨a₂, ha2, hca2, hadj2⟩
      have ha1_nev : a₁ ≠ v := fun h => hj1 (hca1.symm.trans (by subst h; rfl))
      have ha2_nev : a₂ ≠ v := fun h => hj2 (hca2.symm.trans (by subst h; rfl))
      have ha12 : a₁ ≠ a₂ := fun h => hj12 (hca1.symm.trans (by subst h; exact hca2))
      have ha1R : a₁ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a₁, fun hQ =>
        (Finset.mem_sdiff.mp ha1).2 (Finset.mem_erase.mpr ⟨ha1_nev, hQ⟩)⟩
      have ha2R : a₂ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a₂, fun hQ =>
        (Finset.mem_sdiff.mp ha2).2 (Finset.mem_erase.mpr ⟨ha2_nev, hQ⟩)⟩
      have hsub : ({a₁, a₂} : Finset V) ⊆ A v := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha1R, hadj1⟩
        · exact Finset.mem_filter.mpr ⟨ha2R, hadj2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair ha12] at this; exact this
    have hA_disj : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → Disjoint (A v) (A w) := by
      intro v _ w _ hvw
      rw [Finset.disjoint_left]; intro z hzv hzw
      have hzR : z ∈ R := (Finset.mem_filter.mp hzv).1
      have hz_notQ : z ∉ Q := (Finset.mem_sdiff.mp hzR).2
      have hz_allQ : ∀ u ∈ Q, G.Adj z u := by
        intro u huQ
        by_cases huv : u = v
        · exact (Finset.mem_filter.mp hzw).2 u (Finset.mem_erase.mpr ⟨huv ▸ hvw, huQ⟩)
        · exact (Finset.mem_filter.mp hzv).2 u (Finset.mem_erase.mpr ⟨huv, huQ⟩)
      apply hnoK6
      refine ⟨insert z Q, ?_, by rw [Finset.card_insert_of_notMem hz_notQ, hQcard]⟩
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haQ <;> rcases hb with rfl | hbQ
      · exact absurd rfl hab
      · exact hz_allQ b hbQ
      · exact G.symm.symm _ _ (hz_allQ a haQ)
      · exact hQcl haQ hbQ hab
    have hsum_le : ∑ v ∈ Q, (A v).card ≤ R.card := by
      rw [← Finset.card_biUnion (fun v hv w hw hvw => hA_disj v hv w hw hvw)]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ => Finset.filter_subset _ R)
    have hsum_ge : 10 ≤ ∑ v ∈ Q, (A v).card := by
      have h1 : ∑ _v ∈ Q, 2 ≤ ∑ v ∈ Q, (A v).card := Finset.sum_le_sum hA_ge2
      simp only [Finset.sum_const, hQcard, smul_eq_mul] at h1
      omega
    omega
  -- Step 3: Q is a K₆ (R = univ \ Q has card 7)!
  rcases hK6 with ⟨Q, hQcl, hQcard⟩
  set R : Finset V := Finset.univ \ Q
  have hRcard : R.card = 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, hcard, hQcard]
  -- Every z ∈ R misses at least 1 vertex of Q (since ¬ HasClique G 7)!
  let miss : V → Finset V := fun z => Q.filter (fun u => ¬ G.Adj z u)
  have hmiss_pos : ∀ z ∈ R, 1 ≤ (miss z).card := by
    intro z hzR
    by_contra h0; push Not at h0
    have hemp : miss z = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz_all : ∀ u ∈ Q, G.Adj z u := by
      intro u huQ; by_contra hnadj
      have : u ∈ (∅ : Finset V) := hemp ▸ Finset.mem_filter.mpr ⟨huQ, hnadj⟩
      exact Finset.notMem_empty u this
    apply hnoK7
    refine ⟨insert z Q, ?_, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hzR).2, hQcard]⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haQ <;> rcases hb with rfl | hbQ
    · exact absurd rfl hab
    · exact hz_all b hbQ
    · exact G.symm.symm _ _ (hz_all a haQ)
    · exact hQcl haQ hbQ hab
  -- For EVERY distinct pair v, w ∈ Q:
  -- (a) R ∪ {v, w} is 3-colorable (so any subset of R adjacent to both v and w is an independent set!),
  -- (b) there exists z ∈ R complete to (Q.erase v).erase w (i.e. miss z ⊆ {v, w})!
  have hpair_props : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w →
      (∃ z ∈ R, miss z ⊆ ({v, w} : Finset V)) ∧
      G.IsIndepSet ((R.filter (fun z => G.Adj z v ∧ G.Adj z w) : Finset V) : Set V) := by
    intro v hvQ w hwQ hvw
    set Kvw : Finset V := (Q.erase v).erase w
    have hKvw_cl : G.IsClique (Kvw : Set V) := fun a ha b hb hab =>
      hQcl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
           (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)) hab
    have hKvw_card : Kvw.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hwQ⟩),
          Finset.card_erase_of_mem hvQ, hQcard]
    rcases compl_three_colorable_of_not_split hnosplit hKvw_cl hKvw_card with ⟨c⟩
    have hv_in : v ∈ Finset.univ \ Kvw :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
    have hw_in : w ∈ Finset.univ \ Kvw :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.notMem_erase w _⟩
    have hcvw : c ⟨v, hv_in⟩ ≠ c ⟨w, hw_in⟩ :=
      c.valid (v := ⟨v, hv_in⟩) (w := ⟨w, hw_in⟩) (hQcl hvQ hwQ hvw)
    -- Pick the unique 3rd color j₃ ∈ Fin 3 \ {c v, c w}!
    have hj3_ex : ∃ j₃ : Fin 3, j₃ ≠ c ⟨v, hv_in⟩ ∧ j₃ ≠ c ⟨w, hw_in⟩ ∧
        ∀ i : Fin 3, i ≠ c ⟨v, hv_in⟩ → i ≠ c ⟨w, hw_in⟩ → i = j₃ := by
      generalize hcv : c ⟨v, hv_in⟩ = cv at hcvw ⊢
      generalize hcw : c ⟨w, hw_in⟩ = cw at hcvw ⊢
      fin_cases cv <;> fin_cases cw <;> first
        | exact absurd rfl hcvw
        | (refine ⟨0, by decide, by decide, fun i h1 h2 => by fin_cases i <;> simp_all⟩)
        | (refine ⟨1, by decide, by decide, fun i h1 h2 => by fin_cases i <;> simp_all⟩)
        | (refine ⟨2, by decide, by decide, fun i h1 h2 => by fin_cases i <;> simp_all⟩)
    rcases hj3_ex with ⟨j₃, hj3v, hj3w, hj3_uniq⟩
    constructor
    · rcases exists_complete_to_K4_of_3col hα hcard hchi7 hKvw_card c j₃ with ⟨z, hz_in, hcz, hz_adj⟩
      have hzv : z ≠ v := fun h => hj3v (hcz.symm.trans (by subst h; rfl))
      have hzw : z ≠ w := fun h => hj3w (hcz.symm.trans (by subst h; rfl))
      have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzQ =>
        (Finset.mem_sdiff.mp hz_in).2 (Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzv, hzQ⟩⟩)⟩
      refine ⟨z, hzR, fun u hu => ?_⟩
      rcases Finset.mem_filter.mp hu with ⟨huQ, hnadj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne; push Not at hne
      exact hnadj (hz_adj u (Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, huQ⟩⟩))
    · intro x hx y hy _ hadj
      rcases Finset.mem_filter.mp hx with ⟨hxR, hxv, hxw⟩
      rcases Finset.mem_filter.mp hy with ⟨hyR, hyv, hyw⟩
      have hx_in : x ∈ Finset.univ \ Kvw := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h =>
        (Finset.mem_sdiff.mp hxR).2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
      have hy_in : y ∈ Finset.univ \ Kvw := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h =>
        (Finset.mem_sdiff.mp hyR).2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
      have hcx : c ⟨x, hx_in⟩ = j₃ := hj3_uniq _
        (c.valid (v := ⟨x, hx_in⟩) (w := ⟨v, hv_in⟩) hxv)
        (c.valid (v := ⟨x, hx_in⟩) (w := ⟨w, hw_in⟩) hxw)
      have hcy : c ⟨y, hy_in⟩ = j₃ := hj3_uniq _
        (c.valid (v := ⟨y, hy_in⟩) (w := ⟨v, hv_in⟩) hyv)
        (c.valid (v := ⟨y, hy_in⟩) (w := ⟨w, hw_in⟩) hyw)
      exact c.valid (v := ⟨x, hx_in⟩) (w := ⟨y, hy_in⟩) hadj (hcx.trans hcy.symm)
  -- Define S₅ := {z ∈ R | (miss z).card = 1} and prove S₅ is an independent set (hence |S₅| ≤ 3)!
  set S₅ : Finset V := R.filter (fun z => (miss z).card = 1)
  have hS5_indep : G.IsIndepSet (S₅ : Set V) := by
    intro z₁ hz1 z₂ hz2 hz12 hadj
    rcases Finset.mem_filter.mp hz1 with ⟨hz1R, hm1⟩
    rcases Finset.mem_filter.mp hz2 with ⟨hz2R, hm2⟩
    rcases Finset.card_eq_one.mp hm1 with ⟨u₁, hu1_eq⟩
    rcases Finset.card_eq_one.mp hm2 with ⟨u₂, hu2_eq⟩
    have hu1Q : u₁ ∈ Q := (Finset.mem_filter.mp (by rw [hu1_eq]; simp : u₁ ∈ miss z₁)).1
    have hu2Q : u₂ ∈ Q := (Finset.mem_filter.mp (by rw [hu2_eq]; simp : u₂ ∈ miss z₂)).1
    have hz1_adj : ∀ u ∈ Q, u ≠ u₁ → G.Adj z₁ u := fun u huQ hne => by
      by_contra hn; have : u ∈ ({u₁} : Finset V) := hu1_eq ▸ Finset.mem_filter.mpr ⟨huQ, hn⟩
      exact hne (Finset.mem_singleton.mp this)
    have hz2_adj : ∀ u ∈ Q, u ≠ u₂ → G.Adj z₂ u := fun u huQ hne => by
      by_contra hn; have : u ∈ ({u₂} : Finset V) := hu2_eq ▸ Finset.mem_filter.mpr ⟨huQ, hn⟩
      exact hne (Finset.mem_singleton.mp this)
    by_cases hu12 : u₁ = u₂
    · -- Same missed vertex => {z₁, z₂} ∪ Q.erase u₁ is a K₇!
      subst hu12
      apply hnoK7
      set C7 : Finset V := insert z₁ (insert z₂ (Q.erase u₁))
      have hz1_notQ : z₁ ∉ Q.erase u₁ := fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_of_mem_erase h)
      have hz2_notQ : z₂ ∉ Q.erase u₁ := fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_of_mem_erase h)
      refine ⟨C7, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [C7, Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | rfl | haQ <;> rcases hb with rfl | rfl | hbQ
        · exact absurd rfl hab
        · exact hadj
        · exact hz1_adj b (Finset.mem_of_mem_erase hbQ) (Finset.mem_erase.mp hbQ).1
        · exact G.symm.symm _ _ hadj
        · exact absurd rfl hab
        · exact hz2_adj b (Finset.mem_of_mem_erase hbQ) (Finset.mem_erase.mp hbQ).1
        · exact G.symm.symm _ _ (hz1_adj a (Finset.mem_of_mem_erase haQ) (Finset.mem_erase.mp haQ).1)
        · exact G.symm.symm _ _ (hz2_adj a (Finset.mem_of_mem_erase haQ) (Finset.mem_erase.mp haQ).1)
        · exact hQcl (Finset.mem_of_mem_erase haQ) (Finset.mem_of_mem_erase hbQ) hab
      · rw [Finset.card_insert_of_notMem (by simp [hz12, hz1_notQ]),
            Finset.card_insert_of_notMem hz2_notQ, Finset.card_erase_of_mem hu1Q, hQcard]
    · -- Distinct missed vertices u₁ ≠ u₂ => pick distinct v, w ∈ (Q.erase u₁).erase u₂!
      have hrem_card : ((Q.erase u₁).erase u₂).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hu12, hu2Q⟩),
            Finset.card_erase_of_mem hu1Q, hQcard]
      rcases Finset.one_lt_card.mp (by omega : 1 < ((Q.erase u₁).erase u₂).card) with ⟨v, hv, w, hw, hvw⟩
      have hvQ : v ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
      have hwQ : w ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hv_ne1 : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have hv_ne2 : v ≠ u₂ := (Finset.mem_erase.mp hv).1
      have hw_ne1 : w ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hw_ne2 : w ≠ u₂ := (Finset.mem_erase.mp hw).1
      have hind := (hpair_props v hvQ w hwQ hvw).2
      exact hind (Finset.mem_filter.mpr ⟨hz1R, hz1_adj v hvQ hv_ne1, hz1_adj w hwQ hw_ne1⟩)
                 (Finset.mem_filter.mpr ⟨hz2R, hz2_adj v hvQ hv_ne2, hz2_adj w hwQ hw_ne2⟩) hz12 hadj
  have hS5_le3 : S₅.card ≤ 3 := hα S₅ hS5_indep
  -- Define W := {u ∈ Q | ∃ z ∈ S₅, ¬ G.Adj z u} (missed vertices of S₅): |W| ≤ |S₅| ≤ 3!
  set W : Finset V := Q.filter (fun u => ∃ z ∈ S₅, ¬ G.Adj z u)
  have hW_le_S5 : W.card ≤ S₅.card := by
    have hsub : W ⊆ S₅.biUnion miss := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huQ, z, hzS5, hnadj⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzS5, Finset.mem_filter.mpr ⟨huQ, hnadj⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ z ∈ S₅, (miss z).card = S₅.card := by
      have hterm : ∀ z ∈ S₅, (miss z).card = 1 := fun z hz => (Finset.mem_filter.mp hz).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  -- Every unordered pair {v, w} ⊆ Q \ W has a vertex z ∈ R \ S₅ with miss z = {v, w}!
  set QW : Finset V := Q \ W
  have hcover_pair : ∀ v ∈ QW, ∀ w ∈ QW, v ≠ w → ∃ z ∈ R \ S₅, miss z = {v, w} := by
    intro v hv w hw hvw
    have hvQ : v ∈ Q := (Finset.mem_sdiff.mp hv).1
    have hwQ : w ∈ Q := (Finset.mem_sdiff.mp hw).1
    have hvnotW : v ∉ W := (Finset.mem_sdiff.mp hv).2
    have hwnotW : w ∉ W := (Finset.mem_sdiff.mp hw).2
    rcases (hpair_props v hvQ w hwQ hvw).1 with ⟨z, hzR, hmiss_sub⟩
    have hz_notS5 : z ∉ S₅ := by
      intro hzS5
      rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hzS5).2 with ⟨u, hu_eq⟩
      have hu_in : u ∈ ({v, w} : Finset V) := hmiss_sub (by rw [hu_eq]; simp)
      have hnadj : ¬ G.Adj z u := (Finset.mem_filter.mp (by rw [hu_eq]; simp : u ∈ miss z)).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with rfl | rfl
      · exact hvnotW (Finset.mem_filter.mpr ⟨hvQ, z, hzS5, hnadj⟩)
      · exact hwnotW (Finset.mem_filter.mpr ⟨hwQ, z, hzS5, hnadj⟩)
    have hcard_ge2 : 2 ≤ (miss z).card := by
      have hpos := hmiss_pos z hzR
      have hne1 : (miss z).card ≠ 1 := fun h => hz_notS5 (Finset.mem_filter.mpr ⟨hzR, h⟩)
      omega
    have heq : miss z = {v, w} :=
      Finset.eq_of_subset_of_card_le hmiss_sub (by rw [Finset.card_pair hvw]; exact hcard_ge2)
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzR, hz_notS5⟩, heq⟩
  -- Count pairs in QW: (QW.powersetCard 2).card ≤ (R \ S₅).card!
  have hpairs_le : (QW.powersetCard 2).card ≤ (R \ S₅).card := by
    have hp_ex : ∀ p : ↥(QW.powersetCard 2 : Set (Finset V)), ∃ z ∈ R \ S₅, miss z = p.1 := by
      intro p
      have hp := Finset.mem_powersetCard.mp (Finset.mem_coe.mp p.2)
      rcases Finset.card_eq_two.mp hp.2 with ⟨v, w, hvw, hp_eq⟩
      have hv : v ∈ QW := hp.1 (by rw [hp_eq]; exact Finset.mem_insert_self v {w})
      have hw : w ∈ QW := hp.1 (by rw [hp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      rcases hcover_pair v hv w hw hvw with ⟨z, hz, hzm⟩
      exact ⟨z, hz, hzm.trans hp_eq.symm⟩
    let fPair : ↥(QW.powersetCard 2 : Set (Finset V)) → ↥((R \ S₅ : Finset V) : Set V) := fun p =>
      ⟨Classical.choose (hp_ex p), (Classical.choose_spec (hp_ex p)).1⟩
    have hfPair_inj : Function.Injective fPair := fun p₁ p₂ heq => by
      have h1 : miss (fPair p₁).1 = p₁.1 := (Classical.choose_spec (hp_ex p₁)).2
      have h2 : miss (fPair p₂).1 = p₂.1 := (Classical.choose_spec (hp_ex p₂)).2
      exact Subtype.ext (h1.symm.trans ((congrArg (fun x => miss x.1) heq).trans h2))
    have hle := Fintype.card_le_of_injective fPair hfPair_inj
    rw [card_coe_set', card_coe_set'] at hle
    exact hle
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.filter_subset _ R), hRcard] at hpairs_le
  have hQW_card : QW.card = 6 - W.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ Q), hQcard]
  rw [hQW_card] at hpairs_le
  have hW_eq3 : W.card = 3 := by
    have hS5_le3' : (R.filter (fun z => (miss z).card = 1)).card ≤ 3 := hS5_le3
    have hW_le' : W.card ≤ (R.filter (fun z => (miss z).card = 1)).card := hW_le_S5
    have h1 : W.card ≤ 3 := hW_le'.trans hS5_le3'
    have hc6 : Nat.choose 6 2 = 15 := by decide
    have hc5 : Nat.choose 5 2 = 10 := by decide
    have hc4 : Nat.choose 4 2 = 6 := by decide
    interval_cases hW : W.card
    · simp only [Nat.sub_zero, hc6] at hpairs_le; omega
    · simp only [show 6 - 1 = 5 from rfl, hc5] at hpairs_le; omega
    · simp only [show 6 - 2 = 4 from rfl, hc4] at hpairs_le; omega
    · rfl
  have hS5_eq3 : S₅.card = 3 := by omega
  -- Final step: pick distinct v₁, v₂, v₃ ∈ W and distinct v₄, v₅, v₆ ∈ QW!
  -- Then z₃ ∈ S₅ (missing v₃) and w₄₅, w₄₆, w₅₆ ∈ R \ S₅ are 4 distinct vertices in R adjacent to both v₁, v₂!
  rcases Finset.card_eq_three.mp hW_eq3 with ⟨v₁, v₂, v₃, hv12, hv13, hv23, hWeq⟩
  have hQW_eq3 : QW.card = 3 := by omega
  rcases Finset.card_eq_three.mp hQW_eq3 with ⟨v₄, v₅, v₆, hv45, hv46, hv56, hQWeq⟩
  have hv1W : v₁ ∈ W := by rw [hWeq]; simp
  have hv2W : v₂ ∈ W := by rw [hWeq]; simp
  have hv3W : v₃ ∈ W := by rw [hWeq]; simp
  have hv1Q : v₁ ∈ Q := (Finset.mem_filter.mp hv1W).1
  have hv2Q : v₂ ∈ Q := (Finset.mem_filter.mp hv2W).1
  have hv4QW : v₄ ∈ QW := by rw [hQWeq]; simp
  have hv5QW : v₅ ∈ QW := by rw [hQWeq]; simp
  have hv6QW : v₆ ∈ QW := by rw [hQWeq]; simp
  rcases (Finset.mem_filter.mp hv3W).2 with ⟨z₃, hz3S5, hz3_nadj3⟩
  rcases hcover_pair v₄ hv4QW v₅ hv5QW hv45 with ⟨w₄₅, hw45_in, hw45_miss⟩
  rcases hcover_pair v₄ hv4QW v₆ hv6QW hv46 with ⟨w₄₆, hw46_in, hw46_miss⟩
  rcases hcover_pair v₅ hv5QW v₆ hv6QW hv56 with ⟨w₅₆, hw56_in, hw56_miss⟩
  -- Show z₃, w₄₅, w₄₆, w₅₆ are pairwise distinct!
  have hne_z_45 : z₃ ≠ w₄₅ := fun h => (Finset.mem_sdiff.mp hw45_in).2 (h ▸ hz3S5)
  have hne_z_46 : z₃ ≠ w₄₆ := fun h => (Finset.mem_sdiff.mp hw46_in).2 (h ▸ hz3S5)
  have hne_z_56 : z₃ ≠ w₅₆ := fun h => (Finset.mem_sdiff.mp hw56_in).2 (h ▸ hz3S5)
  have hne_45_46 : w₄₅ ≠ w₄₆ := fun h => by
    have : ({v₄, v₅} : Finset V) = {v₄, v₆} := hw45_miss.symm.trans ((congrArg miss h).trans hw46_miss)
    have hmem : v₅ ∈ ({v₄, v₆} : Finset V) := this ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2; exact hv45 h1.symm; exact hv56 h2
  have hne_45_56 : w₄₅ ≠ w₅₆ := fun h => by
    have : ({v₄, v₅} : Finset V) = {v₅, v₆} := hw45_miss.symm.trans ((congrArg miss h).trans hw56_miss)
    have hmem : v₄ ∈ ({v₅, v₆} : Finset V) := this ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2; exact hv45 h1; exact hv46 h2
  have hne_46_56 : w₄₆ ≠ w₅₆ := fun h => by
    have : ({v₄, v₆} : Finset V) = {v₅, v₆} := hw46_miss.symm.trans ((congrArg miss h).trans hw56_miss)
    have hmem : v₄ ∈ ({v₅, v₆} : Finset V) := this ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2; exact hv45 h1; exact hv46 h2
  -- Show all 4 are in R.filter (fun z => G.Adj z v₁ ∧ G.Adj z v₂)!
  have hnot_eq : ∀ u ∈ W, ∀ v ∈ QW, u ≠ v :=
    fun u hu v hv heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hu)
  have hadj_of_miss : ∀ {z : V} {S_m : Finset V}, miss z = S_m → ∀ u ∈ Q, u ∉ S_m → G.Adj z u := by
    intro z S_m hm u huQ hunot
    by_contra hn; exact hunot (hm ▸ Finset.mem_filter.mpr ⟨huQ, hn⟩)
  have hz3_miss : miss z₃ = {v₃} := by
    rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hz3S5).2 with ⟨u, hu_eq⟩
    have hv3_in : v₃ ∈ ({u} : Finset V) := hu_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv3W).1, hz3_nadj3⟩
    have hv3u : v₃ = u := Finset.mem_singleton.mp hv3_in
    rw [hv3u]; exact hu_eq
  have hI4_sub : ({z₃, w₄₅, w₄₆, w₅₆} : Finset V) ⊆ R.filter (fun z => G.Adj z v₁ ∧ G.Adj z v₂) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz3S5).1,
        hadj_of_miss hz3_miss v₁ hv1Q (by simp [hv13]),
        hadj_of_miss hz3_miss v₂ hv2Q (by simp [hv23])⟩
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw45_in).1,
        hadj_of_miss hw45_miss v₁ hv1Q (by simp [hnot_eq v₁ hv1W v₄ hv4QW, hnot_eq v₁ hv1W v₅ hv5QW]),
        hadj_of_miss hw45_miss v₂ hv2Q (by simp [hnot_eq v₂ hv2W v₄ hv4QW, hnot_eq v₂ hv2W v₅ hv5QW])⟩
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw46_in).1,
        hadj_of_miss hw46_miss v₁ hv1Q (by simp [hnot_eq v₁ hv1W v₄ hv4QW, hnot_eq v₁ hv1W v₆ hv6QW]),
        hadj_of_miss hw46_miss v₂ hv2Q (by simp [hnot_eq v₂ hv2W v₄ hv4QW, hnot_eq v₂ hv2W v₆ hv6QW])⟩
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw56_in).1,
        hadj_of_miss hw56_miss v₁ hv1Q (by simp [hnot_eq v₁ hv1W v₅ hv5QW, hnot_eq v₁ hv1W v₆ hv6QW]),
        hadj_of_miss hw56_miss v₂ hv2Q (by simp [hnot_eq v₂ hv2W v₅ hv5QW, hnot_eq v₂ hv2W v₆ hv6QW])⟩
  have hle3 : (R.filter (fun z => G.Adj z v₁ ∧ G.Adj z v₂)).card ≤ 3 :=
    hα _ (hpair_props v₁ hv1Q v₂ hv2Q hv12).2
  have hge4 : 4 ≤ (R.filter (fun z => G.Adj z v₁ ∧ G.Adj z v₂)).card := by
    have h1 := Finset.card_le_card hI4_sub
    have h4 : ({z₃, w₄₅, w₄₆, w₅₆} : Finset V).card = 4 := by
      simp [hne_z_45, hne_z_46, hne_z_56, hne_45_46, hne_45_56, hne_46_56]
    omega
  omega

/-- **Unified Theorem (Unconditional Tihany `(4, 4)` for `α(G) ≤ 3` at ALL `|V| ∉ {16, 17}`):**
Every finite graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 6`, `χ(G) ≥ 7`, and `|V| ≤ 15 ∨ 18 ≤ |V|`
is unconditionally `(4, 4)`-splittable (only `(K₄, I₄)`-free `|V| ∈ {16, 17}` remain!). -/
theorem tihany_4_4_alpha_le_3_except_16_17 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hnoK7 : ¬ HasClique G 7)
    (hchi7 : ¬ Nonempty (G.Coloring (Fin 6)))
    (hord : Fintype.card V ≤ 15 ∨ 18 ≤ Fintype.card V) :
    IsSplittable G 4 4 := by
  have hcases : Fintype.card V ≤ 12 ∨ Fintype.card V = 13 ∨ Fintype.card V = 14 ∨
                Fintype.card V = 15 ∨ 18 ≤ Fintype.card V := by omega
  rcases hcases with h12 | h13 | h14 | h15 | h18
  · exact tihany_4_4_alpha_le_3_le_12 hα hnoK7 hchi7 h12
  · exact tihany_4_4_alpha_le_3_at_13 hα hnoK7 hchi7 h13
  · exact tihany_4_4_alpha_le_3_at_14_15_and_ge_18 hα hchi7 (Or.inl h14)
  · exact tihany_4_4_alpha_le_3_at_14_15_and_ge_18 hα hchi7 (Or.inr (Or.inl h15))
  · exact tihany_4_4_alpha_le_3_at_14_15_and_ge_18 hα hchi7 (Or.inr (Or.inr h18))

end TihanyThirteen

#print axioms TihanyThirteen.exists_complete_to_K4_of_3col
#print axioms TihanyThirteen.tihany_4_4_alpha_le_3_at_13
#print axioms TihanyThirteen.tihany_4_4_alpha_le_3_except_16_17

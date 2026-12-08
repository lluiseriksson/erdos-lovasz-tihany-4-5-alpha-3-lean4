import TihanyRamsey

/-!
# Sharpness Certificates for `(K₅, I₄)`-Free Chromatic Bounds

This module constructs and verifies two explicit extremal `(K₅, I₃)`-free graphs:
1. `c5JoinC5 : SimpleGraph (Fin 10)` (`C₅ + C₅`), proving `χ = 6`, `ω = 4`, `α = 2` on 10 vertices
   (establishing sharpness of `k5_free_le_9_alpha_le_3_five_colorable`).
2. `ramsey53Graph : SimpleGraph (Fin 13)` (`\overline{C_{13}(1, 5)}`), proving `χ = 7`, `ω = 4`,
   `α = 2` on 13 vertices (establishing sharpness of `k5_free_le_12_alpha_le_3_six_colorable`).

All verifications are fast, purely kernel-checked (`decide`, zero `native_decide`, zero `sorry`).
-/

namespace SharpnessK5

open SimpleGraph TihanyRamsey

def c5JoinC5Adj (a b : Fin 10) : Bool :=
  if a.val < 5 && b.val < 5 then
    let d := (a.val + 5 - b.val) % 5
    d == 1 || d == 4
  else if 5 ≤ a.val && 5 ≤ b.val then
    let d := ((a.val - 5) + 5 - (b.val - 5)) % 5
    d == 1 || d == 4
  else
    true

def c5JoinC5 : SimpleGraph (Fin 10) where
  Adj a b := c5JoinC5Adj a b = true
  symm := ⟨fun a b h => by revert a b h; decide⟩
  loopless := ⟨fun a h => by revert a h; decide⟩

instance : DecidableRel c5JoinC5.Adj := fun a b =>
  inferInstanceAs (Decidable (c5JoinC5Adj a b = true))

/-- Neither `C₅` half of `C₅ + C₅` contains a triangle, so `C₅ + C₅` is `K₅`-free! -/
theorem c5JoinC5_no_K5 : ¬ HasClique c5JoinC5 5 := by
  rintro ⟨S, hcl, hcard⟩
  have hno3_lo : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c → a.val < 5 → b.val < 5 → c.val < 5 →
      ¬ (c5JoinC5.Adj a b ∧ c5JoinC5.Adj a c ∧ c5JoinC5.Adj b c) := by decide
  have hno3_hi : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c → 5 ≤ a.val → 5 ≤ b.val → 5 ≤ c.val →
      ¬ (c5JoinC5.Adj a b ∧ c5JoinC5.Adj a c ∧ c5JoinC5.Adj b c) := by decide
  let Slo := S.filter (fun x : Fin 10 => x.val < 5)
  let Shi := S.filter (fun x : Fin 10 => 5 ≤ x.val)
  have hsum : Slo.card + Shi.card = S.card := by
    have : Shi = S.filter (fun x : Fin 10 => ¬ x.val < 5) := by
      ext x; simp [Shi]
    rw [this]
    exact Finset.card_filter_add_card_filter_not (fun x : Fin 10 => x.val < 5)
  have hor : 3 ≤ Slo.card ∨ 3 ≤ Shi.card := by omega
  rcases hor with hlo | hhi
  · rcases Finset.exists_subset_card_eq hlo with ⟨T, hTS, hTcard⟩
    rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha := Finset.mem_filter.mp (hTS (show a ∈ ({a, b, c} : Finset (Fin 10)) by simp))
    have hb := Finset.mem_filter.mp (hTS (show b ∈ ({a, b, c} : Finset (Fin 10)) by simp))
    have hc := Finset.mem_filter.mp (hTS (show c ∈ ({a, b, c} : Finset (Fin 10)) by simp))
    exact hno3_lo a b c hab hac hbc ha.2 hb.2 hc.2
      ⟨hcl ha.1 hb.1 hab, hcl ha.1 hc.1 hac, hcl hb.1 hc.1 hbc⟩
  · rcases Finset.exists_subset_card_eq hhi with ⟨T, hTS, hTcard⟩
    rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha := Finset.mem_filter.mp (hTS (show a ∈ ({a, b, c} : Finset (Fin 10)) by simp))
    have hb := Finset.mem_filter.mp (hTS (show b ∈ ({a, b, c} : Finset (Fin 10)) by simp))
    have hc := Finset.mem_filter.mp (hTS (show c ∈ ({a, b, c} : Finset (Fin 10)) by simp))
    exact hno3_hi a b c hab hac hbc ha.2 hb.2 hc.2
      ⟨hcl ha.1 hb.1 hab, hcl ha.1 hc.1 hac, hcl hb.1 hc.1 hbc⟩

theorem c5JoinC5_alpha_le_2 : AlphaLe c5JoinC5 2 := by
  intro I hI
  by_contra hgt
  push Not at hgt
  have hall : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      c5JoinC5.Adj a b ∨ c5JoinC5.Adj a c ∨ c5JoinC5.Adj b c := by decide
  rcases Finset.exists_subset_card_eq (show 3 ≤ I.card by omega) with ⟨T, hTI, hTcard⟩
  rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha : a ∈ I := hTI (by simp)
  have hb : b ∈ I := hTI (by simp)
  have hc : c ∈ I := hTI (by simp)
  rcases hall a b c hab hac hbc with h | h | h
  · exact hI ha hb hab h
  · exact hI ha hc hac h
  · exact hI hb hc hbc h

theorem c5JoinC5_not_5_colorable : ¬ Nonempty (c5JoinC5.Coloring (Fin 5)) := by
  intro ⟨c⟩
  have hdisj : ∀ i : Fin 5, ∀ j : Fin 5, c ⟨i.val, by omega⟩ ≠ c ⟨j.val + 5, by omega⟩ := by
    intro i j
    apply c.valid
    revert i j; decide
  have hcard1 : 3 ≤ (Finset.image (fun i : Fin 5 => c ⟨i.val, by omega⟩) Finset.univ).card := by
    by_contra hlt
    push Not at hlt
    have hsum : (Finset.univ : Finset (Fin 5)).card ≤
        ∑ k ∈ Finset.image (fun i : Fin 5 => c ⟨i.val, by omega⟩) Finset.univ,
          (Finset.univ.filter (fun i : Fin 5 => c ⟨i.val, by omega⟩ = k)).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card; intro i _
        exact Finset.mem_biUnion.mpr ⟨c ⟨i.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i),
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hle2 : ∀ k ∈ Finset.image (fun i : Fin 5 => c ⟨i.val, by omega⟩) Finset.univ,
        (Finset.univ.filter (fun i : Fin 5 => c ⟨i.val, by omega⟩ = k)).card ≤ 2 := by
      intro k _
      let S : Finset (Fin 10) := (Finset.univ.filter (fun i : Fin 5 => c ⟨i.val, by omega⟩ = k)).map
        ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hS : S.card ≤ 2 := c5JoinC5_alpha_le_2 S (by
        intro x hx y hy hxy hadj
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact c.valid hadj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
      simpa [S] using hS
    have hbound := le_trans hsum (Finset.sum_le_card_nsmul _ _ 2 hle2)
    simp at hbound; omega
  have hcard2 : 3 ≤ (Finset.image (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩) Finset.univ).card := by
    by_contra hlt
    push Not at hlt
    have hsum : (Finset.univ : Finset (Fin 5)).card ≤
        ∑ k ∈ Finset.image (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩) Finset.univ,
          (Finset.univ.filter (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩ = k)).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card; intro j _
        exact Finset.mem_biUnion.mpr ⟨c ⟨j.val + 5, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro j h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hle2 : ∀ k ∈ Finset.image (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩) Finset.univ,
        (Finset.univ.filter (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩ = k)).card ≤ 2 := by
      intro k _
      let S : Finset (Fin 10) := (Finset.univ.filter (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩ = k)).map
        ⟨fun j => ⟨j.val + 5, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hS : S.card ≤ 2 := c5JoinC5_alpha_le_2 S (by
        intro x hx y hy hxy hadj
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        exact c.valid hadj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
      simpa [S] using hS
    have hbound := le_trans hsum (Finset.sum_le_card_nsmul _ _ 2 hle2)
    simp at hbound; omega
  have hdisj_img : Disjoint
      (Finset.image (fun i : Fin 5 => c ⟨i.val, by omega⟩) Finset.univ)
      (Finset.image (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨j, _, hj⟩
    exact hdisj i j hj.symm
  have hunion := Finset.card_le_univ
    (Finset.image (fun i : Fin 5 => c ⟨i.val, by omega⟩) Finset.univ ∪
     Finset.image (fun j : Fin 5 => c ⟨j.val + 5, by omega⟩) Finset.univ)
  rw [Finset.card_union_of_disjoint hdisj_img, Fintype.card_fin] at hunion
  omega

theorem c5JoinC5_six_colorable : Nonempty (c5JoinC5.Coloring (Fin 6)) := by
  let f : Fin 10 → Fin 6 := fun v =>
    match v.val with
    | 0 => 0 | 2 => 0 | 1 => 1 | 3 => 1 | 4 => 2
    | 5 => 3 | 7 => 3 | 6 => 4 | 8 => 4 | _ => 5
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro a b h; revert a b h; decide

/-- The unique Ramsey `(K₅, I₃)`-free graph on 13 vertices: `\overline{C_{13}(1, 5)}`. -/
def ramsey53Adj (a b : Fin 13) : Bool :=
  let d := (a.val + 13 - b.val) % 13
  d == 2 || d == 3 || d == 4 || d == 6 || d == 7 || d == 9 || d == 10 || d == 11

def ramsey53Graph : SimpleGraph (Fin 13) where
  Adj a b := ramsey53Adj a b = true
  symm := ⟨fun a b h => by revert a b h; decide⟩
  loopless := ⟨fun a h => by revert a h; decide⟩

instance : DecidableRel ramsey53Graph.Adj := fun a b =>
  inferInstanceAs (Decidable (ramsey53Adj a b = true))

/-- The 8 neighbors of `0` in `ramsey53Graph`, indexed by `Fin 8`. -/
def r53Nbr0 (i : Fin 8) : Fin 13 :=
  match i.val with
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 7 | 5 => 9 | 6 => 10 | _ => 11

/-- Fast `K₅`-freeness proof: by vertex-transitivity, reduce to `N(0)` (8 vertices). -/
theorem ramsey53Graph_no_K5 : ¬ HasClique ramsey53Graph 5 := by
  rintro ⟨S, hcl, hcard⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hS_ne with ⟨u, hu⟩
  let S' := S.image (fun x => x - u)
  have hS'card : S'.card = 5 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (· + u) h), hcard]
  have h0_mem : (0 : Fin 13) ∈ S' := Finset.mem_image.mpr ⟨u, hu, sub_self u⟩
  have htrans : ∀ (w x y : Fin 13), ramsey53Graph.Adj x y → ramsey53Graph.Adj (x - w) (y - w) := by
    decide
  have hS'cl : ramsey53Graph.IsClique (S' : Set (Fin 13)) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    exact htrans u a b (hcl ha hb (fun h => hxy (by rw [h])))
  set T := S'.erase 0
  have hTcard : T.card = 4 := by rw [Finset.card_erase_of_mem h0_mem, hS'card]
  have hsurj : ∀ x : Fin 13, ramsey53Graph.Adj 0 x → ∃ i : Fin 8, r53Nbr0 i = x := by decide
  have hinj : Function.Injective r53Nbr0 := by decide
  have hnoK4 : ∀ i j k l : Fin 8, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ (ramsey53Graph.Adj (r53Nbr0 i) (r53Nbr0 j) ∧
         ramsey53Graph.Adj (r53Nbr0 i) (r53Nbr0 k) ∧
         ramsey53Graph.Adj (r53Nbr0 i) (r53Nbr0 l) ∧
         ramsey53Graph.Adj (r53Nbr0 j) (r53Nbr0 k) ∧
         ramsey53Graph.Adj (r53Nbr0 j) (r53Nbr0 l) ∧
         ramsey53Graph.Adj (r53Nbr0 k) (r53Nbr0 l)) := by decide
  let Tidx : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => r53Nbr0 i ∈ T)
  have hTidx_card : Tidx.card = 4 := by
    have himg : Tidx.image r53Nbr0 = T := by
      ext x; simp only [Finset.mem_image, Tidx, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hx0 := Finset.mem_erase.mp hx
        rcases hsurj x (hS'cl h0_mem hx0.2 hx0.1.symm) with ⟨i, rfl⟩
        exact ⟨i, hx, rfl⟩
    rw [← hTcard, ← himg, Finset.card_image_of_injective _ hinj]
  rcases Finset.card_eq_four.mp hTidx_card with ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, hTidx_eq⟩
  have hi : r53Nbr0 i ∈ S' := Finset.mem_of_mem_erase (Finset.mem_filter.mp (show i ∈ Tidx by rw [hTidx_eq]; simp)).2
  have hj : r53Nbr0 j ∈ S' := Finset.mem_of_mem_erase (Finset.mem_filter.mp (show j ∈ Tidx by rw [hTidx_eq]; simp)).2
  have hk : r53Nbr0 k ∈ S' := Finset.mem_of_mem_erase (Finset.mem_filter.mp (show k ∈ Tidx by rw [hTidx_eq]; simp)).2
  have hl : r53Nbr0 l ∈ S' := Finset.mem_of_mem_erase (Finset.mem_filter.mp (show l ∈ Tidx by rw [hTidx_eq]; simp)).2
  exact hnoK4 i j k l hij hik hil hjk hjl hkl
    ⟨hS'cl hi hj (fun h => hij (hinj h)),
     hS'cl hi hk (fun h => hik (hinj h)),
     hS'cl hi hl (fun h => hil (hinj h)),
     hS'cl hj hk (fun h => hjk (hinj h)),
     hS'cl hj hl (fun h => hjl (hinj h)),
     hS'cl hk hl (fun h => hkl (hinj h))⟩

theorem ramsey53Graph_alpha_le_2 : AlphaLe ramsey53Graph 2 := by
  intro I hI
  by_contra hgt
  push Not at hgt
  have hall : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c →
      ramsey53Graph.Adj a b ∨ ramsey53Graph.Adj a c ∨ ramsey53Graph.Adj b c := by decide
  rcases Finset.exists_subset_card_eq (show 3 ≤ I.card by omega) with ⟨T, hTI, hTcard⟩
  rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha : a ∈ I := hTI (by simp)
  have hb : b ∈ I := hTI (by simp)
  have hc : c ∈ I := hTI (by simp)
  rcases hall a b c hab hac hbc with h | h | h
  · exact hI ha hb hab h
  · exact hI ha hc hac h
  · exact hI hb hc hbc h

theorem ramsey53Graph_not_6_colorable : ¬ Nonempty (ramsey53Graph.Coloring (Fin 6)) := by
  apply not_colorable_of_alpha_mul_lt ramsey53Graph_alpha_le_2
  simp

theorem ramsey53Graph_seven_colorable : Nonempty (ramsey53Graph.Coloring (Fin 7)) := by
  let f : Fin 13 → Fin 7 := fun v => ⟨v.val / 2, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro a b h; revert a b h; decide

end SharpnessK5

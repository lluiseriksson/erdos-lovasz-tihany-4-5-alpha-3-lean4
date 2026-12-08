import TihanySixteen

/-!
# Sharpness of the `(K₄, I₄)`-Free Chromatic Ceiling via the Paley Graph `QR(17)`

Constructs the Paley graph `paley17 : SimpleGraph (Fin 17)` and proves completely
from first principles (zero `native_decide`, zero brute-force `17⁴` enumeration):
- `paley17_no_K4`: `¬ HasClique paley17 4` (via translation invariance + `8³` triangle-freeness of `N(0)`),
- `paley17_alpha_le_3`: `AlphaLe paley17 3` (via the self-complementarity isomorphism `x ↦ 3 * x mod 17`),
- `paley17_not_5_colorable`: `¬ Nonempty (paley17.Coloring (Fin 5))` (via `3 * 5 = 15 < 17`),
- `paley17_six_colorable`: `Nonempty (paley17.Coloring (Fin 6))` (from `k4_free_alpha_le_3_six_colorable`),
- `paley17_k4_free_alpha_le_3_chi_eq_6`: exact sharpness certificate `max { χ(G) | ω ≤ 3, α ≤ 3 } = 6`.
-/

namespace PaleySharpness

open SimpleGraph Finset TihanyRamsey TihanySixteen

section DecidableCore

/-- Quadratic-residue adjacency predicate on `Fin 17`:
`a ~ b` iff `(a - b) mod 17 ∈ {1, 2, 4, 8, 9, 13, 15, 16}`. -/
def qr17Bool (a b : Fin 17) : Bool :=
  let d := (a.1 + 17 - b.1) % 17
  d == 1 || d == 2 || d == 4 || d == 8 || d == 9 || d == 13 || d == 15 || d == 16

/-- The 8 nonzero quadratic residues modulo 17. -/
def qr17Res (i : Fin 8) : Fin 17 :=
  match i.1 with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 9
  | 5 => 13
  | 6 => 15
  | _ => 16

private lemma qr17Bool_symm : ∀ a b : Fin 17, qr17Bool a b = qr17Bool b a := by decide

private lemma qr17Bool_irrefl : ∀ a : Fin 17, qr17Bool a a = false := by decide

private lemma qr17Bool_sub_eq (a b c : Fin 17) :
    qr17Bool (b - a) (c - a) = qr17Bool b c := by
  have hd : ((b - a).1 + 17 - (c - a).1) % 17 = (b.1 + 17 - c.1) % 17 := by
    have hb : (b - a).1 = (b.1 + (17 - a.1)) % 17 := by
      simp [Fin.val_sub, Nat.add_comm]
    have hc : (c - a).1 = (c.1 + (17 - a.1)) % 17 := by
      simp [Fin.val_sub, Nat.add_comm]
    rw [hb, hc]
    omega
  simp only [qr17Bool, hd]

private lemma qr17_zero_iff : ∀ x : Fin 17,
    qr17Bool 0 x = true ↔ ∃ i : Fin 8, qr17Res i = x := by decide

private lemma qr17_zero_no_K3 : ∀ i j k : Fin 8,
    !(qr17Bool (qr17Res i) (qr17Res j) &&
      qr17Bool (qr17Res i) (qr17Res k) &&
      qr17Bool (qr17Res j) (qr17Res k)) = true := by decide

private lemma qr17Bool_mul3_compl : ∀ a b : Fin 17,
    a ≠ b → (qr17Bool a b = false ↔ qr17Bool (3 * a) (3 * b) = true) := by decide

private lemma mul3_inj_fin17 : ∀ a b : Fin 17, 3 * a = 3 * b → a = b := by decide

end DecidableCore

/-- The Paley graph `QR(17)` on `Fin 17`. -/
def paley17 : SimpleGraph (Fin 17) where
  Adj a b := qr17Bool a b = true
  symm := ⟨fun a b h => by rw [qr17Bool_symm]; exact h⟩
  loopless := ⟨fun a h => by rw [qr17Bool_irrefl] at h; exact Bool.false_ne_true h⟩

/-- `QR(17)` is `K₄`-free (`ω(QR(17)) ≤ 3`). -/
theorem paley17_no_K4 : ¬ HasClique paley17 4 := by
  rintro ⟨S, hSclq, hS4⟩
  rcases Finset.card_eq_four.mp hS4 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  have eab : qr17Bool a b = true := hSclq (by simp) (by simp) hab
  have eac : qr17Bool a c = true := hSclq (by simp) (by simp) hac
  have ead : qr17Bool a d = true := hSclq (by simp) (by simp) had
  have ebc : qr17Bool b c = true := hSclq (by simp) (by simp) hbc
  have ebd : qr17Bool b d = true := hSclq (by simp) (by simp) hbd
  have ecd : qr17Bool c d = true := hSclq (by simp) (by simp) hcd
  have h0b : qr17Bool 0 (b - a) = true := by
    have := qr17Bool_sub_eq a a b; simpa [sub_self] using this.trans eab
  have h0c : qr17Bool 0 (c - a) = true := by
    have := qr17Bool_sub_eq a a c; simpa [sub_self] using this.trans eac
  have h0d : qr17Bool 0 (d - a) = true := by
    have := qr17Bool_sub_eq a a d; simpa [sub_self] using this.trans ead
  have hbc' : qr17Bool (b - a) (c - a) = true := (qr17Bool_sub_eq a b c).trans ebc
  have hbd' : qr17Bool (b - a) (d - a) = true := (qr17Bool_sub_eq a b d).trans ebd
  have hcd' : qr17Bool (c - a) (d - a) = true := (qr17Bool_sub_eq a c d).trans ecd
  rcases (qr17_zero_iff (b - a)).mp h0b with ⟨i, hi⟩
  rcases (qr17_zero_iff (c - a)).mp h0c with ⟨j, hj⟩
  rcases (qr17_zero_iff (d - a)).mp h0d with ⟨k, hk⟩
  rw [← hi, ← hj] at hbc'
  rw [← hi, ← hk] at hbd'
  rw [← hj, ← hk] at hcd'
  have hno := qr17_zero_no_K3 i j k
  rw [hbc', hbd', hcd'] at hno
  exact Bool.false_ne_true hno

/-- `QR(17)` has independence number at most `3` (`α(QR(17)) ≤ 3`), via self-complementarity `x ↦ 3 * x`. -/
theorem paley17_alpha_le_3 : AlphaLe paley17 3 := by
  intro I hI
  by_contra hgt
  have hge4 : 4 ≤ I.card := by omega
  rcases Finset.exists_subset_card_eq hge4 with ⟨T, hTI, hT4⟩
  let f : Fin 17 → Fin 17 := fun x => 3 * x
  have hf_inj : Function.Injective f := fun a b h => mul3_inj_fin17 a b h
  apply paley17_no_K4
  refine ⟨T.image f, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg f h)
    have hna : ¬ paley17.Adj a b := hI (hTI ha) (hTI hb) hab
    have hbf : qr17Bool a b = false := Bool.eq_false_iff.mpr hna
    exact (qr17Bool_mul3_compl a b hab).mp hbf
  · rw [Finset.card_image_of_injective _ hf_inj, hT4]

/-- `QR(17)` is NOT `5`-colorable (`χ(QR(17)) ≥ 6`), since `3 * 5 = 15 < 17`. -/
theorem paley17_not_5_colorable : ¬ Nonempty (paley17.Coloring (Fin 5)) := by
  apply not_colorable_of_alpha_mul_lt paley17_alpha_le_3
  rw [Fintype.card_fin]
  omega

/-- `QR(17)` IS `6`-colorable (`χ(QR(17)) ≤ 6`), by our universal `(K₄, I₄)`-free theorem. -/
theorem paley17_six_colorable : Nonempty (paley17.Coloring (Fin 6)) :=
  k4_free_alpha_le_3_six_colorable paley17_alpha_le_3 paley17_no_K4

/-- **Exact Sharpness Certificate (`χ(QR(17)) = 6`):**
`QR(17)` is a `(K₄, I₄)`-free graph whose chromatic number is exactly `6`. -/
theorem paley17_k4_free_alpha_le_3_chi_eq_6 :
    AlphaLe paley17 3 ∧ ¬ HasClique paley17 4 ∧
    ¬ Nonempty (paley17.Coloring (Fin 5)) ∧ Nonempty (paley17.Coloring (Fin 6)) :=
  ⟨paley17_alpha_le_3, paley17_no_K4, paley17_not_5_colorable, paley17_six_colorable⟩

end PaleySharpness

#print axioms PaleySharpness.paley17_no_K4
#print axioms PaleySharpness.paley17_alpha_le_3
#print axioms PaleySharpness.paley17_not_5_colorable
#print axioms PaleySharpness.paley17_six_colorable
#print axioms PaleySharpness.paley17_k4_free_alpha_le_3_chi_eq_6

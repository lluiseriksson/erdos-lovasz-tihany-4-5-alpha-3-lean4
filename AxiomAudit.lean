import PaleySharpness

/-!
# Independent Axiom Audit for Erdős–Lovász–Tihany `(4, 4)` (`α(G) ≤ 3`)

Verifies that every headline theorem in the formalization depends strictly on
the three standard Lean 4 / Mathlib axioms `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx` and zero `Lean.ofReduceBool` / `native_decide`.
-/

-- 1. Main Unconditional Erdős–Lovász–Tihany (4, 4) Theorem (α(G) ≤ 3)
#print axioms TihanySixteen.tihany_4_4_of_alpha_le_3

-- 2. Universal Sharp Chromatic Ceiling for (K₄, I₄)-Free Graphs (χ(G) ≤ 6)
#print axioms TihanySixteen.k4_free_alpha_le_3_six_colorable
#print axioms PaleySharpness.paley17_k4_free_alpha_le_3_chi_eq_6

-- 3. Order-Stratified Coloring Engines (n = 10, 13, 16, 17)
#print axioms TihanySixteen.k4_free_10_alpha_le_3_four_colorable
#print axioms TihanySixteen.k4_free_13_alpha_le_3_five_colorable
#print axioms TihanySixteen.k4_free_16_alpha_le_3_six_colorable
#print axioms TihanySeventeen.k4_free_17_six_colorable

-- 4. Standalone Classical Infrastructure (Tutte–Berge, Gallai–Edmonds, Gallai 1963, Ramsey)
#print axioms GallaiEdmonds.exists_tutte_berge_barrier
#print axioms GallaiEdmonds.exists_gallai_barrier
#print axioms GallaiCritical.gallai_card_ge_of_critical_connected_compl
#print axioms GallaiCritical.gallai_join_of_critical_le
#print axioms TihanyRamsey.ramsey_3_3
#print axioms TihanyRamsey.ramsey_3_4
#print axioms TihanyRamsey.ramsey_4_4

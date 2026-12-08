import TihanyFourFive
import SharpnessK5

/-!
# Strict Kernel Axiom Audit for the `(4, 5)` / `α ≤ 2` / `(K₅, I₄)`-Free Suite

Every theorem must depend strictly on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms TihanyAlphaTwo.tihany_all_of_alpha_le_2
#print axioms TihanyThreeSmall.tihany_3_3_of_alpha_le_3
#print axioms TihanyThreeSmall.tihany_3_4_of_alpha_le_3
#print axioms TihanyK5Free.ramsey_5_3
#print axioms TihanyK5Free.k5_free_le_10_not_five_colorable_is_c5_join_c5
#print axioms TihanyK5Free.k5_free_le_9_alpha_le_3_five_colorable
#print axioms TihanyK5Free.k5_free_le_12_alpha_le_3_six_colorable
#print axioms TihanyK5Free.k5_free_13_alpha_le_3_not_six_colorable_alpha_le_2
#print axioms TihanyK5Free.k5_free_i3_free_13_sub10_five_colorable
#print axioms TihanyK5Free.k5_free_le_16_alpha_le_3_seven_colorable
#print axioms TihanyK5Free.k5_free_le_19_alpha_le_3_eight_colorable
#print axioms TihanyFourFive.tihany_4_t_large_of_alpha_le_3
#print axioms TihanyFourFive.tihany_4_5_of_alpha_le_3
#print axioms TihanyFourFive.tihany_4_6_of_alpha_le_3_except_18_19
#print axioms TihanyFourFive.tihany_5_5_of_alpha_le_3_reduction
#print axioms SharpnessK5.c5JoinC5_no_K5
#print axioms SharpnessK5.c5JoinC5_alpha_le_2
#print axioms SharpnessK5.c5JoinC5_not_5_colorable
#print axioms SharpnessK5.c5JoinC5_six_colorable
#print axioms SharpnessK5.ramsey53Graph_no_K5
#print axioms SharpnessK5.ramsey53Graph_alpha_le_2
#print axioms SharpnessK5.ramsey53Graph_not_6_colorable
#print axioms SharpnessK5.ramsey53Graph_seven_colorable

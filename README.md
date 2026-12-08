# Erdős–Lovász–Tihany Conjecture `(4, 5)` for `α(G) ≤ 3`, All `(s, t)` for `α(G) ≤ 2`, and `(K₅, I₄)`-Free Chromatic Rigidity in Lean 4

[![Lean 4.31.0](https://img.shields.io/badge/Lean-4.31.0-blue.svg)](https://lean-lang.org/)
[![Mathlib v4.31.0](https://img.shields.io/badge/Mathlib-v4.31.0-informational.svg)](https://github.com/leanprover-community/mathlib4)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Companion Paper (ARR-2026-46S8X3NY7391MBKW):** [Erdős–Lovász–Tihany `(4, 4)` for `α(G) ≤ 3` & Sharp `(K₄, I₄)`-Free `χ ≤ 6`](https://airr.science/papers/ARR-2026-46S8X3NY7391MBKW/)

## Verified Main Theorems (0 `sorry`, 0 `native_decide`, Standard Axioms Only)

Every theorem in this repository is kernel-verified in **Lean 4.31.0 + Mathlib v4.31.0** with axioms strictly limited to `[propext, Classical.choice, Quot.sound]`:

1. **`TihanyAlphaTwo.tihany_all_of_alpha_le_2`** *(First Lean 4 + Mathlib formalization of Balogh–Kostochka–Prince–Stiebitz 2009)*: For **all** integers `s, t ≥ 2`, every finite simple graph `G` with `α(G) ≤ 2`, `ω(G) < s + t - 1`, and `χ(G) ≥ s + t - 1` is `(s, t)`-splittable — proved via an elementary five-line Book proof using Gallai's theorem and the non-neighborhood clique dichotomy at `|V| = 2k - 1`.
2. **`TihanyK5Free` (Chromatic Rigidity Hierarchy for `(K₅, I₄)`-Free Graphs — 100% computer-free):**
   - `ramsey_5_3`: `R(5, 3) ≤ 14`.
   - `k5_free_le_9_alpha_le_3_five_colorable`: `|V| ≤ 9 ⇒ χ(G) ≤ 5` (sharp via `C₅ + C₅` on `Fin 10`).
   - `k5_free_le_10_not_five_colorable_is_c5_join_c5`: Exact uniqueness `G ≅ C₅ + C₅` at `|V| ≤ 10, χ ≥ 6`.
   - `k5_free_le_12_alpha_le_3_six_colorable`: `|V| ≤ 12 ⇒ χ(G) ≤ 6` (sharp via `\overline{C_{13}(1, 5)}` on `Fin 13`).
   - `k5_free_13_alpha_le_3_not_six_colorable_alpha_le_2`: **13-Vertex Rigidity Theorem** (`|V| = 13, χ ≥ 7 ⇒ α(H) ≤ 2` and `8`-regular).
   - `k5_free_i3_free_13_sub10_five_colorable`: **Double-Counting Obstruction (`20 ≤ 12`)** proving every `10`-vertex induced subgraph of a `(K₅, I₃)`-free `13`-vertex graph is `5`-colorable.
   - `k5_free_le_16_alpha_le_3_seven_colorable`: `|V| ≤ 16 ⇒ χ(G) ≤ 7` (via pigeonhole `3 · 5 = 15 > 13`).
   - `k5_free_le_19_alpha_le_3_eight_colorable`: `|V| ≤ 19 ⇒ χ(G) ≤ 8`.
3. **`TihanyFourFive.tihany_4_5_of_alpha_le_3`** *(Unconditional `(4, 5)` for `α(G) ≤ 3`)*: Every finite simple graph `G` with `α(G) ≤ 3`, `ω(G) ≤ 7`, and `χ(G) ≥ 8` is `(4, 5)`-splittable (along with unconditional `tihany_3_3_of_alpha_le_3`, `tihany_3_4_of_alpha_le_3`, and the universal large-order theorem `tihany_4_t_large_of_alpha_le_3` for all `t ≥ 4` and `|V| ≥ 3t + 2`).
4. **`TihanyFourFive.tihany_4_6_of_alpha_le_3_except_18_19` & `tihany_5_5_of_alpha_le_3_reduction`**: Exact reductions of `(4, 6)` to strictly two residual `(K₆, I₄)`-free orders `|V| ∈ {18, 19}` (resolving `|V| = 17` unconditionally via `14`-vertex cone rigidity `K₁ + B₁₃` + `tihany_all_of_alpha_le_2`) and of `(5, 5)` to `|V| = 17` (with a `K₅`) or `(K₅, I₄)`-free orders `|V| ≥ 20`.
5. **`SharpnessK5.lean`**: Explicit kernel-verified constructions of `C₅ + C₅` (`Fin 10`, `χ = 6`) and `\overline{C_{13}(1, 5)}` (`Fin 13`, `χ = 7`).

## Repository Layout (`21` Lean Modules, `18,349` Lines)

- **New modules (`6` files, `3,499` lines):** `TihanyAlphaTwo.lean`, `TihanyThreeSmall.lean`, `TihanyK5Free.lean`, `TihanyFourFive.lean`, `SharpnessK5.lean`, `AxiomAudit45.lean`.
- **Reused verified foundation (`15` files, `14,850` lines):** `TihanyRamsey.lean`, `TihanyBookColoring.lean`, `TihanyNineAndFifteen.lean`, `TihanyJoinSplit.lean`, `GallaiEdmonds.lean`, `GallaiCritical.lean`, `TihanySmall.lean`, `TihanyThirteen.lean`, `TihanyTen.lean`, `TihanyDeg78.lean`, `TihanyDeg6.lean`, `TihanySeventeen.lean`, `TihanySixteen.lean`, `PaleySharpness.lean`, `AxiomAudit.lean`.
- **Manuscript (`paper/`):** `paper/paper.tex`, `paper/references.bib`, `paper/paper.pdf`.

## Reproducing the Verification

```bash
lake build TihanyAlphaTwo TihanyThreeSmall TihanyK5Free TihanyFourFive SharpnessK5 AxiomAudit45
lake env lean AxiomAudit45.lean
```

## AI-Assisted Development Disclosure

The proofs and Lean 4 formalization were developed by Lluis Eriksson with interactive mathematical and proof-engineering assistance from Google Antigravity. Every theorem is independently verified by the Lean 4.31.0 kernel without trusted oracles or `native_decide`.

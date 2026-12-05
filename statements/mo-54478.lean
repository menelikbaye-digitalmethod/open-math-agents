import Mathlib

/-!
# A G-delta set of measure zero containing the rationals (MathOverflow 54478)

Order the rationals as a sequence `r_1, r_2, ...` (a surjection `r : ℕ+ → ℚ`) and, for each
`n ≥ 1`, put `O_n = ⋃_{k ≥ 1} (r_k - 2^{-(k+n)}, r_k + 2^{-(k+n)})`.
The question states: each `O_n` is open with measure less than `2^{-n+1}`, and
`O = ⋂_{n ≥ 1} O_n` is a G-delta set of measure `0` containing the rationals.

Formalized here: for every enumeration `r` of `ℚ` indexed by `ℕ+`, each `O_n` is open with
Lebesgue measure at most `2^{-n+1}` (the question says strictly less than; only the weaker
non-strict bound is formalized), and `O` is a G-delta set of Lebesgue measure `0` that contains
every rational. The remaining parts of the question (uncountability of `O`, the approximation
properties of points of `O \ ℚ`, dependence on the ordering) are NOT formalized.

Source: https://mathoverflow.net/questions/54478

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_54478

theorem main : ∀ r : ℕ+ → ℚ, Function.Surjective r →
    let O : ℕ+ → Set ℝ := fun n => ⋃ k : ℕ+,
      Set.Ioo ((r k : ℝ) - (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))
        ((r k : ℝ) + (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))
    (∀ n : ℕ+, IsOpen (O n) ∧
        MeasureTheory.volume (O n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ))) ∧
      IsGδ (⋂ n : ℕ+, O n) ∧ MeasureTheory.volume (⋂ n : ℕ+, O n) = 0 ∧
      (∀ x : ℚ, (x : ℝ) ∈ ⋂ n : ℕ+, O n) := by sorry

end OMA.S_mo_54478

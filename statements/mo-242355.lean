import Mathlib

open MeasureTheory

/-!
# Density of convolution (MathOverflow 242355)

For i.i.d. random variables `X_i` uniformly distributed on a measurable, symmetric
set `A ⊆ [-1, 1]` of positive Lebesgue measure, `density A n` is the probability
density function `g_n` of `X_1 + ... + X_n`.

We record:
1. `g_2(0) = |A|⁻¹`, and for every `k ≥ 1`, `g_{2k}(0) ≥ 1 / (2k)` (in particular `g_4(0) ≥ 1 / 4`).
2. There exists a measurable symmetric set `A ⊆ [-1, 1]` with `|A| = 1 / 4` such that
   `g_1(0) = 0` and `g_3(0) = 0`.
-/

namespace OMA.S_mo_242355

/-- The uniform probability density function on `A`. -/
noncomputable def densityOne (A : Set ℝ) : ℝ → ℝ :=
  A.indicator fun _ => (volume A).toReal⁻¹

/-- The `n`-fold convolution density `g_n` of the uniform distribution on `A`. -/
noncomputable def density (A : Set ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => densityOne A
  | n + 2 => fun x => ∫ y, density A (n + 1) y * densityOne A (x - y)

/-- Lower bounds on `g_{2k}(0)` (including `g_2(0) = |A|⁻¹` and `g_4(0) ≥ 1/4`), together
with a symmetric set of measure `1/4` achieving `g_1(0) = g_3(0) = 0`. -/
theorem main :
    (∀ (A : Set ℝ), MeasurableSet A → A ⊆ Set.Icc (-1 : ℝ) 1 →
      (∀ x, x ∈ A → -x ∈ A) → 0 < (volume A).toReal →
      density A 2 0 = (volume A).toReal⁻¹ ∧
      (∀ k : ℕ, 1 ≤ k → (1 : ℝ) / (2 * k) ≤ density A (2 * k) 0)) ∧
    (∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Set.Icc (-1 : ℝ) 1 ∧
      (∀ x, x ∈ A → -x ∈ A) ∧ (volume A).toReal = 1 / 4 ∧
      density A 1 0 = 0 ∧ density A 3 0 = 0) := by
  sorry

end OMA.S_mo_242355

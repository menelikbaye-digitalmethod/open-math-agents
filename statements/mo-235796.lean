import Mathlib

/-!
# Condition for `f ∈ H^{1/2} ∩ C^0`

Source: https://mathoverflow.net/questions/235796 (user3453438, 9 April 2016).

For a continuous `1`-periodic function `f : ℝ → ℂ` (modeling `f ∈ C^0(S^1)` with `S^1 = ℝ/ℤ`),
its `k`-th Fourier coefficient is `f̂(k) = ∫ x in 0..1, f x * exp (-2π i k x)`, and `f` belongs
to the fractional Sobolev space `H^{1/2}(S^1)` if `∑_{k : ℤ} (1 + |k|) ‖f̂(k)‖^2 < ∞`.

This file states:
1. The exact Fejér integral `∫ x in (0, π), sin(n x)^2 / sin(x)^2 = π * n` for all `n : ℕ`
   (directly resolving the sub-question in the post).
2. The exact Douglas–Sobolev identity in `ℝ≥0∞`:
   `∫⁻ x in (0, 1], ∫⁻ y in (0, 1], ofReal (‖f x - f y‖^2 / sin(π(x - y))^2) = 4 * ∑' k : ℤ, ofReal (|k| * ‖f̂(k)‖^2)`.
3. The full characterization: for every continuous `1`-periodic `f : ℝ → ℂ`,
   `f ∈ H^{1/2}(S^1)` if and only if the Douglas double integral is finite.
-/

open scoped ENNReal

namespace OMA.S_mo_235796

/-- The `k`-th Fourier coefficient of a `1`-periodic function `f : ℝ → ℂ`. -/
noncomputable def fourierHat (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- Membership of a `1`-periodic function `f : ℝ → ℂ` in the fractional Sobolev space `H^{1/2}(S^1)`. -/
def InH12 (f : ℝ → ℂ) : Prop :=
  Summable fun k : ℤ => (1 + |(k : ℝ)|) * ‖fourierHat f k‖ ^ 2

/-- The Douglas–Sobolev double integral `∬_{S^1 × S^1} |f(x) - f(y)|^2 / sin^2(π(x - y)) dx dy`. -/
noncomputable def douglasIntegral (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioc (0 : ℝ) 1, ∫⁻ y in Set.Ioc (0 : ℝ) 1,
    ENNReal.ofReal (‖f x - f y‖ ^ 2 / (Real.sin (Real.pi * (x - y))) ^ 2)

/-- Exact Fejér integral, Douglas–Sobolev identity, and `H^{1/2}(S^1) ∩ C^0(S^1)` characterization. -/
theorem main :
    (∀ n : ℕ,
      ∫ x in Set.Ioo (0 : ℝ) Real.pi, (Real.sin ((n : ℝ) * x)) ^ 2 / (Real.sin x) ^ 2 =
        Real.pi * (n : ℝ)) ∧
    (∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
      douglasIntegral f =
        4 * ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| * ‖fourierHat f k‖ ^ 2)) ∧
    (∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
      (InH12 f ↔ douglasIntegral f < ⊤)) := by
  sorry

end OMA.S_mo_235796

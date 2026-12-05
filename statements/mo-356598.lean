import Mathlib

/-!
# Find distribution that minimises a function of its moments

Source: https://mathoverflow.net/questions/356598
Credit: @marcusbuffett

Question (MathOverflow 356598, 2020). Let `f` be a probability density function on the positive
half-line with `n`-th (non-centred) moment `x_n`, and with fixed positive mean `x_1 = a`. How can
one find the density `f` that minimises
`(x_3 + x_1^3 - 2 x_1 x_2) / (x_2 - x_1^2)^2`?

The answers on MathOverflow show that no density minimises this quantity: under the mean
constraint it is always strictly larger than `1 / a`, and `1 / a` is its infimum (it is
approached by densities concentrated near two points `0` and `2a`).

`main` states this: for every `a > 0`, every admissible density has ratio `> 1/a`, and for every
`ε > 0` some admissible density has ratio `< 1/a + ε`. In particular no admissible density
attains the infimum, so there is no minimiser.

Conventions:
* A density is a measurable function `f : ℝ → ℝ` with `f ≥ 0`, `f = 0` on `(-∞, 0]` (the
  distribution lives on the positive half-line) and `∫ f = 1`. The moments
  `x_k = ∫ x^k f(x) dx` are Bochner integrals over `ℝ`, and `x_1, x_2, x_3` are required to exist
  (the functions `x^k f(x)`, `k ≤ 3`, are integrable).
-/

namespace OMA.S_mo_356598

open MeasureTheory

/-- The `k`-th moment `∫ x^k f(x) dx`. -/
noncomputable def moment (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x, x ^ k * f x

/-- `f` is a probability density on the positive half-line, with finite moments up to order
`3` and mean `a`. -/
def IsDensityWithMean (a : ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ≤ 0 → f x = 0) ∧ (∫ x, f x) = 1 ∧
    (∀ k ≤ 3, Integrable fun x => x ^ k * f x) ∧ moment f 1 = a

/-- The quantity `(x_3 + x_1^3 - 2 x_1 x_2) / (x_2 - x_1^2)^2` to be minimised. -/
noncomputable def ratio (f : ℝ → ℝ) : ℝ :=
  (moment f 3 + moment f 1 ^ 3 - 2 * moment f 1 * moment f 2) / (moment f 2 - moment f 1 ^ 2) ^ 2

/-- For mean `a > 0`, the ratio is always `> 1/a` and gets arbitrarily close to `1/a`: its
infimum is `1/a` and no density minimises it. -/
theorem main : ∀ a : ℝ, 0 < a →
    (∀ f : ℝ → ℝ, IsDensityWithMean a f → 1 / a < ratio f) ∧
      ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsDensityWithMean a f ∧ ratio f < 1 / a + ε := by
  sorry

end OMA.S_mo_356598

import Mathlib

/-!
# MO 336986: a contour integral giving a sum of exponentials

Source: https://mathoverflow.net/questions/336986
Credit: @antonumias24-tech

The question. With `j² = -1` and nonnegative reals `a_1, …, a_n`, a paper defines
`pdf(I) = e^I ∏ᵢ (-j aᵢ) ∫ dk/(2π) e^{jk(e^I - 1)} / ∏ᵢ (k - j aᵢ)` and states that, when the `aᵢ`
are all different, closing the contour in the upper half plane gives
`pdf(I) = (∏ᵢ aᵢ) ∑ᵢ f(aᵢ, I) / (aᵢ ∏_{m ≠ i} (a_m - aᵢ))` with `f(a, I) = a exp(I - a(e^I - 1))`.
The asker wants to derive the second formula from the first. We state that it holds.

Translation choices.
* The integral is the Lebesgue (Bochner) integral over `k ∈ ℝ` of a complex-valued function.
* We take `n ≥ 2`: for `n = 1` the integrand is not absolutely integrable (it decays like `1/k`), so
  the formula only makes sense as an improper integral there.
* We take all `aᵢ > 0` and pairwise distinct: the formula divides by `aᵢ` and by `a_m - aᵢ`; the
  paper treats `aᵢ = 0` and repeated values as limits.
* We take `I > 0`, so that `e^I - 1 > 0`, which is where the formula is used (for `I < 0` the integral
  vanishes, and `I = 0` is the jump point of the density).
* `main` states that the formula holds; it transcribes the claim of the paper and is not a claim of
  its truth.
-/

namespace OMA.S_mo_336986

open Complex

/-- The left-hand side `pdf(I)` of formula (1). -/
noncomputable def pdf {n : ℕ} (a : Fin n → ℝ) (I : ℝ) : ℂ :=
  (Real.exp I : ℂ) * (∏ i, (-Complex.I * (a i : ℂ))) *
    ∫ k : ℝ, (1 / (2 * Real.pi) : ℂ) * Complex.exp (Complex.I * k * (Real.exp I - 1)) /
      ∏ i, ((k : ℂ) - Complex.I * (a i : ℂ))

/-- The function `f(a, I) = a exp(I - a(e^I - 1))` of formula (2). -/
noncomputable def f (a I : ℝ) : ℝ := a * Real.exp (I - a * (Real.exp I - 1))

/-- Formula (2): for pairwise distinct positive `aᵢ` (`n ≥ 2`) and `I > 0`,
`pdf(I) = (∏ᵢ aᵢ) ∑ᵢ f(aᵢ, I) / (aᵢ ∏_{m ≠ i} (a_m - aᵢ))`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → ℝ, Function.Injective a → (∀ i, 0 < a i) →
    ∀ I : ℝ, 0 < I →
      pdf a I = (((∏ i, a i) *
        ∑ i, f (a i) I / (a i * ∏ m ∈ Finset.univ.erase i, (a m - a i)) : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_336986

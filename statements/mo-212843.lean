import Mathlib

/-!
# A Fourier pair with Bessel functions (MathOverflow 212843)

The question asks for a proof that the Fourier transform of
`f(x) = (a^2 - x^2)^(c/2) J_c(b * sqrt(a^2 - x^2))` for `x^2 < a^2` and `f(x) = 0` otherwise
is `sqrt(2 π a) a^c b^c (b^2 + y^2)^(-c/2 - 1/4) J_(c+1/2)(a * sqrt(b^2 + y^2))`
(Magnus–Oberhettinger, 1943, p. 119). The asker says: I need this formula for `c = 1`.
We state exactly that case, `c = 1`.

Translation choices:
* Mathlib has no Bessel functions, so `besselJ ν z` is the standard power series
  `J_ν(z) = (z/2)^ν * ∑ₖ (-1)^k / (k! Γ(k + ν + 1)) (z/2)^(2k)`, used only at `z ≥ 0`.
* The Fourier transform is `f̂(y) = ∫ f(x) e^(-i x y) dx` over all of `ℝ` (no normalising
  constant); this is the convention the formula needs (check `y = 0` and small `b`).
  Since `f` is even, the sign in the exponent does not matter.
* `a > 0` and `b > 0` are real parameters; `y` is any real number.
-/

namespace OMA.S_mo_212843

open Real

/-- The Bessel function of the first kind `J_ν(z)`, from its power series (for `z ≥ 0`). -/
noncomputable def besselJ (ν z : ℝ) : ℝ :=
  (z / 2) ^ ν * ∑' k : ℕ, (-1) ^ k / ((k.factorial : ℝ) * Real.Gamma (k + ν + 1)) * (z / 2) ^ (2 * k)

/-- The function `f` from the question, for a general order `c`. -/
noncomputable def f (c a b x : ℝ) : ℝ :=
  if x ^ 2 < a ^ 2 then (a ^ 2 - x ^ 2) ^ (c / 2) * besselJ c (b * Real.sqrt (a ^ 2 - x ^ 2))
  else 0

/-- The claimed Fourier transform `f̂(y)`, for a general order `c`. -/
noncomputable def fhat (c a b y : ℝ) : ℝ :=
  Real.sqrt (2 * π * a) * a ^ c * b ^ c * (b ^ 2 + y ^ 2) ^ (-c / 2 - 1 / 4) *
    besselJ (c + 1 / 2) (a * Real.sqrt (b ^ 2 + y ^ 2))

/-- For `c = 1`: `∫ f(x) e^(-i x y) dx = f̂(y)` for all real `y`, when `a, b > 0`. -/
theorem main : ∀ a b : ℝ, 0 < a → 0 < b → ∀ y : ℝ,
    (∫ x : ℝ, (f 1 a b x : ℂ) * Complex.exp (-(x * y * Complex.I))) = (fhat 1 a b y : ℂ) := by
  sorry

end OMA.S_mo_212843

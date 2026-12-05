import Mathlib

/-!
# SOS rank of m × 2 biquadratic forms

Source: https://arxiv.org/abs/2507.16399
Credit: @max-otc

Conjecture: every positive semidefinite m × 2 biquadratic form is a sum of m+1 squares of bilinear forms.
Conventions: a biquadratic form is given by real coefficients a i j k l, as the function
sum a i j k l * x i * x j * y k * y l, with x in ℝ^m and y in ℝ^2. A bilinear form is
sum c i k * x i * y k. The identity is required for all real x, y, which is equivalent to equality of polynomials.
The conjecture is stated for every m (m = 0 is trivial).
-/

namespace OMA.S_arxiv_2507_16399

/-- The biquadratic form with coefficient array `a`, evaluated at `x` and `y`. -/
def biq {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ)
    (x : Fin m → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i j k l * x i * x j * y k * y l

/-- The bilinear form with coefficient array `c`, evaluated at `x` and `y`. -/
def bil {m : ℕ} (c : Fin m → Fin 2 → ℝ)
    (x : Fin m → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ k, c i k * x i * y k

theorem main : ∀ (m : ℕ) (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ),
    (∀ x y, 0 ≤ biq a x y) →
    ∃ c : Fin (m + 1) → Fin m → Fin 2 → ℝ,
      ∀ x y, biq a x y = ∑ t, (bil (c t) x y) ^ 2 := by
  sorry

end OMA.S_arxiv_2507_16399

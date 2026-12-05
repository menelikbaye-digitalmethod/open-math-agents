import Mathlib

/-!
# Separable coefficients in the Jacobi expansion of a spherical Bessel kernel

Source: https://mathoverflow.net/questions/348570
Credit: @hcx111113242

We state the source's factorization question for an individual coefficient.
The projection of the kernel is divided by the squared Jacobi norm to give
the coefficient in the Jacobi expansion.
-/

open scoped BigOperators

namespace OMA.S_mo_348570

/-- Jacobi polynomial evaluated using the finite sum in DLMF 18.5.8. -/
noncomputable def jacobiValue (n : ℕ) (α β z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Ring.choose ((n : ℝ) + α) k * Ring.choose ((n : ℝ) + β) (n - k) *
      ((z - 1) / 2) ^ (n - k) * ((z + 1) / 2) ^ k

noncomputable def jacobiWeight (α β z : ℝ) : ℝ :=
  Real.rpow (1 - z) α * Real.rpow (1 + z) β

noncomputable def jacobiCoefficient (n : ℕ) (α β x y : ℝ) : ℝ :=
  (∫ z in (-1 : ℝ)..1,
    Real.sinc (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * z)) *
      jacobiWeight α β z * jacobiValue n α β z) /
    (∫ z in (-1 : ℝ)..1, jacobiWeight α β z * (jacobiValue n α β z) ^ 2)

theorem main :
    ∃ (α β : ℝ) (n : ℕ), -1 < α ∧ -1 < β ∧ (α ≠ 0 ∨ β ≠ 0) ∧
      ∃ f g : ℝ → ℝ, ∀ x y : ℝ, 0 < x → 0 < y →
        jacobiCoefficient n α β x y = f x * g y := by
  sorry

end OMA.S_mo_348570

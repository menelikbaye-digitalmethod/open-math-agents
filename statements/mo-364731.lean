import Mathlib

/-!
# Positive definiteness of the reciprocal j-invariant of Frey curves

Source: https://mathoverflow.net/questions/364731
Credit: Sudharsan Rajendiran

For positive rationals a, b the Frey-Hellegouarch curve y² = x (x - a/gcd(a,b)) (x + b/gcd(a,b)) has
j-invariant j(a,b) = 16² (a² + ab + b²)³ / (a² b² (a+b)²). The asker observes (It seems that ...)
that the kernel (a, b) ↦ 1/j(a,b) on the positive rationals is positive definite, so that it can be
used to embed the positive rationals into a reproducing kernel Hilbert space. We state this claim.
The further, vaguer suggestions of the question (that the orbit of the multiplicative action
defines the curve y² = x(x+1)(x-1)) are not formalised.

Formalisation conventions: positive definite is read in the kernel (reproducing-kernel) sense, i.e.
every Gram matrix is positive semidefinite: for every finite family of positive rationals aᵢ and real
coefficients cᵢ, ∑ᵢ ∑ⱼ cᵢ cⱼ / j(aᵢ, aⱼ) ≥ 0.
-/

namespace OMA.S_mo_364731

/-- The reciprocal 1/j(a,b) = a² b² (a+b)² / (16² (a² + ab + b²)³) of the j-invariant. -/
noncomputable def invJ (a b : ℚ) : ℝ :=
  ((a : ℝ) ^ 2 * (b : ℝ) ^ 2 * ((a : ℝ) + b) ^ 2) /
    (16 ^ 2 * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) ^ 3)

theorem main :
    ∀ (n : ℕ) (a : Fin n → ℚ) (c : Fin n → ℝ), (∀ i, 0 < a i) →
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * invJ (a i) (a j) := by
  sorry

end OMA.S_mo_364731

import Mathlib
/-! # Existence of two-sided Pimsner-Popa basis and subfactor planar algebra
https://mathoverflow.net/questions/499109

A consequence on the first relative commutant: a two-sided basis forces the two transfer
sums on elements commuting with the subalgebra to be scalar, with the scalar determined by
an ambient tracial functional. -/
namespace OMA.S_mo_499109
open scoped BigOperators
theorem main : ∀ {M : Type*} [Ring M] [StarRing M] [Algebra ℂ M] (N : Subalgebra ℂ M)
    (factor : ∀ a : M, (∀ y, y*a=a*y) → ∃ c : ℂ, a = algebraMap ℂ M c)
    (τ : M →ₗ[ℂ] ℂ) (tr1 : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (E : M → M) (hE : ∀ y, E y ∈ N) (n : ℕ) (b : Fin n → M)
    (basis : ∀ y, ∑ i, b i * E (star (b i)*y) = y)
    (leftBasis : ∀ y, ∑ i, E (y*b i)*star (b i) = y)
    (adjBasis : ∀ y, ∑ i, star (b i)*E (b i*y) = y)
    (adjLeft : ∀ y, ∑ i, E (y*star (b i))*b i = y),
    ∀ x : M, (∀ a ∈ N, a*x=x*a) →
      (∑ i, b i*x*star (b i)) = algebraMap ℂ M (τ (∑ i, b i*star (b i)) * τ x) ∧
      (∑ i, star (b i)*x*b i) = algebraMap ℂ M (τ (∑ i, b i*star (b i)) * τ x) := by sorry
end OMA.S_mo_499109

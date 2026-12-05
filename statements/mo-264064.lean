import Mathlib
/-! # About the integral form of a quantum group
https://mathoverflow.net/questions/264064

We use the scalar-first convention for extension of scalars. The base-change identity applies to every algebra, hence in particular to every form of the generic fiber.
-/
namespace OMA.S_mo_264064
open scoped TensorProduct
open LaurentPolynomial
theorem main :
 (∀ (K : Type) [Field K] (e : Kˣ), ∃ f : LaurentPolynomial ℤ →+* K, f (T 1) = e) ∧
 (∀ e : ℂˣ, ∃ f : LaurentPolynomial ℚ →ₐ[ℚ] ℂ, f (T 1) = e) ∧
 (∀ (K : Type) [Field K] (p : ℕ) [CharP K p], p ≠ 0 → IsEmpty (ℚ →+* K)) ∧
 (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra S ℂ] [Algebra R ℂ] [IsScalarTower R S ℂ] (U : Type) [Ring U] [Algebra R U], Nonempty ((ℂ ⊗[S] (S ⊗[R] U)) ≃ₐ[ℂ] (ℂ ⊗[R] U))) ∧
 (∀ (R : Type) [CommRing R] [Algebra R ℂ] (U : Type) [Ring U] [Algebra R U] (q : R) (e : ℂ), algebraMap R ℂ q = e → algebraMap R (ℂ ⊗[R] U) q = algebraMap ℂ _ e) := by sorry
end OMA.S_mo_264064

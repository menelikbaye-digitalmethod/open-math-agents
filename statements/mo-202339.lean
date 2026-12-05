import Mathlib

/-!
# Are local finite dimensional Hopf algebras symmetric?

Source: https://mathoverflow.net/questions/202339
Credit: @jwr404

A finite-dimensional `K`-algebra `A` is symmetric if `A ≅ Hom_K(A, K)` as `(A, A)`-bimodules,
where `Hom_K(A, K)` carries the canonical bimodule structure `(a · f · b)(x) = f(b * x * a)`.
The question asks whether every finite-dimensional local Hopf algebra over a field `K` is
a symmetric algebra.
-/

namespace OMA.S_mo_202339

/-- A `K`-algebra `A` is symmetric if there is an `(A, A)`-bimodule isomorphism
`φ : A ≃ₗ[K] (A →ₗ[K] K)`, where `(a · f)(x) = f(x * a)` and `(f · b)(x) = f(b * x)`. -/
def IsSymmetricAlgebra (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ φ : A ≃ₗ[K] (A →ₗ[K] K),
    (∀ a b x : A, φ (a * b) x = φ b (x * a)) ∧
    (∀ a b x : A, φ (a * b) x = φ a (b * x))

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [HopfAlgebra K A]
      [FiniteDimensional K A] [IsLocalRing A],
      IsSymmetricAlgebra K A := by
  sorry

end OMA.S_mo_202339

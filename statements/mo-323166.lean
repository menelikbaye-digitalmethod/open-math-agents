import Mathlib

/-! Source: https://mathoverflow.net/questions/323166 -/

namespace OMA.S_mo_323166

open scoped DualNumber DirectSum

/-- A derivation into the base field with the action given by the algebra point. -/
def DerivationAt {K A : Type*} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K) :=
  {D : A →ₗ[K] K // ∀ a b, D (a * b) = p a * D b + D a * p b}

/-- A point over the dual numbers lifting the given point. -/
def LiftAt {K A : Type*} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K) :=
  {f : A →ₐ[K] DualNumber K // ∀ a, (f a).fst = p a}

/-- The dual-number lift at an algebra point encodes a derivation, and the same square-zero generator acts as the differential on a graded chain complex. -/
theorem main : (∀ {K A : Type} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K),
    Nonempty (LiftAt p ≃ DerivationAt p)) ∧
  (∀ {K : Type} [Field K] (M : ℤ → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (d : ∀ i : ℤ, M i →ₗ[K] M (i - 1)),
    (∀ i (x : M i), d (i - 1) (d i x) = 0) →
    ∃! ρ : DualNumber K →ₐ[K] Module.End K (⨁ i, M i),
      ∀ i (x : M i), ρ DualNumber.eps (DirectSum.lof K ℤ M i x) =
        DirectSum.lof K ℤ M (i - 1) (d i x)) := by sorry

end OMA.S_mo_323166

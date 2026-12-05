import Mathlib

/-! # Applying positive maps to K-theory
Source: https://mathoverflow.net/questions/259798 -/

namespace OMA.S_mo_259798
open scoped ComplexOrder Matrix

abbrev A := Matrix (Fin 2) (Fin 2) ℂ

/-- Matrix positivity test for complete positivity. Every positive matrix over a
C*-algebra is a star square. -/
def CompletelyPositive (ψ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) A),
    ((star X * X).map ψ).PosSemidef

abbrev Projection := {p : A // star p = p ∧ p * p = p}

/-- Necessary properties of a functorial extension to scalar K-theory, identified
with integer rank. Equivalent projections have the same rank image. For a
projection p, z ↦ z • p is a possibly nonunital star homomorphism from ℂ.
If ψ(p) is zero or one its composite with ψ is the zero or identity star
homomorphism, respectively, so functoriality prescribes the indicated value. -/
def Compatible (ψ : A →ₗ[ℂ] ℂ) (rankImage : Projection → ℤ) : Prop :=
  (∀ p q : Projection, (∃ v : A, star v * v = p.val ∧ v * star v = q.val) →
      rankImage p = rankImage q) ∧
  (∀ p : Projection, ψ p.val = 0 → rankImage p = 0) ∧
  (∀ p : Projection, ψ p.val = 1 → rankImage p = 1)

/-- Even a unital completely positive map can fail the entrywise projection
construction and need not have a K-theory map compatible with composition
and the usual maps of star homomorphisms. -/
theorem main : ∃ ψ : A →ₗ[ℂ] ℂ, ψ 1 = 1 ∧ CompletelyPositive ψ ∧
    (∃ p : Projection, ψ p.val * ψ p.val ≠ ψ p.val) ∧
    ¬ ∃ rankImage : Projection → ℤ, Compatible ψ rankImage := by sorry

end OMA.S_mo_259798

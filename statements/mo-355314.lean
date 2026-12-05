import Mathlib

namespace OMA.S_mo_355314

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]
abbrev SubfieldOfClosure (K : Type*) [Field K] := IntermediateField K (AlgebraicClosure K)

/-- Finite abelian extensions unramified at finite and infinite places. -/
def UnramifiedAbelian (U V : SubfieldOfClosure K) (i : U ≤ V) : Prop :=
  letI : Algebra U V := (IntermediateField.inclusion i).toRingHom.toAlgebra
  FiniteDimensional K U ∧ FiniteDimensional K V ∧ IsAbelianGalois U V ∧
    Algebra.Unramified (𝓞 U) (𝓞 V) ∧ IsUnramifiedAtInfinitePlaces U V

/-- The Hilbert class field is the union of the images of the finite
unramified abelian extensions of the given field in the algebraic closure. -/
def HilbertStep (A B : SubfieldOfClosure K) : Prop :=
  ∀ x, x ∈ B ↔ ∃ (U V : SubfieldOfClosure K) (i : U ≤ V)
    (j : V →ₐ[K] AlgebraicClosure K), UnramifiedAbelian U V i ∧
    (j.comp (IntermediateField.inclusion i)).fieldRange = A ∧ x ∈ j.fieldRange

theorem main : ∀ (K : Type*) [Field K] [NumberField K] (H : ℕ → SubfieldOfClosure K),
    H 0 = ⊥ → (∀ m, HilbertStep (H m) (H (m + 1))) →
    ∀ n, H (n + 1) = H n → IsGalois K (H n) := by
  sorry

end OMA.S_mo_355314

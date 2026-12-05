import Mathlib

namespace OMA.S_mo_368939

abbrev Poly (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin n) K

/-- The space of affine linear polynomials, including the constants. -/
noncomputable def affinePart (K : Type*) [Field K] (n : ℕ) : Submodule K (Poly K n) :=
  Submodule.span K (insert 1 (Set.range MvPolynomial.X))

/-- The scalar-linear span of the restrictions of the basis derivations. -/
noncomputable def restrictedSpan {K : Type*} [Field K] {n : ℕ}
    (D : Module.Basis (Fin n) (Poly K n) (Derivation K (Poly K n) (Poly K n)))
    (h : ∀ i, ∀ p ∈ affinePart K n, D i p ∈ affinePart K n) :
    Submodule K (Module.End K (affinePart K n)) :=
  Submodule.span K (Set.range (fun i => (D i).toLinearMap.restrict (h i)))

/-- Must the span of the restrictions have a vanishing power under composition? -/
theorem main : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ)
    (D : Module.Basis (Fin n) (Poly K n) (Derivation K (Poly K n) (Poly K n)))
    (h : ∀ i, ∀ p ∈ affinePart K n, D i p ∈ affinePart K n),
    (∀ T ∈ restrictedSpan D h, IsNilpotent T) →
      ∃ m : ℕ, 0 < m ∧ (restrictedSpan D h) ^ m = ⊥ := by
  sorry

end OMA.S_mo_368939

import Mathlib

namespace OMA.S_mo_322584

open scoped TensorProduct

noncomputable section

abbrev Coeff := Polynomial ℚ
abbrev NormalForm := ℕ →₀ Polynomial Coeff

def normalMonomial (i j : ℕ) (r : Coeff) : NormalForm :=
  Finsupp.single i (Polynomial.monomial j r)

/-- Filter the normal forms by degree in the inner variable Y. The top coefficients
of each product give the multiplication of the commutative polynomial algebra
in T, Y and Z, where T indexes the finite support and Z is the variable of Coeff. -/
def HasPolynomialAssociatedGraded (A : Type) [Ring A] [Algebra ℚ A] : Prop :=
  ∃ form : A ≃ₗ[ℚ] NormalForm,
    form 1 = normalMonomial 0 0 1 ∧
    ∀ (i j k l : ℕ) (r s : Coeff) (a b : ℕ), j + l ≤ b →
      (form (form.symm (normalMonomial i j r) *
        form.symm (normalMonomial k l s)) a).coeff b =
      (normalMonomial (i + k) (j + l) (r * s) a).coeff b

variable {A : Type} [Ring A] [Algebra ℚ A]

/-- The degree-two Hochschild differential for the bimodule induced by ε. -/
def barTwo (ε : A →ₐ[ℚ] ℚ) : A ⊗[ℚ] A →ₗ[ℚ] A :=
  (TensorProduct.lid ℚ A).toLinearMap.comp (TensorProduct.map ε.toLinearMap LinearMap.id) -
    LinearMap.mul' ℚ A +
    (TensorProduct.rid ℚ A).toLinearMap.comp (TensorProduct.map LinearMap.id ε.toLinearMap)

def barThree (ε : A →ₐ[ℚ] ℚ) (a b c : A) : A ⊗[ℚ] A :=
  ε a • (b ⊗ₜ[ℚ] c) - ((a * b) ⊗ₜ[ℚ] c) + (a ⊗ₜ[ℚ] (b * c)) -
    ε c • (a ⊗ₜ[ℚ] b)

def boundaries (ε : A →ₐ[ℚ] ℚ) : Submodule ℚ (A ⊗[ℚ] A) :=
  Submodule.span ℚ (Set.range fun p : A × A × A => barThree ε p.1 p.2.1 p.2.2)

def alternatingChains (A : Type) [Ring A] [Algebra ℚ A] : Submodule ℚ (A ⊗[ℚ] A) :=
  Submodule.span ℚ (Set.range fun p : A × A => p.1 ⊗ₜ[ℚ] p.2 - p.2 ⊗ₜ[ℚ] p.1)

/-- On alternating chains, the second Hochschild differential is the Lie
bracket differential up to sign. An alternating cycle represents precisely
a class in the image of degree-two antisymmetrization. -/
def DegreeTwoSurjective (ε : A →ₐ[ℚ] ℚ) : Prop :=
  ∀ z : A ⊗[ℚ] A, barTwo ε z = 0 →
    ∃ w ∈ alternatingChains A, barTwo ε w = 0 ∧ z - w ∈ boundaries ε

/-- Does having smooth commutative associated graded suffice for
antisymmetrization to be surjective? This consequence uses polynomial
associated graded and augmentation coefficients over the rationals. -/
theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℚ A], HasPolynomialAssociatedGraded A →
      ∀ ε : A →ₐ[ℚ] ℚ, DegreeTwoSurjective ε := by sorry

end

end OMA.S_mo_322584


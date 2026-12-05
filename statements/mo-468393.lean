import Mathlib

open MvPolynomial

namespace OMA.S_mo_468393

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

def symmetricHomogeneous (n r : ℕ) : Set (Poly n) :=
  {f | f.IsSymmetric ∧ f.IsHomogeneous r}

/-- First replace each variable by the sum of the variables up through its
index, then sum the resulting polynomial over all permutations. -/
noncomputable def prefixSymmetrization {n : ℕ} (f : Poly n) : Poly n :=
  let substituted := bind₁ (fun i : Fin n => ∑ j ∈ Finset.Iic i, X j) f
  ∑ σ : Equiv.Perm (Fin n), rename σ substituted

/-- MathOverflow 468393. Rational coefficients give the characteristic-zero
case since this substitution and symmetrization have integral coefficients. -/
theorem main :
    ∀ n r : ℕ, 1 ≤ n →
      Set.BijOn prefixSymmetrization (symmetricHomogeneous n r) (symmetricHomogeneous n r) ↔
        Even r ∨ n = 1 ∨ r = 1 := by
  sorry

end OMA.S_mo_468393

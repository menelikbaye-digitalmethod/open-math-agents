import Mathlib

namespace OMA.S_mo_313763

open MvPolynomial

/-- Multiplication by each variable on the quotient has zero kernel, or some
power of that variable is zero in the quotient. -/
def Cellular {K : Type*} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∀ i : Fin n, (∀ f, f * X i ∈ I → f ∈ I) ∨ X i ∈ I.radical

/-- The two monomials in each generator are squarefree, nonconstant and have
disjoint supports. -/
def GeneratedByBinomials {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) K), I = Ideal.span S ∧
    ∀ f ∈ S, ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      f = (∏ i ∈ A, X i) - (∏ j ∈ B, X j)

/-- Cellularity does not imply primariness even for the prescribed generators.
For such ideals, an exact additional condition is that the radical be the
only associated prime of the quotient. -/
theorem main :
    (∃ I : Ideal (MvPolynomial (Fin 4) ℚ),
      GeneratedByBinomials I ∧ Cellular I ∧ ¬ I.IsPrimary) ∧
    (∀ (K : Type*) [Field K] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
      GeneratedByBinomials I → Cellular I →
        (I.IsPrimary ↔ associatedPrimes (MvPolynomial (Fin n) K)
          (MvPolynomial (Fin n) K ⧸ I) = {I.radical})) := by sorry

end OMA.S_mo_313763

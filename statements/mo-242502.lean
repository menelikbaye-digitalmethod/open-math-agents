import Mathlib

namespace OMA.S_mo_242502

/-- Graded depth is measured at the homogeneous maximal ideal. Its value is
zero exactly when zero is the greatest length attained by a regular sequence
in the image of the ideal of variables. -/
theorem main : ∀ (k : Type*) [Field k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k))
    (_hI : ∀ p ∈ I, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ I),
    let R := MvPolynomial (Fin n) k
    let m := MvPolynomial.idealOfVars (Fin n) k
    let Q := R ⧸ I
    IsGreatest {d : ℕ | ∃ xs : List Q, xs.length = d ∧
      (∀ x ∈ xs, x ∈ m.map (Ideal.Quotient.mk I)) ∧ RingTheory.Sequence.IsRegular Q xs} 0 ↔
      m ∈ associatedPrimes R Q := by sorry

end OMA.S_mo_242502

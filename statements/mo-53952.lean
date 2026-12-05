import Mathlib

/-!
# The weak Nullstellensatz in finitely many variables

The question asks how to describe the maximal ideals of a polynomial ring over an algebraically closed
field when the weak Nullstellensatz does not apply. Formalized here: the case where it does apply,
finitely many variables: every maximal ideal of `K[x₁,…,xₙ]` is the ideal of a single point of `Kⁿ`, and
conversely.

Source: https://mathoverflow.net/questions/53952
-/

namespace OMA.S_mo_53952

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    I.IsMaximal ↔ ∃ x : Fin n → K, I = MvPolynomial.vanishingIdeal K {x} := by
  sorry

end OMA.S_mo_53952

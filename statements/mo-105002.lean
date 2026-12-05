import Mathlib

/-!
The question asks for a Nullstellensatz for quaternionic plane curves. This file states the
commutative theorem it would generalize, Hilbert's Nullstellensatz: over an algebraically closed
field k, the polynomials vanishing on the zero locus of an ideal I of k[x₁, …, xₙ] form the radical
of I.

Source: https://mathoverflow.net/questions/105002
-/

namespace OMA.S_mo_105002

/-- Hilbert's Nullstellensatz. -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
    MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) = I.radical := by
  sorry

end OMA.S_mo_105002

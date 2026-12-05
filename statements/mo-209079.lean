import Mathlib

/-!
# Hilbert's Nullstellensatz

The question asks for better bounds on the nilpotency index (Noether exponent) of ideals of
`K[x₁,…,xₙ]`, `K` algebraically closed, than those from the effective Nullstellensatz of Kollár and
Jelonek. Formalized here: the Nullstellensatz that those results make effective: the polynomials
vanishing on the zero set of `I` form the radical of `I`.

Source: https://mathoverflow.net/questions/209079
-/

namespace OMA.S_mo_209079

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = I.radical := by
  sorry

end OMA.S_mo_209079

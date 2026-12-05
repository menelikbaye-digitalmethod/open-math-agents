import Mathlib

/-!
# Maximal quotients of integer polynomial rings are finite fields

Nick Brettell and Rudi Pendavingh,
*Computing excluded minors for classes of matroids representable over partial fields*, Lemma 3.4.
https://arxiv.org/abs/2302.13175

Every maximal ideal of a polynomial ring in finitely many variables over the integers
has a finite residue field. The field structure is supplied by maximality of the ideal.
-/

namespace OMA.S_arxiv_2302_13175

theorem main : ∀ (k : ℕ) (J : Ideal (MvPolynomial (Fin k) ℤ)) [J.IsMaximal],
    Finite (MvPolynomial (Fin k) ℤ ⧸ J) := by
  sorry

end OMA.S_arxiv_2302_13175

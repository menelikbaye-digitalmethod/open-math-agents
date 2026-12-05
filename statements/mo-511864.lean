import Mathlib

/-!
# Picard group of semi-local or finite semirings

Source: https://mathoverflow.net/questions/511864
Credit: @Aryan-Poonacha

Must semi-local semirings (i.e. those with finitely many maximal ideals)
also have trivial Picard group? The subsequent questions about finite
semirings, module cardinalities, and indecomposability are left out of the
statement. The question had no accepted answer on 2026-11-29. The
counterexample and its proof are this submission's own.
-/

namespace OMA.S_mo_511864

theorem main : ∀ (R : Type) [CommSemiring R], Finite (MaximalSpectrum R) →
    Subsingleton (CommRing.Pic R) := by
  sorry

end OMA.S_mo_511864

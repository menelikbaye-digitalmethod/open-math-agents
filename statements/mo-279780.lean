import Mathlib

/-!
# Why we are interested in p > 3 in Schoof's algorithm

Source: https://mathoverflow.net/questions/279780

The formalized core is the short-Weierstrass normalization step: over a field
in which 2 and 3 are invertible, every long Weierstrass curve admits a
variable change putting its first three coefficients to zero.  This isolates
the characteristic restriction used by the familiar short formulas; it does
not assert that Schoof's algorithm itself is impossible in characteristics 2
or 3.
-/
namespace OMA.S_mo_279780

theorem main :
    ∀ (K : Type) [Field K] [Invertible (2 : K)] [Invertible (3 : K)],
      ∀ W : WeierstrassCurve K,
        ∃ C : WeierstrassCurve.VariableChange K,
          (C • W).IsShortNF := by
  sorry

end OMA.S_mo_279780

import Mathlib

/-!
# Two Catalan valuation conjectures for OEIS A186997

Source: Peter Bala's two conjectures in OEIS A186997,
https://oeis.org/A186997. The sequence is indexed from zero and
is defined by its ordinary generating function.
-/

namespace OMA.S_oeis_a186997

open PowerSeries

theorem main :
    ∀ A : PowerSeries ℤ, A = 1 + X*A^3 + X^2*A^4 →
      (∀ n : ℕ, padicValInt 2 (coeff (2*n+1) A) = padicValNat 2 (catalan (2*n+1))) ∧
      (∀ n : ℕ, 2 ≤ n →
        padicValInt 2 (coeff (2*n) A) = 3 + padicValNat 2 (catalan (n-2))) := by
  sorry

end OMA.S_oeis_a186997

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
The conjecture recorded in the comments to OEIS A130058 concerns all terms of
A073631. Its terms are the positive nonprimes k that divide the difference of
the (k-1)st powers of 3 and 2. The minuend is at least the subtrahend.
Source: https://oeis.org/A130058 and https://oeis.org/A073631
Credit: @jiyongparkphysics
-/

namespace OMA.S_oeis_a130058

theorem main :
    ∀ k : ℕ, 0 < k → ¬ k.Prime → k ∣ 3 ^ (k - 1) - 2 ^ (k - 1) →
      ¬ Squarefree k → 23 ^ 2 ∣ k := by
  sorry

end OMA.S_oeis_a130058

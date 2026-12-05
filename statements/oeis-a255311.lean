import Mathlib

/-!
# A255311: Decimal expansion of the prime gap constant

Source: https://oeis.org/A255311
Credit: @eltociear

The entry concatenates the sizes of the gaps between consecutive primes. Its comment
(M. F. Hasler, Apr 08 2015) says: "Although prime gaps tend to increase, it is
questionable whether this constant is normal, since it may be conjectured (generalizing
the twin prime conjecture) that all (and especially small) gaps occur infinitely often."

`main` states that conjecture: every positive even gap size `g` occurs infinitely often
among the differences of consecutive primes. Only even `g` can occur more than once, since
after the gap 1 between 2 and 3 every gap is even; the gap 1 itself occurs exactly once.

Checked numerically: below 2*10^5 every even gap from 2 to 30 already occurs many times
(2: 2160 times, 4: 2134, 6: 3455, 8: 1391, 10: 1705, ..., 30: 319).
-/

namespace OMA.S_oeis_a255311

theorem main :
    ∀ g : ℕ, Even g → 0 < g →
      Set.Infinite {n : ℕ | Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = g} := by
  sorry

end OMA.S_oeis_a255311

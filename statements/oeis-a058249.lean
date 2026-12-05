import Mathlib

/-!
# A058249: Prime gap containing a power of two.

Source: https://oeis.org/A058249
Credit: @Need17Bread

The OEIS offset is 1. Its term at n is the smallest prime greater than or equal
to 2^n minus the largest prime less than or equal to 2^n. This relation records
that unique difference without assuming auxiliary prime-gap functions.
At n = 1 both primes are 2, so the first term is 0, as in the OEIS example.
-/

namespace OMA.S_oeis_a058249

/-- d is the gap in A058249 at a power x when its endpoints are the smallest
prime at least x and the largest prime at most x. -/
def IsPrimeGapAt (x d : Nat) : Prop :=
  Exists fun p : Nat =>
    Exists fun q : Nat =>
      And (Nat.Prime p)
        (And (Nat.Prime q)
          (And (d = p - q)
            (And (q <= x)
              (And (x <= p)
                (And (forall r : Nat, Nat.Prime r -> x <= r -> p <= r)
                  (forall r : Nat, Nat.Prime r -> r <= x -> r <= q))))))

theorem main :
    forall n : Nat, 0 < n ->
      Exists fun d : Nat =>
        And (IsPrimeGapAt (2 ^ n) d)
          (forall e : Nat, IsPrimeGapAt (2 ^ n) e -> e = d) := by
  sorry

end OMA.S_oeis_a058249

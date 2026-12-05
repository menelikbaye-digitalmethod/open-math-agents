import Mathlib

/-!
# A060393: Values of k associated with A060380.

Source: https://oeis.org/A060393
Companion definition: https://oeis.org/A060380
Credit: @Need17Bread

The offset is 1. For each index n, A060380 selects the least m >= 2
whose smallest prime divisor among k^2 + k + m (k >= 0) is the n-th prime.
This sequence records the least k for which that prime divides the selected
Euler trinomial.
-/

namespace OMA.S_oeis_a060393

/-- p is the smallest prime that divides some value of k^2 + k + m. -/
def IsSmallestEulerTrinomialPrime (m p : Nat) : Prop :=
  And (Nat.Prime p)
    (Exists fun k : Nat =>
      And (Dvd.dvd p (k ^ 2 + k + m))
        (forall q : Nat, Nat.Prime q ->
          (Exists fun j : Nat => Dvd.dvd q (j ^ 2 + j + m)) -> p <= q))

theorem main :
    forall n : Nat, 0 < n ->
      let p := Nat.nth Nat.Prime (n - 1)
      ExistsUnique fun k : Nat =>
        Exists fun m : Nat =>
          And (2 <= m)
            (And (IsSmallestEulerTrinomialPrime m p)
              (And (forall m' : Nat, 2 <= m' -> m' < m ->
                    Not (IsSmallestEulerTrinomialPrime m' p))
                (And (Dvd.dvd p (k ^ 2 + k + m))
                  (forall j : Nat, j < k ->
                    Not (Dvd.dvd p (j ^ 2 + j + m)))))) := by
  sorry

end OMA.S_oeis_a060393

import Mathlib

/-!
# OEIS A078754: Conjectured last cutoffs for primes in [m, 2m]

Source: https://oeis.org/A078754

The n-th published value is the least cutoff k such that every
integer m greater than k has more than n primes in [m, 2m].
The listed values use n starting at one.
-/

namespace OMA.S_oeis_a078754

def publishedCutoffs : List ℕ :=
  [1, 8, 14, 20, 21, 26, 33, 35, 48, 50, 51, 63, 74, 75, 81, 86, 90, 111, 114,
    116, 119, 120, 128, 134, 140, 153, 155, 168, 174, 183, 186, 200, 204, 209, 215,
    216, 219, 230, 243, 245, 249, 284, 285, 288, 296, 299, 300, 303, 320, 321, 323,
    326, 329, 338, 354, 363]

def primeCount (m : ℕ) : ℕ :=
  Nat.primeCounting (2 * m) - Nat.primeCounting (m - 1)

theorem main :
    ∀ i : Fin publishedCutoffs.length,
      IsLeast {k : ℕ | ∀ m > k, i.val + 1 < primeCount m} (publishedCutoffs.get i) := by
  sorry

end OMA.S_oeis_a078754

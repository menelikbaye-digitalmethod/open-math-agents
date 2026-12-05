import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# A284873: Array read by antidiagonals: T(n,k) = number of double palindromes of length n using a maximum of k different symbols.

Source: https://oeis.org/A284873
Credit: @agi2029

Petros Hadjicostas (27 Oct 2017) gives the rows for odd prime lengths and
lengths that are positive powers of two. These are consequences of Kemp's
published enumeration of words that are products of two palindromes.

Rows are indexed by n ≥ 1 and columns by k ≥ 1 (OEIS offset 1).
Use words over a fixed labelled alphabet of k symbols. The OEIS Comments
give the equivalent criterion that the reverse is a cyclic rotation of
the word. A palindrome itself qualifies, by taking one factor empty.
Each word is counted once even when it has several qualifying splits.

In the power-of-two formula the sum is empty when m = 1. The arithmetic
on the right is integer arithmetic, including the coefficient 1 - p.

The first four antidiagonals are 1 / 2,1 / 3,4,1 / 4,9,8,1. A direct
enumeration with palindromic prefixes and suffixes reproduced these values.
-/

namespace OMA.S_oeis_a284873

open scoped BigOperators

/-- The reflection sending index i to c - i modulo the word length. -/
def reflectedIndex {n : ℕ} (c i : Fin n) : Fin n :=
  ⟨(c.val + n - i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The number of words fixed by at least one cyclic reflection. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin k)).filter fun w =>
    ∃ c : Fin n, ∀ i : Fin n, w i = w (reflectedIndex c i)).card

/-- The two row formulas stated in the OEIS example. -/
theorem main :
    (∀ p k : ℕ, Nat.Prime p → Odd p → 1 ≤ k →
      (T p k : ℤ) =
        (1 - (p : ℤ)) * (k : ℤ) + (p : ℤ) * (k : ℤ) ^ ((p + 1) / 2)) ∧
    (∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      (T (2 ^ m) k : ℤ) =
        1 + ((k : ℤ) + 1) *
          ((2 : ℤ) ^ (m - 1) * (k : ℤ) ^ (2 ^ (m - 1)) - 1 -
            ∑ s ∈ Finset.range (m - 1), (2 : ℤ) ^ s * (k : ℤ) ^ (2 ^ s))) := by
  sorry

end OMA.S_oeis_a284873

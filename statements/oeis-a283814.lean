import Mathlib

/-!
# OEIS A283814: Irregular triangle read by rows in which n-th row lists the numbers m such that
2*prime(m) can be represented as the sum of two primes in exactly n ways.

Source: https://oeis.org/A283814

OEIS: "it seems that the sequence is correct at least for first 677 terms (first 100 rows)".
We state the first 10 terms.
-/

namespace OMA.S_oeis_a283814

def isP (n : ℕ) : Bool := decide (2 ≤ n) && (List.range n).all fun d => d < 2 || n % d != 0

def pr (m : ℕ) : ℕ := (((List.range 300).filter isP)).getD (m - 1) 0

def ways (m : ℕ) : ℕ :=
  ((List.range' 2 (pr m - 1)).filter fun p => isP p && isP (2 * pr m - p)).length

def tbl : List (ℕ × ℕ) := (List.range' 1 20).map fun m => (m, ways m)

def a (k : ℕ) : ℕ :=
  ((List.range' 1 12).flatMap fun n => ((tbl.filter fun x => x.2 == n).map Prod.fst)).getD (k - 1) 0

theorem main : ∀ k ∈ Finset.Icc 1 10, a k =
    ([1,2,3,4,8,5,6,11,7,9] : List ℕ).getD (k - 1) 0 := by
  sorry

end OMA.S_oeis_a283814

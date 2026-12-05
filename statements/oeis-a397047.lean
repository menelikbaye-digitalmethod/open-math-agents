import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# OEIS A397047: ratio of successive counts in the decimal digit-sum sieve

Sources: https://oeis.org/A397047 and https://oeis.org/A397046
Conjecture: Stefano Spezia.

Process candidate integers in increasing order, starting at 2. Keep a
candidate exactly when none of the previously kept numbers divides its
digit sum. The kept list is stored in reverse order since the test
does not depend on the order. Count its entries of decimal length n.
-/

namespace OMA.S_oeis_a397047

def keptUpTo : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
      let kept := keptUpTo m
      let digitSum := (Nat.digits 10 (m + 1)).sum
      if 2 ≤ m + 1 ∧ kept.all (fun d => digitSum % d != 0) = true then
        (m + 1) :: kept
      else kept

def count (n : ℕ) : ℕ :=
  (keptUpTo (10 ^ n - 1)).countP (fun m => (Nat.digits 10 m).length == n)

theorem main :
    Filter.Tendsto (fun n : ℕ => (count (n + 1) : ℝ) / count n)
      Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a397047

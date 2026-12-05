import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Bounds.Basic

/-!
# OEIS A398550: maximum denominator in a weighted unit-fraction equation

Source: https://oeis.org/A398550
Conjecture: Keisuke Hidaka.

The denominators are positive and distinct. The conjecture is that the
largest denominator attainable in any solution is the last denominator
of the specified greedy construction, for every n at least four.

The first assignments (n - 1)/1 and n/(n + 1) leave 1/(n + 1).
For the subsequent weights n - 2 down through 3, and then 1, choosing
the denominator w*q + 1 changes the remainder 1/q to 1/(q*(w*q + 1)).
The last weight is 2 and is assigned the denominator 2*q.
-/

namespace OMA.S_oeis_a398550

def greedyMaximum (n : ℕ) : ℕ :=
  let weights := ((List.range (n - 4)).reverse.map (fun i => i + 3)) ++ [1]
  2 * weights.foldl (fun q w => q * (w * q + 1)) (n + 1)

def Admissible {n : ℕ} (x : Fin n → ℕ) : Prop :=
  Function.Injective x ∧ (∀ i, 0 < x i) ∧
    (∑ i, ((i.val + 1 : ℕ) : ℚ) / (x i : ℚ)) = n

theorem main : ∀ n : ℕ, 4 ≤ n →
    IsGreatest {m : ℕ | ∃ x : Fin n → ℕ, Admissible x ∧ ∃ i, x i = m}
      (greedyMaximum n) := by
  sorry

end OMA.S_oeis_a398550

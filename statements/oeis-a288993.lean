import Mathlib

/-!
# OEIS A288993: positions of 1 in A288991

Source: https://oeis.org/A288993
Credit: @max-otc

Claim: a(n)/n tends to some m = 4.56..., and -1 < m - a(n)/n < 2 for all n ≥ 1.
Conventions: A288991 (offset 1) is the fixed point of 00->0010, 01->001, 10->000 starting
from 00, with the map applied to consecutive non-overlapping pairs (this matches the listed data).
a(n) is the n-th (offset 1) index k ≥ 1 with A288991(k) = 1. '4.56...' is read as 4.56 ≤ m < 4.57.
-/

namespace OMA.S_oeis_a288993

/-- One application of the morphism to non-overlapping pairs (a trailing odd letter is dropped). -/
def step : List ℕ → List ℕ
  | a :: b :: t =>
    (match a, b with
      | 0, 0 => [0, 0, 1, 0]
      | 0, 1 => [0, 0, 1]
      | 1, 0 => [0, 0, 0]
      | _, _ => []) ++ step t
  | _ => []

/-- A288991 with offset 1: the n-th letter of the n-th iterate starting from 00. -/
def A (n : ℕ) : ℕ := ((step^[n] [0, 0]).getD (n - 1) 0)

/-- A288993 with offset 1: the n-th index k ≥ 1 with A k = 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ A k = 1) (n - 1)

theorem main : ∃ m : ℝ, 4.56 ≤ m ∧ m < 4.57 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 2 := by
  sorry

end OMA.S_oeis_a288993

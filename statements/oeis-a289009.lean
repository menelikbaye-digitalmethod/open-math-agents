import Mathlib

/-!
# A289009: positions of 1 in A289007

Source: https://oeis.org/A289009
Credit: @max-otc

Claim: a(n)/n tends to a limit m = 1.75..., and -2 < m - a(n)/n < 0 for all n ≥ 1.
Conventions: A289007 is the fixed point of the pairwise block map 00->0010, 01->001, 10->011 starting from 00, indexed from 1. It is computed as the n-th iterate of the block map applied to [0,0]; an unpaired trailing symbol is dropped, and the pair 11 is given the empty image (it is assumed never to occur). a(n) is the n-th k ≥ 1 with A289007(k) = 1, offset 1.
'1.75...' is read as 1.75 ≤ m < 1.76.
-/

namespace OMA.S_oeis_a289009

/-- The block map on lists, applied to non-overlapping pairs. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: t => [0, 0, 1, 0] ++ step t
  | 0 :: 1 :: t => [0, 0, 1] ++ step t
  | 1 :: 0 :: t => [0, 1, 1] ++ step t
  | _ => []

/-- A289007(k) for k ≥ 1: entry k of the k-th iterate of the block map on [0,0]. -/
def seq (k : ℕ) : ℕ := (step^[k] [0, 0]).getD (k - 1) 0

/-- A289009(n), offset 1: positions of 1 in A289007. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 1 ≤ k ∧ seq k = 1) (n - 1)

theorem main : ∃ m : ℝ, 1.75 ≤ m ∧ m < 1.76 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -2 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 0 := by
  sorry

end OMA.S_oeis_a289009

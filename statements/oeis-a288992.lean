import Mathlib

/-!
# OEIS A288992: positions of 0 in A288991

Source: https://oeis.org/A288992
Credit: @max-otc

Claim: a(n)/n tends to a limit m = 1.28..., and -1 < m - a(n)/n < 1 for all n ≥ 1.
Conventions: offset 1. A288991 is the fixed point of 00->0010, 01->001, 10->000 starting from 00, built as the limit of iterating the map on consecutive pairs, dropping a trailing unpaired letter (prefixes are stable). a(n) is the n-th index k ≥ 1 with A288991(k) = 0.
'1.28...' is read as 1.28 ≤ m < 1.29.
-/

namespace OMA.S_oeis_a288992

/-- One substitution step on a list, reading consecutive pairs; a trailing single letter is dropped. -/
def step : List ℕ → List ℕ
  | a :: b :: t =>
      (if a = 0 ∧ b = 0 then [0, 0, 1, 0]
       else if a = 0 ∧ b = 1 then [0, 0, 1]
       else if a = 1 ∧ b = 0 then [0, 0, 0]
       else []) ++ step t
  | _ => []

/-- A288991(k) for k ≥ 1 (sufficiently many iterations are taken so the prefix is stable). -/
def A288991 (k : ℕ) : ℕ := ((step^[k + 2]) [0, 0]).getD (k - 1) 0

/-- A288992(n), offset 1: the n-th position k ≥ 1 where A288991 has a 0. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 1 ≤ k ∧ A288991 k = 0) (n - 1)

theorem main : ∃ m : ℝ, 1.28 ≤ m ∧ m < 1.29 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  sorry

end OMA.S_oeis_a288992

import Mathlib

/-!
# OEIS A226678: conjecture a(n) > 0 for all n

Source: https://oeis.org/A226678
Credit: @max-otc

Claim: for every n ≥ 1 there is a positive odd k such that the Collatz-like map T_k
(x/2 if x even, (3x-k)/2 if x odd) has exactly n primitive cycles of positive integers.
Conventions: a cycle is the orbit set of a positive integer x with T_k^m x = x for some m > 0
and all orbit elements positive. A cycle C is primitive if there is no d > 1 and cycle C'
with C = d * C'. The count is Set.ncard (an infinite set would count as 0, so it cannot
give n ≥ 1).
Not stated here: the word 'conjecturally' in the OEIS name (the cycle counts there are
computational), and the exact values a(n) (the smallest such k).
-/

namespace OMA.S_oeis_a226678

/-- The 3x-k map on integers. -/
def T (k x : ℤ) : ℤ := if Even x then x / 2 else (3 * x - k) / 2

/-- The set of positive-integer cycles (as orbit sets) of T k. -/
def cycles (k : ℤ) : Set (Set ℤ) :=
  {C | ∃ x : ℤ, 0 < x ∧ (∃ m : ℕ, 0 < m ∧ (T k)^[m] x = x) ∧
    (∀ i : ℕ, 0 < (T k)^[i] x) ∧ C = {y | ∃ i : ℕ, y = (T k)^[i] x}}

/-- Primitive cycles: not a multiple d > 1 of another cycle. -/
def primCycles (k : ℤ) : Set (Set ℤ) :=
  {C | C ∈ cycles k ∧ ¬ ∃ d : ℤ, 1 < d ∧ ∃ C' ∈ cycles k, C = (fun y => d * y) '' C'}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, 0 < k ∧ Odd k ∧ (primCycles k).ncard = n := by
  sorry

end OMA.S_oeis_a226678

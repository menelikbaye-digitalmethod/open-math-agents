import Mathlib

/-!
# A358820: a(n) is the least novel k such that d(k)|n, where d is the divisor counting function A000005.

Source: https://oeis.org/A358820
Credit: @sobrien032

Definition (David James Sycamore, 2022; OEIS offset 1,2): for positive k, d(k) is the
number of its positive divisors (A000005). The first offset component puts the
initial term a(1) = 1 at index 1. The second component records that the second
listed term is the first with absolute value greater than 1.

For each index n ≥ 1, choose the least positive k with d(k) dividing n for which
no earlier term a(j), 1 ≤ j < n, equals k. This is the greedy rule in the entry's
name. Lean extends the definition to the natural numbers by setting a(0) = 0.
The minimum search has a default of 0 in the empty case, which the proof shows
is unreachable at every positive index. The value d(0) is unused in the rule
for positive candidates.

The board's conjecture: "Conjectured to be a permutation of the positive integers."
Here a permutation is a bijection from the positive indices to the positive values.
The entry also discusses composites, prime occurrences, records, the prime-index
formula, the appearance bound of Greathouse, and size estimates. The theorem
states only the permutation claim.
-/

namespace OMA.S_oeis_a358820

/-- A000005 on positive integers, the number of positive divisors. -/
def d (k : ℕ) : ℕ := k.divisors.card

/-- Eligibility at n given the earlier terms. -/
def eligible (n : ℕ) (earlier : (j : ℕ) → j < n → ℕ) (k : ℕ) : Prop :=
  0 < k ∧ d k ∣ n ∧ ∀ j : ℕ, 0 < j → (hj : j < n) → earlier j hj ≠ k

open Classical in
/-- Search for the least eligible value. -/
noncomputable def leastEligible (n : ℕ) (earlier : (j : ℕ) → j < n → ℕ) : ℕ :=
  if h : ∃ k, eligible n earlier k then Nat.find h else 0

/-- At a positive index, take the least eligible positive value unused at earlier positive indices. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => leastEligible (n + 1) (fun j _ => a j)
termination_by n => n
decreasing_by omega

/-- The OEIS sequence is a permutation of the positive integers. -/
theorem main : Set.BijOn a (Set.Ioi 0) (Set.Ioi 0) := by
  sorry

end OMA.S_oeis_a358820

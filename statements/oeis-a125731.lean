import Mathlib

/-!
# A125731: minimal number of steps from 1 to n with x -> 3x+1, or x -> x/2 for even x

Source: https://oeis.org/A125731
Credit: @PieLord757

Name: a(n) = minimal number of steps to get from 1 to n, where a step is x -> 3x+1 if x is odd, or
x -> either x/2 or 3x+1 if x is even. Set a(n) = -1 if n cannot be reached from 1. Offset 1.

Conjecture (in the comments): "Clearly a(3k) = -1 for all k; we conjecture that a(n) >= 0
otherwise."

Conventions:
* `reach k` is the set of numbers reachable from 1 in exactly k steps.
* a(n) is an integer: the least such k (`Nat.find`) if n is reachable, else -1.
* The conjecture is stated for n ≥ 1 (the offset) not divisible by 3.
-/

namespace OMA.S_oeis_a125731

/-- One step: x -> 3x + 1 always, and x -> x / 2 when x is even. -/
def Step (x y : ℕ) : Prop := y = 3 * x + 1 ∨ (Even x ∧ y = x / 2)

/-- The numbers reachable from 1 in exactly `k` steps. -/
def reach : ℕ → Set ℕ
  | 0 => {1}
  | k + 1 => {y | ∃ x ∈ reach k, Step x y}

open Classical in
/-- A125731(n). -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, n ∈ reach k then (Nat.find h : ℤ) else -1

/-- The conjecture: a(n) ≥ 0 for every n ≥ 1 that is not a multiple of 3. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → 0 ≤ a n := by
  sorry

end OMA.S_oeis_a125731

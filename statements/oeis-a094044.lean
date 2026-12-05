import Mathlib

/-!
# OEIS A094044: conjecture that all members of A045572 occur

Source: https://oeis.org/A094044

Credit: @max-otc

Claim: every odd positive integer not divisible by 5 (A045572) is a term of A094044.
Conventions: offset 1. The sequence is the greedy one: a(n) is the least positive integer not used earlier
that is prime for odd n and nonprime for even n, such that the concatenation of a(n-1) and a(n) is prime
(this reproduces the listed data 2,9,7,1,3,49,...). Only consecutive terms are concatenated, in order.
Not stated here: nothing; the existence of the greedy minimum is assumed through sInf (0 is used if the set is empty).
-/

namespace OMA.S_oeis_a094044

/-- Decimal concatenation of a and b. -/
def cat (a b : ℕ) : ℕ := a * 10 ^ (Nat.digits 10 b).length + b

/-- The list of the first n terms of the greedy sequence. -/
noncomputable def chain : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    chain n ++ [sInf {m : ℕ | 0 < m ∧ m ∉ chain n ∧
      (if n % 2 = 0 then m.Prime else ¬ m.Prime) ∧
      (∀ x ∈ (chain n).getLast?, (cat x m).Prime)}]

/-- a n is the n-th term, for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (chain n).getLastD 0

theorem main : ∀ k : ℕ, Odd k → ¬ 5 ∣ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a094044

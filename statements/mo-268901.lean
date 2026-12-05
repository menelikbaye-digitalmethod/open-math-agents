import Mathlib

/-!
# Curious properties of 79 and 859 in sums of two Fibonacci numbers

Source: https://mathoverflow.net/questions/268901
Credit: @marcusbuffett

This states the exact remainder sets and reverse divisibility for the four pairs in the
question. The sums use two positive Fibonacci indices, with repetition allowed.
-/

namespace OMA.S_mo_268901

/-- The attainable remainders modulo b among sums divisible by a, and reverse divisibility. -/
def remainderProperty (a b : ℕ) (remainders : List ℕ) : Prop :=
  (∀ i j : ℕ, 0 < i → 0 < j → b ∣ (Nat.fib i + Nat.fib j) → a ∣ (Nat.fib i + Nat.fib j)) ∧
  ∀ r : ℕ, r ∈ remainders ↔ ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
    a ∣ (Nat.fib i + Nat.fib j) ∧ (Nat.fib i + Nat.fib j) % b = r

theorem main :
    remainderProperty 79 859 [0, 65, 385, 490, 491, 621, 624, 764, 846] ∧
    remainderProperty 139 461 [0, 322] ∧
    remainderProperty 229 95419 [0, 30369, 40016, 46892, 57264] ∧
    remainderProperty 263 967 [0, 474, 493] := by
  sorry

end OMA.S_mo_268901

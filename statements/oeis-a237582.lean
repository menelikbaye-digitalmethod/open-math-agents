import Mathlib

/-!
# A237582: a(n) = |{0 < k < n: pi(n + k^2) is prime}|, where pi(.) is given by A000720.

Source: https://oeis.org/A237582
Credit: @Mingjaam

The source conjectures (i): for each a = 2, 3, ... there is a positive integer N(a)
such that for any integer n > N(a) there is a positive integer k < n with pi(n + k^a)
prime. In particular, (N(2), N(3), ..., N(9)) = (1, 1, 9, 26, 8, 9, 18, 1).

Reading used here: pi(x) is the prime-counting function (Nat.primeCounting, A000720:
the number of primes <= x), "a = 2, 3, ..." means a >= 2, and the "in particular"
part is stated with the explicit values N(2) = 1, N(3) = 1, N(4) = 9, N(5) = 26,
N(6) = 8, N(7) = 9, N(8) = 18, N(9) = 1.
-/

namespace OMA.S_oeis_a237582

theorem main :
    (∀ a : ℕ, 1 < a → ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ a))) ∧
    (∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 2))) ∧
    (∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 3))) ∧
    (∀ n : ℕ, 9 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 4))) ∧
    (∀ n : ℕ, 26 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 5))) ∧
    (∀ n : ℕ, 8 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 6))) ∧
    (∀ n : ℕ, 9 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 7))) ∧
    (∀ n : ℕ, 18 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 8))) ∧
    (∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n + k ^ 9))) := by
  sorry

end OMA.S_oeis_a237582

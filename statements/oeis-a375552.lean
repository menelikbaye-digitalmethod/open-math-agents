import Mathlib

/-!
# A375552: permutation of the primes conjecture

Source: https://oeis.org/A375552
Credit: @max-otc

Claim: A375552 (2, 5, then the values of A375553 in order of first appearance) is a permutation of the primes.
Conventions: indices are 0-based here (c 0 = 2, c 1 = 5, which is OEIS offset 1 shifted by one). In A375553, p = prime(n) is `Nat.nth Nat.Prime n`, with n starting at 0.
A375553(n) is the least prime q such that the decimal concatenation of (p+q) and q is prime.
Stated as: c is injective and its range is exactly the set of primes.
-/

namespace OMA.S_oeis_a375552

/-- Decimal concatenation of x followed by y. -/
def cat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- A375553 (0-indexed in n): least prime q with cat (p+q) q prime, p the n-th prime (from 0). -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime}

/-- Indices where the value of b has not appeared at an earlier index. -/
def firstIdx : Set ℕ := {n | ∀ m < n, b m ≠ b n}

/-- A375552 (0-indexed): 2, 5, then the first-appearance values of b in order. -/
noncomputable def c : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | (k + 2) => b (Nat.nth (fun n => n ∈ firstIdx) k)

theorem main : Function.Injective c ∧ Set.range c = {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a375552

import Mathlib

/-!
# A350341: a(n) is the smallest abelian order with precisely 2^n groups.

Source: https://oeis.org/A350341
Credit: @Mingjaam

The source states: if m is an abelian order, then m = p_1^2 * ... * p_r^2 * q_1 * ... * q_s where
the p_i, q_j are distinct primes satisfying p_i^2 ≠ 1 (mod p_j), p_i^2 ≠ 1 (mod q_j),
q_i ≠ 1 (mod p_j), q_i ≠ 1 (mod q_j) for i ≠ j, and in this case there are 2^r groups of order m.
In particular, the smallest abelian order with precisely 2^n groups is the square of a squarefree
number, namely the smallest number of the form (p_1 * ... * p_n)^2 where the p_i are distinct
primes and p_i^2 - 1 is not divisible by p_j for i ≠ j.

Conjecture (source): lpf(a(n+1)) >= lpf(a(n)) for all n, where lpf = least prime factor.

Reading used here: a(n) is the least m of the form (p_1 * ... * p_n)^2 with the p_i distinct
primes and p_i ∤ (p_j^2 - 1) for i ≠ j, stated through the leastness property (no separate
existence assumption). Data check: a(2) = 1225 = (5*7)^2, a(3) = 354025 = (5*7*17)^2,
a(4) = 187279225 = (5*7*17*23)^2.
-/

namespace OMA.S_oeis_a350341

/-- m is the square of a squarefree product of n distinct primes p_i with
p_i ∤ (p_j^2 - 1) for i ≠ j (the source's "abelian order" condition). -/
def isA (n m : ℕ) : Prop :=
  ∃ k : ℕ, m = k * k ∧ (∀ p : ℕ, (Nat.factorization k) p ≤ 1) ∧
    (Nat.factorization k).support.card = n ∧
    (∀ p q, p ∈ (Nat.factorization k).support → q ∈ (Nat.factorization k).support →
      p ≠ q → ¬ p ∣ (q ^ 2 - 1))

/-- m is the least positive integer with the isA n property. -/
def isLeast (n m : ℕ) : Prop :=
  isA n m ∧ ∀ m' : ℕ, isA n m' → m ≤ m'

theorem main : ∀ n : ℕ,
    ∀ m m' : ℕ, isLeast n m → isLeast (n + 1) m' → Nat.minFac m' ≥ Nat.minFac m := by
  sorry

end OMA.S_oeis_a350341

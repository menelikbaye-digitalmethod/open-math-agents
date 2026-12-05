import Mathlib

/-!
# A295185: a(n) is the smallest composite number whose prime divisors (with multiplicity) sum to prime(n); n >= 3.

Source: https://oeis.org/A295185

Conjecture (from the entry): "Conjecture: For all n >= 3, a(n) >= A288189(n)."

Formalization notes.
* `sopfr m` is the sum of the prime divisors of m with multiplicity (A001414), the sum of
  `Nat.primeFactorsList m`.
* prime(n) is the n-th prime with prime(1) = 2, i.e. `Nat.nth Nat.Prime (n - 1)`.
* A composite number is an m > 1 that is not prime.
* `a n` (A295185, offset 3) is the least composite m with `sopfr m = prime(n)`, and
  `A288189 n` (offset 1) is the least composite m with prime(n) dividing `sopfr m`
  (A288189: "the smallest composite number whose sum of prime divisors (with multiplicity) is
  divisible by prime(n)"). Both are written as `sInf`.
-/

namespace OMA.S_oeis_a295185

/-- Sum of prime factors with multiplicity (A001414). -/
def sopfr (m : ℕ) : ℕ := (Nat.primeFactorsList m).sum

/-- prime(n), the n-th prime, with prime(1) = 2. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A295185(n): smallest composite number whose sopfr is prime(n). -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 < m ∧ ¬ m.Prime ∧ sopfr m = prime n}

/-- A288189(n): smallest composite number whose sopfr is divisible by prime(n). -/
noncomputable def A288189 (n : ℕ) : ℕ := sInf {m : ℕ | 1 < m ∧ ¬ m.Prime ∧ prime n ∣ sopfr m}

theorem main : ∀ n : ℕ, 3 ≤ n → A288189 n ≤ a n := by
  sorry

end OMA.S_oeis_a295185

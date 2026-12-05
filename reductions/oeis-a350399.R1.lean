import OMAStatements.S_oeis_a350399

/-!
# Reduction of OEIS A350399 (every 2n with n >= 3 is p + q with primes p <= q and p*q mod 2n prime)

`OMA.S_oeis_a350399.main` states the conjecture of the entry. We split the range:

* `H1`: for 3 ≤ n ≤ 22000 there is a prime p ≤ n with 2n - p and p(2n - p) mod 2n prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness p per n, tested
  against a bitset prime sieve).
* `H2`: the same for every n > 22000. This is the open part of the conjecture (it strengthens the
  binary Goldbach conjecture); the entry gives no proof, only data.
-/

namespace OMA.R_oeis_a350399_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 22000 → 0 < OMA.S_oeis_a350399.a n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 22000 < n → 0 < OMA.S_oeis_a350399.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350399.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 22000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a350399_R1

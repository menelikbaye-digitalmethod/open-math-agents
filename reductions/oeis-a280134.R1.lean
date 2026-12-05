import OMAStatements.S_oeis_a280134

/-!
# Reduction of OEIS A280134 (4n + 2 is the sum of two primes of the form 4k + 3, one of them at most n, for n >= 11)

`OMA.S_oeis_a280134.main` states the conjecture of the entry. We split the range:

* `H1`: for 11 ≤ n ≤ 30000 there is k with 4k + 3 ≤ n such that 4k + 3 and 4(n - k - 1) + 3 are both
  prime. This is a finite computation; the step proof checks it in the Lean kernel (one witness k per
  n, tested against a bitset prime sieve).
* `H2`: the same for every n > 30000. This is the open part of the conjecture (a Goldbach-type statement
  for primes 3 mod 4); the entry gives no proof, only data.
-/

namespace OMA.R_oeis_a280134_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ≤ 30000 → 0 < OMA.S_oeis_a280134.a n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 30000 < n → 0 < OMA.S_oeis_a280134.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280134.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 30000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a280134_R1

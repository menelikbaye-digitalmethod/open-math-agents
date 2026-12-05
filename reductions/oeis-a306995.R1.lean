import OMAStatements.S_oeis_a306995

/-!
# Reduction of OEIS A306995 (for every prime p >= 5 there is a prime q < p with 2p + q prime)

`OMA.S_oeis_a306995.main` states the conjecture of the entry. We split the range:

* `H1`: for every prime p with 5 ≤ p ≤ 35000 there is a prime q < p with 2p + q prime. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness q per prime p, tested
  against a bitset prime sieve).
* `H2`: the same for every prime p > 35000. This is the open part of the conjecture; the entry gives no proof, and its b-file (Ashaz Jameel) lists a(n) only for n up to 20000, that is for primes up to 224737.
-/

namespace OMA.R_oeis_a306995_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p ≤ 35000 → 0 < OMA.S_oeis_a306995.countPrimes p

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 35000 < p → 0 < OMA.S_oeis_a306995.countPrimes p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306995.main := by
  intro h1 h2 p hp hp5
  by_cases h : p ≤ 35000
  · exact h1 p hp hp5 h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a306995_R1

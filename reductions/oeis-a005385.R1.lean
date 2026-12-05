import OMAStatements.S_oeis_a005385

-- Reduction oeis-a005385.R1 of A005385: Safe primes p: (p-1)/2 is also prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The OEIS conjecture (Shevelev, 2015) is that for every n >= 24 the open interval (n, 2n)
contains a safe prime.  No counterexample exists: a direct sieve check finds none up to
n = 5 * 10^8, and the ratio r/q of consecutive safe primes never reaches 2 (the maximum over
q <= 10^9 is 11/7 at 7 -> 11; for q >= 24 the maximum is 167/107 < 1.561).

The conjecture splits into a finite computational part and an open tail:

* H1 is the claim for 24 <= n <= 1000.  It is finite and decidable; e.g. `decide +kernel`
  over `Finset.Icc 24 1000` closes it (a few minutes, no native_decide).
* H2 is the same claim for n > 1000, which remains the genuine open strengthening of
  Bertrand's postulate.
-/

namespace OMA.R_oeis_a005385_R1

def H1 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n ≤ 1000 →
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a005385.IsSafePrime p

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a005385.IsSafePrime p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005385.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a005385_R1

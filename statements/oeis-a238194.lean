import Mathlib

/-!
# OEIS A238194: n for which n^n + (-1)^n (n-1)^(n-1) is not squarefree

Source: https://oeis.org/A238194
Credit: Sudharsan Rajendiran

A238194 lists the conjectured numbers n for which n^n + (-1)^n (n-1)^(n-1) is not squarefree:
130, 257, 487, ..., 7101 (44 terms). The terms are conjectural because only divisibility by
squares of small primes was tested (Boyd et al. for n <= 1000 with the first 10^4 primes,
Giovanni Resta, Feb 24 2014, for n <= 200000 with the first 10^5 primes); every listed term has an
explicit square prime factor, and the conjecture is that no other n in the range is missed.

We state the conjectured data: for 2 <= n <= 7101, the number n^n + (-1)^n (n-1)^(n-1) is not
squarefree if and only if n is one of the 44 listed terms.

Conventions: the value is computed in ℤ. We start at n = 2 because for n = 1 the expression is
1 - 0^0 = 0, which is not squarefree in Mathlib, while 1 is not a term of the sequence.
-/

namespace OMA.S_oeis_a238194

/-- The number n^n + (-1)^n (n-1)^(n-1), as an integer. -/
def v (n : ℕ) : ℤ := (n : ℤ) ^ n + (-1) ^ n * ((n : ℤ) - 1) ^ (n - 1)

/-- The listed data of A238194. -/
def listed : Finset ℕ :=
  {130, 257, 487, 528, 815, 897, 1176, 1225, 1320, 1373, 1430, 2029, 2050, 2084, 2198, 2247, 2526,
    2608, 2895, 2936, 2958, 3166, 3679, 3849, 3909, 3950, 4237, 4319, 4598, 4647, 4723, 4795, 5472,
    5487, 5620, 5669, 5948, 6030, 6317, 6358, 6588, 6677, 6936, 7101}

theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → (¬ Squarefree (v n) ↔ n ∈ listed) := by
  sorry

end OMA.S_oeis_a238194

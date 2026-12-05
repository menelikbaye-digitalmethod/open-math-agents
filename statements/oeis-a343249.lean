import Mathlib

/-!
# A343249: the least cutoff k0 is the largest odd prime power dividing n

Source: https://oeis.org/A343249
Credit: @ivillar

Status: known result (Lien-Hung Su, Oct 29 2026, proof sketch in the entry), conjectured by
Dario T. de Castro (Apr 09 2021).

A343249 (offset 1, Dario T. de Castro, Apr 09 2021): a(n) is the least k0 <= n such that
v_2(n), the 2-adic order of n, can be obtained by the formula: v_2(n) = log_2(n / L_2(k0, n)),
where L_2(k0, n) is the lowest common denominator of the elements of the set
S_2(k0, n) = {(1/n)*binomial(n, k), with 0 < k <= k0 such that k is not divisible by 2} or 0 if no
such k0 exists; data 1, 1, 3, 1, 5, 3, 7, 1, 9, 5, 11, 3, 13, 7, 5, 1, ...

Comments of the entry: Conjecture: a(n) is the greatest power of a prime different from 2 that
divides n. (Lien-Hung Su, Oct 29 2026:) Write n = 2^e*m with m odd. Then a(n) is the largest prime
power dividing m, with a(n) = 1 when m = 1. [...] These facts give the stated least cutoff.

Formalization notes:
* `Lden k0 n` is the lowest common denominator of the set: the lcm of the reduced denominators of
  the rationals binomial(n, k)/n over the odd k with 1 <= k <= k0.
* v_2(n) is `n.factorization 2`. Since n / L_2 is a positive rational, v_2(n) = log_2(n / L_2)
  says exactly that n / L_2 = 2^(v_2(n)), that is `Lden k0 n * 2 ^ (n.factorization 2) = n`.
* The cutoff k0 ranges over the positive integers (the set needs 0 < k <= k0; the data give
  a(n) = 1 for n a power of 2).
* `gpp n` is the greatest prime power q^e dividing n with q an odd prime (q^e with e the full
  exponent of q in n, maximized over the odd prime factors q of n), and 1 when n is a power of 2,
  as in the second comment and the data.
* `main` states, for every n >= 1, that k0 = gpp n is the least cutoff: 1 <= k0 <= n, k0
  satisfies the condition, and no k with 1 <= k < k0 does. So a(n) = gpp n.
-/

namespace OMA.S_oeis_a343249

/-- L_2(k0, n): the lcm of the reduced denominators of binomial(n, k)/n over odd k in [1, k0]. -/
def Lden (k₀ n : ℕ) : ℕ :=
  ((Finset.Icc 1 k₀).filter (fun k => ¬ 2 ∣ k)).lcm (fun k => ((Nat.choose n k : ℚ) / (n : ℚ)).den)

/-- The greatest power q^e of an odd prime q dividing n (e the exponent of q in n), or 1. -/
def gpp (n : ℕ) : ℕ :=
  (n.primeFactors.erase 2).sup (fun q => q ^ (n.factorization q)) ⊔ 1

/-- The conjecture: for n >= 1, the least cutoff k0 >= 1 with
L_2(k0, n) * 2^(v_2(n)) = n is gpp n. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    1 ≤ gpp n ∧ gpp n ≤ n ∧ Lden (gpp n) n * 2 ^ (n.factorization 2) = n ∧
    ∀ k : ℕ, 1 ≤ k → k < gpp n → Lden k n * 2 ^ (n.factorization 2) ≠ n := by
  sorry

end OMA.S_oeis_a343249

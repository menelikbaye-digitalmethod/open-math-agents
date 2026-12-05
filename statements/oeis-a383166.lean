import Mathlib

/-!
# A383166: Expansion of e.g.f. log(1 + (exp(2*x) - 1)/2)^3 / 6.

Source: https://oeis.org/A383166
Credit: @Squee451

Data (offset 0): 0, 0, 0, 1, 6, 15, -15, -210, 28, 5292, 4140, -208560, -369864, 11847264, ...

Conjecture (Peter Bala, Feb 17 2026, in the entry's comments): the sequence {a(n)} reduced modulo a
positive integer k is eventually periodic. For example, modulo 5 the sequence becomes
[0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 0, 1, 4, 3, 0, 0, 1, 4, 0, 0, 3, 3, 0, 1, 0, 0, 0, 3, 2, ...],
with an apparent period of 20 starting at n = 4.

Conventions.
* The terms are defined by the entry's formula (Seiichi Manyama, the author of the entry; it is
  also the entry's PARI program):
  a(n) = Sum_{k = 3..n} 2^(n-k) * Stirling2(n,k) * Stirling1(k,3),
  where Stirling1 is the signed Stirling number of the first kind,
  Stirling1(k,3) = (-1)^(k-3) * (number of permutations of k points with 3 cycles). Mathlib's
  `Nat.stirlingFirst` is the unsigned number, so the sign is written out; the terms with `k < 3`
  vanish, so the sum runs over `k ≤ n`.
* "Eventually periodic modulo m" (the entry's k, renamed because k is the summation index): there
  are a start `N` and a period `p > 0` with `a(n+p) ≡ a(n) (mod m)` for all `n ≥ N`. The statement
  is the existence of a period for every modulus, not the particular period 20 of the example.
-/

namespace OMA.S_oeis_a383166

/-- `a(n) = ∑_{k=3}^{n} 2^(n-k) * Stirling2(n,k) * Stirling1(k,3)`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    2 ^ (n - k) * (Nat.stirlingSecond n k : ℤ) * ((-1) ^ (k + 3) * (Nat.stirlingFirst k 3 : ℤ))

theorem main : ∀ m : ℕ, 0 < m →
    ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → (m : ℤ) ∣ a (n + p) - a n := by
  sorry

end OMA.S_oeis_a383166

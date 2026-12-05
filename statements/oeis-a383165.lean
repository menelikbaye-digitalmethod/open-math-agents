import Mathlib

/-!
# A383165: Expansion of e.g.f. log(1 + (exp(2*x) - 1)/2)^2 / 2.

Source: https://oeis.org/A383165
Credit: @Squee451

Data (offset 0): 0, 0, 1, 3, 3, -10, -30, 112, 588, -2448, -18960, 87296, 911328, -4599296, ...

Conjecture (Peter Bala, Feb 17 2026, in the entry's comments): the sequence {a(n)} reduced modulo a
positive integer k is eventually periodic. For example, modulo 5 the sequence becomes
[0, 0, 1, 3, 3, 0, 0, 2, 3, 2, 0, 1, 3, 4, 0, 0, 3, 1, 0, 4, 3, 3, 0, 3, 3, 0, 0, 2, 3, 2, ...],
with an apparent period of 20 starting at n = 3.

Conventions.
* The terms are defined by the entry's formula (Seiichi Manyama, the author of the entry; it is
  also the entry's PARI program):
  a(n) = Sum_{k = 2..n} 2^(n-k) * Stirling2(n,k) * Stirling1(k,2),
  where Stirling1 is the signed Stirling number of the first kind,
  Stirling1(k,2) = (-1)^(k-2) * (number of permutations of k points with 2 cycles). Mathlib's
  `Nat.stirlingFirst` is the unsigned number, so the sign is written out; the terms with `k < 2`
  vanish, so the sum runs over `k ≤ n`.
* "Eventually periodic modulo m" (the entry's k, renamed because k is the summation index): there
  are a start `N` and a period `p > 0` with `a(n+p) ≡ a(n) (mod m)` for all `n ≥ N`. The statement
  is the existence of a period for every modulus, not the particular period 20 of the example.
-/

namespace OMA.S_oeis_a383165

/-- `a(n) = ∑_{k=2}^{n} 2^(n-k) * Stirling2(n,k) * Stirling1(k,2)`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    2 ^ (n - k) * (Nat.stirlingSecond n k : ℤ) * ((-1) ^ (k + 2) * (Nat.stirlingFirst k 2 : ℤ))

theorem main : ∀ m : ℕ, 0 < m →
    ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → (m : ℤ) ∣ a (n + p) - a n := by
  sorry

end OMA.S_oeis_a383165

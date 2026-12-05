import Mathlib

/-!
# A181777: Number of steps to reach 1 in 3x+1 (or Collatz) problem starting with the n-th
Mersenne prime.

Source: https://oeis.org/A181777
Credit: @trnorga

Conjecture (Ohira and Watanabe, A Conjecture on the Collatz-Kakutani Path Length for the
Mersenne Primes, arXiv:1104.2804): for large Mersenne primes `2^k - 1`, the fraction
`steps / k` tends to `2 + 3 * log 3 / log (4/3)`, which is approximately 13.45.

Formalization notes:
* `T` is the Collatz map, `traj s n` its `s`-th iterate, and `steps n` the number of
  iterations of `T` needed to reach 1 (defined as 0 when 1 is never reached; the Mersenne
  primes of the conjecture do reach 1).
* The entry's `~` is read as convergence of `steps (2^k - 1) / k` to the constant along the
  Mersenne primes, which is exactly the epsilon-K form stated below.  The entry's 13.45 is
  `2 + 3 * log 3 / log (4/3)` rounded.
* Controls (computed out of band): `steps (2^k - 1)` for the Mersenne exponents
  2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, ..., 23209 gives
  7, 16, 106, 46, 158, 224, 177, 450, 860, 1454, 1441, 1660, ..., 312164, exactly the
  first 26 terms of the b-file, and the ratios of the largest known terms (k up to
  136279841) are all within 0.004 of the constant.
-/

namespace OMA.S_oeis_a181777

/-- The Collatz map: even numbers halve, odd numbers go to `3n + 1`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The `s`-th iterate of the Collatz map, starting at `n`. -/
def traj : ℕ → ℕ → ℕ
  | 0, n => n
  | s + 1, n => traj s (T n)

/-- Number of iterations of the Collatz map needed to reach 1 from `n`
(0 when the trajectory never reaches 1). -/
noncomputable def steps (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ s : ℕ, traj s n = 1 then Nat.find h else 0

theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Nat.Prime (2 ^ k - 1) →
        |(steps (2 ^ k - 1) : ℝ) / (k : ℝ)
            - (2 + 3 * Real.log 3 / Real.log (4 / 3))| < ε := by
  sorry

end OMA.S_oeis_a181777

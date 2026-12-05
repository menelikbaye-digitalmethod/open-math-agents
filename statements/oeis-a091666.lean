import Mathlib

/-!
# A091666: Difference between prime(n)^2 and the next prime.

Source: https://oeis.org/A091666
Credit: @jsnider3

Conjecturally, a(n) << log^2 n (with constant around 8/e^gamma in the supremum). [Charles R Greathouse IV, Dec 27 2011]

Conjecture: Limit_{N->oo} (Sum_{n=1..N} a(n)) / (Sum_{n=1..N} log(prime(n))) = 2. — Alain Rocchelli, Oct 04 2023.

Conventions:
* Offset 1. The list of primes starts at 2, so prime(n) uses index n−1 in the zero-indexed Nat.nth enumeration.
* The gap is measured upwards to the first prime strictly above the square. The sums include both endpoints.
* Logs, ratios and the eventual upper bound are real. The source gives only a heuristic size for the implied constant.
-/

namespace OMA.S_oeis_a091666

open Filter

def gap (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p ^ 2 + 1)) - p ^ 2

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

theorem main : (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (gap (primeAt n) : ℝ) ≤ C * (Real.log n) ^ 2) ∧
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (gap (primeAt n) : ℝ)) /
      ∑ n ∈ Finset.Icc 1 N, Real.log (primeAt n)) atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a091666

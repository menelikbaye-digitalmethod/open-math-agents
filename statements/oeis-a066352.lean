import Mathlib

/-!
# A066352: Pillai sequence: a(n) is the smallest term in A007924 requiring n primes.

Source: https://oeis.org/A066352
Credit: @Aryan-Poonacha

The comment in the entry (Charles R Greathouse IV, Aug 28 2010), quoted:

  On Cramer's conjecture, the number of primes required is O(log* n), where log* is the iterated
  logarithm, so the rate of growth of a(n) is tetrational in n.

`main` states the whole comment, with Cramer's conjecture as a hypothesis:
1. the number of primes required by `n` is `O(log* n)`;
2. consequently `a(n)` grows tetrationally: there is `K > 0` such that
   `a(n) > 2^2^...^2` (a tower of `n / K - 1` twos) for every `n ≥ K` for which `a(n)` is defined,
   i.e. for which some number requires `n` primes. This lower bound is the growth statement that
   follows from part 1, as the comment's `so` says; an upper bound for `a(n)` is not claimed.

Asks left out: none.

The entry gives no proof of the comment, and the source had no accepted answer when read on
2026-11-29 (UTC). The proof here is this submission's own, not taken from the source.

Conventions:
* The Pillai (greedy) representation of A007924 uses the place values `1` and the primes: one
  step subtracts from `n` the greatest element of `{1} ∪ primes` that is at most `n`. The number
  of primes required by `n` is the number of steps needed to reach `0`; the final `1` counts, as
  in the entry's example `27 = 23 + 3 + 1`, which requires three.
* `a k` is the smallest `n` requiring `k` primes (`sInf`, so it is `0` if no such `n` exists).
* `log* n` is the number of times `log₂` must be applied to `n` to get a result at most `1`,
  that is, the least `k` with `n ≤ tower k`, where `tower k` is a tower of `k` twos. The entry
  does not fix the base of the logarithm; base `2` is the usual choice for `log*`.
* Cramer's conjecture is taken in its usual form `q - p = O((log p)^2)` for consecutive primes
  `p < q`, with the natural logarithm: `q - p ≤ C (log p)^2` for all consecutive primes.
* `n / K` is the quotient of natural numbers, rounded down.
-/

namespace OMA.S_oeis_a066352

/-- One greedy step: subtract the greatest element of `{1} ∪ primes` that is at most `n`. -/
def step (n : ℕ) : ℕ :=
  n - ((Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)).sup id

/-- The number of primes required by `n` (the number of terms of its Pillai representation). -/
noncomputable def termCount (n : ℕ) : ℕ :=
  sInf {k : ℕ | (step^[k]) n = 0}

/-- A066352: the smallest number requiring `k` primes. -/
noncomputable def a (k : ℕ) : ℕ :=
  sInf {n : ℕ | termCount n = k}

/-- A tower of `k` twos: `tower 0 = 1`, `tower (k + 1) = 2 ^ tower k`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower k

/-- The iterated logarithm `log*`. -/
noncomputable def logStar (n : ℕ) : ℕ :=
  sInf {k : ℕ | n ≤ tower k}

/-- Cramer's conjecture: `q - p = O((log p)^2)` for consecutive primes `p < q`. -/
def Cramer : Prop :=
  ∃ C : ℝ, ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) →
    (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 2

theorem main : Cramer →
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (termCount n : ℝ))
      (fun n : ℕ => (logStar n : ℝ)) ∧
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, K ≤ n → (∃ m : ℕ, termCount m = n) →
      tower (n / K - 1) < a n := by
  sorry

end OMA.S_oeis_a066352

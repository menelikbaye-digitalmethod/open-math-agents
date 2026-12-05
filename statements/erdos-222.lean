import Mathlib

/-!
# Erdős Problem 222

Source: https://www.erdosproblems.com/222 ([Er57], [Er61])
Credit: @ThomasRbr

## The problem

Let n_1 < n_2 < ⋯ be the sequence of integers which are the sum of two squares. Explore the
behaviour of (i.e. find good upper and lower bounds for) the consecutive differences
n_{k+1} - n_k.

The source page records: Erdős [Er51] proved that n_{k+1} - n_k ≫ log n_k / √(log log n_k) for
infinitely many k. Richards [Ri82] improved this to limsup (n_{k+1} - n_k) / log n_k ≥ 1/4; the
constant 1/4 has been improved, most lately to 0.868⋯ by Dietmann, Elsholtz, Kalmynin, Konyagin
and Maynard [DEKKM22]. The best known upper bound is due to Bambah and Chowla [BaCh47]:
n_{k+1} - n_k ≪ n_k^(1/4). The differences are OEIS A256435.

## Formalization notes

* `IsSumTwoSquares n` is `∃ x y : ℕ, x ^ 2 + y ^ 2 = n` (squares of integers and of naturals give
  the same set). `a k` is the k-th such number in increasing order, `Nat.nth` indexed from 0, so
  a 0 = 0, a 1 = 1, a 2 = 2, a 3 = 4, …: this is OEIS A001481, and a brute-force check reproduces
  its first terms and the first differences listed in A256435. Including 0 (or indexing from 0
  instead of 1) only shifts the index and does not affect any asymptotic statement below. The set
  is infinite (it contains every square), so `Nat.nth` enumerates it and has no junk values.
* `gap k = a (k + 1) - a k` is the consecutive difference (natural subtraction is exact here, as
  `a` is strictly increasing).
* The source question is open-ended. As for other open-ended problems, `main` states the bounds it
  records, in the standard asymptotic reading:
  - Erdős: there is c > 0 with c · log a_k / √(log log a_k) ≤ gap k for infinitely many k
    (`∃ᶠ k in atTop`);
  - limsup gap k / log a_k ≥ 0.868 (the DEKKM bound, which supersedes Richards' 1/4; the source
    writes 0.868⋯, and 0.868 is a valid lower bound for that constant) is stated without `limsup`
    as: for every ε > 0, (0.868 - ε) · log a_k ≤ gap k for infinitely many k;
  - Bambah–Chowla: gap k = O(a_k ^ (1/4)) as k → ∞.
  The logarithm is `Real.log`, real powers are `Real.rpow`. For the finitely many k with
  a_k ≤ e^e the iterated logarithm is not positive, which is harmless since the statements are
  about infinitely many or all sufficiently large k.
-/

namespace OMA.S_erdos_222

open Filter Asymptotics

/-- `n` is a sum of two squares. -/
def IsSumTwoSquares (n : ℕ) : Prop := ∃ x y : ℕ, x ^ 2 + y ^ 2 = n

/-- The k-th sum of two squares, in increasing order, from a 0 = 0. -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth IsSumTwoSquares k

/-- The consecutive difference n_{k+1} - n_k. -/
noncomputable def gap (k : ℕ) : ℕ := a (k + 1) - a k

theorem main :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ k : ℕ in atTop,
      c * Real.log (a k) / Real.sqrt (Real.log (Real.log (a k))) ≤ (gap k : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, (0.868 - ε) * Real.log (a k) ≤ (gap k : ℝ)) ∧
    ((fun k : ℕ => (gap k : ℝ)) =O[atTop] (fun k : ℕ => (a k : ℝ) ^ ((1 : ℝ) / 4))) := by
  sorry

end OMA.S_erdos_222

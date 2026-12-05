import Mathlib

/-!
# OEIS A164952: non-Ramanujan primes satisfying the interval property

Source: https://oeis.org/A164952
Credit: Vladimir Shevelev

For a real `k > 1`, the `n`-th Ramanujan `k`-prime is the least cutoff beyond
which every interval `(x/k, x]` contains at least `n` primes, for `n > 0`.
The entry conjectures that for every real `k ≥ 2`, there is a prime `p` that
is not such a cutoff, but lies strictly between the multiples `k * lo` and
`k * hi` of consecutive primes `lo ≥ 3` and `hi`, with another prime of the
same interval above `p`.
-/

namespace OMA.S_oeis_a164952

/-- The number of primes in the real interval `(x / k, x]`. -/
noncomputable def intervalCount (k x : ℝ) : ℕ := by
  classical
  exact ((Finset.range (⌊x⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ x / k < (p : ℝ)).card

/-- `p` is the least cutoff at which the uniform lower bound holds for some positive count. -/
def Ramanujan (k : ℝ) (p : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsLeast {m : ℕ | ∀ x : ℝ, (m : ℝ) ≤ x → n ≤ intervalCount k x} p

/-- `p/k` is in a prime gap and the rest of that scaled gap contains a prime. -/
def HasIntervalProperty (k : ℝ) (p : ℕ) : Prop :=
  ∃ lo hi q : ℕ, 3 ≤ lo ∧ lo.Prime ∧ hi.Prime ∧ lo < hi ∧
    (∀ r : ℕ, lo < r → r < hi → ¬ r.Prime) ∧
    (lo : ℝ) < (p : ℝ) / k ∧ p < q ∧ q.Prime ∧ (q : ℝ) < k * hi

/-- A non-Ramanujan prime satisfying the interval property exists for each parameter. -/
theorem main : ∀ k : ℝ, 2 ≤ k →
    ∃ p : ℕ, p.Prime ∧ HasIntervalProperty k p ∧ ¬ Ramanujan k p := by
  sorry

end OMA.S_oeis_a164952

import Mathlib

/-!
# OEIS A370488: smallest k making the average deviation an integer

Source: https://oeis.org/A370488
Credit: @max-otc

Claim: a(n)/n^3 tends to a limit c with 0.08 < c < 0.1.
Conventions: offset 1, a(1) = 1. Each a(n) is the least k > a(n-1) such that the mean absolute
deviation (about the mean) of the list a(1..n-1), k is an integer. I checked this reading by hand
against a(2) = 3 and a(3) = 11.
-/

namespace OMA.S_oeis_a370488

/-- Mean absolute deviation about the mean of a list of naturals, computed in ℚ. -/
def avgDev (l : List ℕ) : ℚ :=
  ((l.map fun x => |(x : ℚ) - (l.sum : ℚ) / l.length|).sum) / l.length

/-- The next term after the list `l`: the least k greater than the last element of `l`
such that the average deviation of `l ++ [k]` is an integer. -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {k : ℕ | (l.getLast?.getD 0) < k ∧ ∃ z : ℤ, avgDev (l ++ [k]) = z}

/-- `terms n` is the list of the first n+1 terms. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [nextTerm (terms n)]

/-- The sequence a(n) for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLast?.getD 0

theorem main : ∃ c : ℝ, (8 : ℝ) / 100 < c ∧ c < (1 : ℝ) / 10 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 3) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a370488

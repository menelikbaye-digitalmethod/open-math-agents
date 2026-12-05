import Mathlib

/-!
# OEIS A391715: growth rate of denominators of convergents built from A072193

Source: https://oeis.org/A391715
Credit: @max-otc

Claim: the n-th root of a(n) tends to Lévy's constant exp(π²/(12 log 2)) (A086702) as n → ∞.
Conventions: A072193 is the concatenation, over n ≥ 2 and 1 ≤ k ≤ n-1, of the continued fraction
terms of k/n after the leading 0 (the last term is ≥ 2 unless the list is [1]), indexed from 1.
a(n), n ≥ 1, is the denominator of [0; c 1, ..., c n], given by the continuant recurrence
q 0 = 1, q 1 = c 1, q (m+2) = c (m+2) * q (m+1) + q m.
Lévy's constant is written in its closed form exp(π²/(12 log 2)).
-/

namespace OMA.S_oeis_a391715

/-- Continued fraction terms (after the leading 0) of the rational a/b with a < b, by Euclid. -/
def cfList (a b : ℕ) : List ℕ :=
  if h : a = 0 then [] else (b / a) :: cfList (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- Concatenation of the rows for denominators n = 2, ..., N+1. -/
def L (N : ℕ) : List ℕ :=
  (List.range' 2 N).flatMap (fun n => (List.range' 1 (n - 1)).flatMap (fun k => cfList k n))

/-- A072193 with offset 1. -/
def c (i : ℕ) : ℕ := (L (i + 2)).getD (i - 1) 0

/-- Continuant denominators of [0; c 1, ..., c m]. -/
def q : ℕ → ℕ
  | 0 => 1
  | 1 => c 1
  | (m + 2) => c (m + 2) * q (m + 1) + q m

/-- A391715 with offset 1. -/
def a (n : ℕ) : ℕ := q n

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop
    (nhds (Real.exp (Real.pi ^ 2 / (12 * Real.log 2)))) := by
  sorry

end OMA.S_oeis_a391715

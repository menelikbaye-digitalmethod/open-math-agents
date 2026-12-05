import Mathlib

open Finset

namespace OMA.S_oeis_a368609

def InRow (n k : ℕ) : Prop := 0 < k ∧ k*(k+1) ≤ 2*n

/-- A249223 counts divisors in the half-open interval (k/2,k]. -/
def width (n k : ℕ) : ℕ :=
  ((Icc 1 k).filter fun d => k < 2*d ∧ d ∣ n).card

/-- Membership in A071561, using squared bounds for the middle divisors. -/
def NoMiddle (n : ℕ) : Prop :=
  0 < n ∧ ∀ d : ℕ, d ∣ n → ¬ (n ≤ 2*d^2 ∧ d^2 < 2*n)

/-- The published central-gap formula for A368945. The parameters t and s
are respectively the last column and the rightmost column of width one
in row n of A249223. -/
def HasGap (n : ℕ) (value : ℤ) : Prop :=
  ∃ t s : ℕ, IsGreatest {k | InRow n k} t ∧ width n t = 0 ∧
    IsGreatest {k | InRow n k ∧ width n k = 1} s ∧
    value = 2 * ⌈((n : ℝ)+1)/((s : ℝ)+1) - ((s : ℝ)+1)/2⌉ - 2

/-- Every nonnegative even integer occurs in A368609. -/
theorem main : ∀ r : ℕ, ∃ n, NoMiddle n ∧ HasGap n (2 * (r : ℤ)) := by
  sorry

end OMA.S_oeis_a368609

import Mathlib

namespace OMA.S_oeis_a369093

/-- The k-th triangular number. -/
def triangular (k : ℕ) : ℕ := (k+1).choose 2

/-- The positive terms of A369093 up to and including X. -/
def entries (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun k =>
    ArithmeticFunction.sigma 1 k ∣ triangular k + triangular (k+1)

/-- Includes the term 1. -/
def exceptions (X : ℕ) : Finset ℕ := (entries X).filter fun n => ¬n.Prime

open Filter Topology

theorem main :
    (∀ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((exceptions X).card : ℝ) ≤ C*X/(Real.log X)^B) ∧
    Tendsto (fun X : ℕ => (X.primeCounting : ℝ)/(entries X).card) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a369093

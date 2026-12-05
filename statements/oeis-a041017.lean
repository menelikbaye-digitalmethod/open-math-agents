import Mathlib

namespace OMA.S_oeis_a041017

/-- Complete quotients in the ordinary simple continued fraction of √12. -/
noncomputable def complete : ℕ → ℝ
  | 0 => Real.sqrt 12
  | i+1 => 1 / Int.fract (complete i)

/-- The denominators of the successive simple continued-fraction convergents. -/
noncomputable def cfDen : ℕ → ℤ
  | 0 => 1
  | 1 => ⌊complete 1⌋
  | i+2 => ⌊complete (i+2)⌋ * cfDen (i+1) + cfDen i

/-- Adjacent denominator pairs for [3; 2, 6, 2, 6, ...], the simple
continued fraction of √12. Each step appends partial quotients 6 and 2. -/
def denPair : ℕ → ℤ × ℤ
  | 0 => (1,2)
  | i+1 => let (q,r) := denPair i; (q+6*r,r+2*(q+6*r))

/-- The nearest-square difference A227790. -/
def gap (n : ℤ) : ℤ :=
  let f := Int.sqrt (3*n^2)
  min (3*n^2-f^2) ((f+1)^2-3*n^2)

def record (n : ℤ) : Prop := 0 < n ∧
  ∀ j : ℤ, 0 < j → j < n → gap j*n < gap n*j

def Statement : Prop :=
  (∀ n : ℤ, record n ↔ ∃ i : ℕ, n=cfDen i) ∧
  IsLUB {x : ℝ | ∃ n : ℤ, 0 < n ∧ x=(gap n:ℝ)/n} (Real.sqrt 3)

theorem main : Statement := by sorry
end OMA.S_oeis_a041017

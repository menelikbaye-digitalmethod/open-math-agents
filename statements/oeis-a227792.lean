import Mathlib
namespace OMA.S_oeis_a227792

/-- The coefficient sequence of Stephan's rational function, with its five
initial coefficients and the homogeneous recurrence beyond the numerator. -/
def coeff : ℕ → ℤ
  | 0 => 1 | 1 => 6 | 2 => 23 | 3 => 35 | 4 => 134
  | k+5 => 6*coeff (k+3)-coeff (k+1)

/-- Distance from 2n² to the nearest square (A087060). -/
def gap (n : ℤ) : ℤ :=
  let f := Int.sqrt (2*n^2)
  min (2*n^2-f^2) ((f+1)^2-2*n^2)

/-- A067060 in its published repeating four-element blocks. -/
def perm (n : ℤ) : ℤ :=
  4*((n-1)/4) + (if n%4=1 then 3 else if n%4=2 then 1 else if n%4=3 then 4 else 2)

/-- Strict positive-index records of the normalized values h(n)/n. -/
def record (h : ℤ → ℤ) (n : ℤ) : Prop := 0 < n ∧
  ∀ j : ℤ, 0 < j → j < n → h j*n < h n*j

/-- Clearing the denominator gives exactly Stephan's rational generating function. -/
def Expansion : Prop :=
  let F : PowerSeries ℤ := PowerSeries.mk coeff
  let X : PowerSeries ℤ := PowerSeries.X
  F - 6 • (F*X^2) + F*X^4 = 1+6•X+17•X^2-X^3-3•X^4

noncomputable def running : ℕ → ℝ
  | 0 => 0
  | k+1 => max (running k) ((gap (k+1):ℝ)/(k+1))

def Statement : Prop := Expansion ∧
  Filter.Tendsto running Filter.atTop (nhds (Real.sqrt 2)) ∧
  (∀ n : ℤ, record perm n ↔ n=1) ∧ ¬record perm (coeff 1) ∧
  (∀ n : ℤ, record gap n ↔ ∃ i : ℕ, n=coeff i) ∧
  StrictMono coeff ∧ IsLUB {x : ℝ | ∃ n : ℤ, 0<n ∧ x=(gap n:ℝ)/n} (Real.sqrt 2)

theorem main : Statement := by sorry
end OMA.S_oeis_a227792

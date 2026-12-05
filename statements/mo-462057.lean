import Mathlib

/-!
# Is the standard-generator distance on the finite Heisenberg group asymptotically Gaussian?

Source: https://mathoverflow.net/questions/462057
Credit: @Venkat-RJ

This is Question 2 for the two standard generators and their inverses.
The modulus tends to infinity and the rank stays fixed. Sample a uniform
group element and standardize its distance from the identity by its own mean
and standard deviation. Does its distribution converge to the standard normal?

An upper unitriangular matrix is recorded as (top middle, middle right, top right).
Product Lebesgue measure on the unit cube gives three independent quantiles.
Rounding n times each quantile down, modulo n, gives a uniform point for n > 0.
The normalization by n before standardization leaves the standardized variable
unchanged. Values at small moduli with zero variance do not affect the limit.

Question 1 about diameter and Question 3 about other nilpotent groups are outside
the scope of this statement. The source author's later comment questions the
Gaussian prediction at fixed rank.
-/

namespace OMA.S_mo_462057

open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

variable {n : ℕ}

structure Point (n : ℕ) where
  x : ZMod n
  y : ZMod n
  z : ZMod n

inductive Letter where
  | x (positive : Bool)
  | y (positive : Bool)

def sign (u : Bool) : ZMod n := if u then 1 else -1

/-- Left multiplication by a standard horizontal generator or its inverse,
in coordinates (top middle, middle right, top right). -/
def step : Letter → Point n → Point n
  | .x u, p => ⟨sign u + p.x, p.y, sign u * p.y + p.z⟩
  | .y v, p => ⟨p.x, sign v + p.y, p.z⟩

def endpoint {n : ℕ} : List Letter → Point n
  | [] => ⟨0, 0, 0⟩
  | l :: w => step l (endpoint w)


noncomputable def distance (p : Point n) : ℕ :=
  sInf {k | ∃ w : List Letter, endpoint w = p ∧ w.length = k}

abbrev Cube := I × I × I

noncomputable def residue (n : ℕ) (u : ℝ) : ZMod n := (⌊(n : ℝ) * u⌋₊ : ℕ)

noncomputable def sampleDistance (n : ℕ) (s : Cube) : ℝ :=
  (distance (⟨residue n s.1, residue n s.2.1, residue n s.2.2⟩ : Point n) : ℝ) / n

noncomputable def standardized (n : ℕ) (s : Cube) : ℝ :=
  (sampleDistance n s - ∫ x, sampleDistance n x) /
    Real.sqrt (variance (sampleDistance n) volume)

theorem main : TendstoInDistribution standardized atTop (fun x : ℝ => x)
    (fun _ => (volume : Measure Cube)) (gaussianReal 0 1) := by
  sorry

end OMA.S_mo_462057

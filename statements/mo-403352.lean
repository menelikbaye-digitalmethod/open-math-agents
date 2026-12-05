import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three moments of a spherical correlation kernel

Source: https://mathoverflow.net/questions/403352
Formalization: @davidNbreslauer.

For radius sqrt(d) the first two coordinates have planar density kernel d 0.
Applying (x,y) ↦ (x,q*x+sqrt(1-q²)*y) gives kernel d q for |q|<1.
The disk-projection density is the standard coordinate marginal of sphere
surface probability. We use it to specify the finite-dimensional averages.
-/

namespace OMA.S_mo_403352
open MeasureTheory
noncomputable section

def weight (d : ℕ) (c u : ℝ) : ℝ :=
  if u < (d:ℝ) then (1 - u/d)^(((d:ℝ)-c)/2) else 0

def kernel (d : ℕ) (q x y : ℝ) : ℝ :=
  ((d:ℝ)-2)/(2*Real.pi*(d:ℝ)*Real.sqrt (1-q^2)) *
  (max 0 (1-(x^2-2*q*x*y+y^2)/((d:ℝ)*(1-q^2))))^(((d:ℝ)-4)/2)

def gaussianDensity (x : ℝ) := Real.exp (-x^2/2)/Real.sqrt (2*Real.pi)

def spherical (d : ℕ) (h : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ p : ℝ×ℝ, h p.1 * h p.2 * kernel d q p.1 p.2

def sphericalDiagonal (d : ℕ) (h : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ×ℝ, h p.1 ^ 2 * kernel d 0 p.1 p.2

/-- The perfect-correlation cases use the one-dimensional marginal directly. -/
def correlation (d : ℕ) (h : ℝ → ℝ) (q : ℝ) : ℝ :=
  if q=1 then sphericalDiagonal d h else if q = -1 then
    ∫ p : ℝ×ℝ, h p.1 * h (-p.1) * kernel d 0 p.1 p.2
  else spherical d h q

open Filter Topology

theorem main : ∀ h : ℝ → ℝ, Measurable h →
    Integrable (fun x => h x ^ 2 * gaussianDensity x) →
    (∀ d : ℕ, 8 ≤ d → HasDerivAt (correlation d h)
      (∫ p : ℝ×ℝ, h p.1 * h p.2 * (((d:ℝ)-2)/(2*Real.pi*(d:ℝ)) *
        (((d:ℝ)-4)/(d:ℝ)) * p.1 * p.2 * weight d 6 (p.1^2+p.2^2))) 0) ∧
    Tendsto (fun d : ℕ => correlation d h 0) atTop
      (𝓝 ((∫ x : ℝ, h x * gaussianDensity x)^2)) ∧
    Tendsto (fun d : ℕ => deriv (correlation d h) 0) atTop
      (𝓝 ((∫ x : ℝ, x * h x * gaussianDensity x)^2)) ∧
    Tendsto (fun d : ℕ => correlation d h 1) atTop
      (𝓝 (∫ x : ℝ, h x^2 * gaussianDensity x)) := by
  sorry

end
end OMA.S_mo_403352

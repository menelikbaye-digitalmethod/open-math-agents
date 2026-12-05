import Mathlib

/-!
# Expected area of the union of random disks

Source: https://mathoverflow.net/questions/106250
Credit: @strickvl

Centers are sampled independently from normalized area on the region.
The identity below gives the expected area for every sample size. The three
limits identify the leading term of the expected uncovered area for a disk,
a square, and each regular polygon of fixed circumradius.
-/

namespace OMA.S_mo_106250

namespace CoverageLaw
open Set MeasureTheory Metric
open scoped ENNReal

abbrev Plane := ℂ

noncomputable def centerLaw (S : Set Plane) : Measure Plane := (volume S)⁻¹ • volume.restrict S

def covered {n : ℕ} (r : ℝ) (c : Fin n → Plane) : Set Plane :=
  {x | ∃ i : Fin n, dist (c i) x ≤ r}

noncomputable def expected (μ : Measure Plane) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ c, volume (covered r c) ∂(Measure.pi fun _ : Fin n => μ)

noncomputable def overlap (S : Set Plane) (r : ℝ) (x : Plane) : ℝ≥0∞ :=
  volume (closedBall x r ∩ S) / volume S

end CoverageLaw

namespace CoverageAnswer
open Real

noncomputable def circleCoefficient (R r : ℝ) : ℝ :=
  let b := ((4*Real.sqrt 2/3)*Real.sqrt (R*r/(R+r))) / (π*R^2)
  2*π*(R+r)*b^(-(2/3):ℝ)*Real.Gamma (5/3)

end CoverageAnswer

namespace CoveragePolygon
open Set

def square (s : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 s ∧ z.im ∈ Icc 0 s}

end CoveragePolygon

namespace CoverageRegularPolygon
open Set Real
noncomputable section

def angle (k : ℕ) : ℝ := π/k

def direction (t : ℝ) : ℂ := ⟨cos t,sin t⟩

def vertex (k : ℕ) (R : ℝ) (j : Fin k) : ℂ := R • direction (2*((j:ℝ)*angle k))

def polygon (k : ℕ) (R : ℝ) : Set ℂ := convexHull ℝ (range (vertex k R))

end
end CoverageRegularPolygon

namespace CoverageRegularAnswer
open Set MeasureTheory Real CoverageRegularPolygon

noncomputable def polyArea (k : ℕ) (R : ℝ) : ℝ :=
  k*R^2*sin (2*angle k)/2

noncomputable def constant (k : ℕ) (R r : ℝ) : ℝ :=
  2*k * ((r*sqrt π/2) * ∫ θ in Ioo 0 (angle k),
    sqrt (2*polyArea k R*(sin (angle k)^2-sin θ^2)/sin (2*angle k)))

end CoverageRegularAnswer

open MeasureTheory Metric Real Filter Set CoverageLaw
open scoped ENNReal Topology

theorem main :
    (∀ (S : Set ℂ), volume S ≠ 0 → volume S ≠ ∞ → ∀ (n : ℕ) (r : ℝ),
      expected (centerLaw S) n r = ∫⁻ x, 1-(1-overlap S r x)^n ∂volume) ∧
    (∀ R r : ℝ, 0 < R → 0 < r →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        (π*(R+r)^2-(expected (centerLaw (closedBall 0 R)) n r).toReal))
        atTop (𝓝 (CoverageAnswer.circleCoefficient R r))) ∧
    (∀ s r : ℝ, 0 < s → 0 < r →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
        (s^2+4*s*r+π*r^2-(expected (centerLaw (CoveragePolygon.square s)) n r).toReal))
        atTop (𝓝 (2*sqrt 2*r*s*(Gamma (3/4))^2))) ∧
    (∀ (k : ℕ) (R r : ℝ), 3 ≤ k → 0 < R → 0 < r →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
        (CoverageRegularAnswer.polyArea k R + 2*k*R*sin (CoverageRegularPolygon.angle k)*r + π*r^2 -
          (expected (centerLaw (CoverageRegularPolygon.polygon k R)) n r).toReal))
        atTop (𝓝 (CoverageRegularAnswer.constant k R r))) := by
  sorry

end OMA.S_mo_106250

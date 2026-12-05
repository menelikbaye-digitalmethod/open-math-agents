import Mathlib

/-!
# Neumann endpoint conditions for a singular Sturm–Liouville problem

Source: https://mathoverflow.net/questions/392003
Credit: @matteson

The source's final question asks whether eigenfunctions of
  (θ y')' + λ θ y = 0 on (0,R)
with θ(t) ~ t^a at 0 and θ(t) ~ (R-t)^a at R, and with zero limiting
weighted flux θ y' at both ends, also satisfy y'(0)=y'(R)=0.

We use the usual weighted-L² meaning of eigenfunction: a nonzero classical
solution in L²((0,R), θ(t) dt), with the stated zero-flux conditions. The
nonnegative real spectral parameter is as in the source. No boundedness of y,
endpoint differentiability of θ, or regularity of θ'/θ at an endpoint is
assumed. The weight is smooth and positive only on the open interval.

The exponent is positive because the question specifies vanishing power
weights. This includes the limit-circle range 1≤a<3 and the limit-point range
a≥3 discussed in the source. The symbols ~ are read in their usual ratio-1
sense. All limits are one-sided, from inside (0,R).

Since the eigenfunction is initially defined only on (0,R), the endpoint
conclusion is expressed by an extension to [0,R] whose one-sided classical
derivatives at 0 and R are zero. Values of the total Lean representatives
outside that interval impose no conditions. No discrete-spectrum theorem or
limit-circle/limit-point classification is asserted here: those motivate the
boundary-regularity question rather than being its requested conclusion.
-/

namespace OMA.S_mo_392003

open Filter Topology MeasureTheory
open scoped ContDiff

/-- The weighted measure θ(t) dt on the open interval of the differential equation. -/
noncomputable def weightedMeasure (R : ℝ) (θ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 R)).withDensity (fun t => ENNReal.ofReal (θ t))

def HasPowerEndpoints (R a : ℝ) (θ : ℝ → ℝ) : Prop :=
  Tendsto (fun t => θ t / t ^ a) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun t => θ t / (R - t) ^ a) (𝓝[<] R) (𝓝 1)

/-- Classical weighted-L² eigenfunctions with the zero-flux endpoint conditions. -/
def IsEigenfunction (R : ℝ) (θ : ℝ → ℝ) (eigenvalue : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Set.Ioo 0 R) ∧
    MemLp y 2 (weightedMeasure R θ) ∧
    (∃ t ∈ Set.Ioo 0 R, y t ≠ 0) ∧
    (∀ t ∈ Set.Ioo 0 R,
      deriv (fun s => θ s * deriv y s) t + eigenvalue * θ t * y t = 0) ∧
    Tendsto (fun t => θ t * deriv y t) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun t => θ t * deriv y t) (𝓝[<] R) (𝓝 0)

/-- Endpoint values and one-sided ordinary derivatives, without assuming them a priori. -/
def HasNeumannExtension (R : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ Y : ℝ → ℝ, Set.EqOn Y y (Set.Ioo 0 R) ∧
    ContinuousOn Y (Set.Icc 0 R) ∧
    HasDerivWithinAt Y 0 (Set.Icc 0 R) 0 ∧
    HasDerivWithinAt Y 0 (Set.Icc 0 R) R

theorem main :
    ∀ R a : ℝ, 0 < R → 0 < a →
    ∀ θ : ℝ → ℝ,
      ContDiffOn ℝ ∞ θ (Set.Ioo 0 R) →
      (∀ t ∈ Set.Ioo 0 R, 0 < θ t) → HasPowerEndpoints R a θ →
    ∀ eigenvalue : ℝ, 0 ≤ eigenvalue → ∀ y : ℝ → ℝ,
      IsEigenfunction R θ eigenvalue y → HasNeumannExtension R y := by
  sorry

end OMA.S_mo_392003

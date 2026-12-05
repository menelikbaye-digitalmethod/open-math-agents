import Mathlib

namespace OMA.S_mo_255950

open Filter MeasureTheory
open scoped Topology ENNReal

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

def IsSBV {N : ℕ} (Ω : Set (Space N)) (u : Space N → ℝ) : Prop :=
  IntegrableOn u Ω ∧
    ∃ (D : Fin N → SignedMeasure (Space N)) (J : ℕ → Set (Space N)),
      (∀ k, MeasurableSet (J k) ∧ J k ⊆ Ω ∧
        Measure.hausdorffMeasure ((N : ℝ) - 1) (J k) < ⊤) ∧
      ∀ i,
        (SignedMeasure.totalVariation ((D i).restrict (Ω \ ⋃ k, J k))) ≪ volume ∧
        ∀ φ : Space N → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
            -(∫ᵛ x in Ω, φ x ∂•(D i))

def HasZeroDensityAt {N : ℕ} (s : Set (Space N)) (x : Space N) : Prop :=
  Tendsto (fun r : ℝ => volume (Metric.ball x r ∩ s) / (ENNReal.ofReal r) ^ N)
    (𝓝[>] (0 : ℝ)) (𝓝 0)

def SInfinity {N : ℕ} (Ω : Set (Space N)) (u : Space N → ℝ) : Set (Space N) :=
  {x ∈ Ω | (∀ t : ℝ, ¬ HasZeroDensityAt {y ∈ Ω | t < u y} x) ∧
    ∃ t : ℝ, HasZeroDensityAt {y ∈ Ω | u y < t} x}

/--
JumpJump, https://mathoverflow.net/questions/255950.

The first question for N > 1 asks whether the ambient closure of the set where
the approximate representative of an SBV function takes the value +∞ always
has finite (N − 1)-dimensional Hausdorff measure.

The opening sentence gives the Euclidean metric, Lebesgue volume and an open
bounded domain. The real-valued input models the underlying almost-everywhere
class on that domain. For the special bounded variation in the same sentence,
the signed measures are the coordinate distributional derivatives on Ω. Their
restrictions off the union of the Borel sets of finite codimension-one
Hausdorff measure are absolutely continuous. For a BV derivative, this
concentration condition on its singular part is equivalent to vanishing of
the Cantor part.

The sentence identifying the representative refers to Evans and Gariepy,
1992, p. 213. Its pointwise value is the mean of the approximate upper and
lower limits defined on p. 209. This mean is +∞ exactly when the upper limit
is +∞ and the lower limit is greater than −∞. Opposite infinite limits give
an undefined mean. In terms of the density tests in the book, the set of
real upper thresholds with zero-density superlevel set must be empty, and the
set of real lower thresholds with zero-density sublevel set must be nonempty.
The level sets are intersected with Ω, since every x tested is interior.

The sentence asking about the closure uses ambient closure in Euclidean space
and Hausdorff measure in dimension N − 1. Mathlib's Hausdorff normalization
preserves the finiteness being asked about. The preceding citation of the
Hausdorff nullity of SInfinity supplies background for that question.

Controls in dimension two used a 240 by 240 midpoint grid at radii 1/8,
1/32 and 1/128 and thresholds −1, 1/2 and 2. The scaled superlevel and
sublevel areas matched the exact disk, half-disk or empty areas within
0.003 for a constant, a planar step, a full positive pole, a positive pole
on one side only and poles of opposite signs on opposite sides. At the
center the density criterion includes the full and one-sided positive poles.

Not stated here: the N = 1 observation lies outside the stated range. The
conditional essential boundedness away from the closure is a separate question.
-/
theorem main : ∀ (N : ℕ), 1 < N → ∀ (Ω : Set (Space N)),
    IsOpen Ω → Bornology.IsBounded Ω → ∀ (u : Space N → ℝ), IsSBV Ω u →
      Measure.hausdorffMeasure ((N : ℝ) - 1) (closure (SInfinity Ω u)) < ⊤ := by
  sorry

end OMA.S_mo_255950

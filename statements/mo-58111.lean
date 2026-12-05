import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# analogue of GUE and Ginibre in higher dimensions

Source: https://mathoverflow.net/questions/58111

The configuration space is the product of \(N\) copies of \(\mathbb R^d\) with
Lebesgue measure. Squared Euclidean length is the sum of the squared coordinates.
The interaction multiplies the Euclidean distances over ordered distinct pairs.
Each unordered pair occurs in both orders, giving the squared distances in the
question. The size parameter \(n\) indexes \(N=n+1\).

The theorem gives the asymptotic radial law of the first labeled point at the
scale of the displayed density. For every fixed radius the probability of the
closed ball about the origin tends to zero, so the radius tends to positive
infinity in probability. The weight has a positive finite integral.
-/

open scoped BigOperators Topology
open Filter MeasureTheory

namespace OMA.S_mo_58111

/-- A labeled configuration of \(n+1\) points in \(\mathbb R^d\). -/
abbrev Configuration (d n : ℕ) := Fin (n + 1) → Fin d → ℝ

/-- Squared Euclidean length in coordinates. -/
def squaredLength {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ a, x a ^ 2

/-- The unnormalized density with respect to product Lebesgue measure. -/
noncomputable def weight {d n : ℕ} (z : Configuration d n) : ℝ :=
  Real.exp (-(∑ i, squaredLength (z i))) *
    ∏ i, ∏ j, if i = j then 1 else Real.sqrt (squaredLength (z i - z j))

/-- The normalizing integral. -/
noncomputable def partition (d n : ℕ) : ℝ :=
  ∫ z : Configuration d n, weight z

/-- The first radial marginal evaluated on \([0,R]\). -/
noncomputable def radialCDF (d n : ℕ) (R : ℝ) : ℝ :=
  (∫ z in {z : Configuration d n | squaredLength (z 0) ≤ R ^ 2}, weight z) /
    partition d n

theorem main :
    ∀ d : ℕ, 3 ≤ d →
      (∀ n : ℕ, Integrable (weight (d := d) (n := n)) ∧ 0 < partition d n) ∧
      ∀ R : ℝ, 0 ≤ R → Tendsto (fun n : ℕ ↦ radialCDF d n R) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_58111

import Mathlib

/-!
# Estimate a function given an estimate of its Laplacian

Source: https://mathoverflow.net/questions/297586
Credit: @Aryan-Poonacha

Is it true that ‖f_λ‖_{C⁰((1/2)B)} tends to zero as λ tends to +∞?
Both balls are open. The Laplacian is the sum of the second directional
derivatives along the coordinate unit vectors. Only values on the unit
ball enter the assumptions for λ > 0.

The question had no accepted answer on 2026-11-29 UTC. The answer and proof
here are this submission's own. The follow-up asking for more precise rates
and estimates of derivatives is omitted.
-/

namespace OMA.S_mo_297586

open MeasureTheory Metric Filter
open scoped ContDiff Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def partialD {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i)

noncomputable def lap {n : ℕ} (f : Space n → ℝ) (x : Space n) :=
  ∑ i, partialD i (partialD i f) x

theorem main :
    ∀ (n : ℕ) (f : ℝ → Space n → ℝ),
      (∀ l > 0, ContDiffOn ℝ ∞ (f l) (ball 0 1)) →
      (∀ l > 0, ∀ x ∈ ball (0 : Space n) 1, 0 ≤ f l x) →
      (∀ l > 0, IntegrableOn (fun x => |f l x|^2) (ball 0 1) ∧
        (∫ x in ball 0 1, |f l x|^2) ≤ 1) →
      (∀ l > 0, ∀ x ∈ ball (0 : Space n) 1, l * f l x ≤ lap (f l) x) →
      Tendsto (fun l => sSup ((fun x => |f l x|) '' ball (0 : Space n) (1/2))) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_297586

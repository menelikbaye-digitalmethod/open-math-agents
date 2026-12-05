import Mathlib

/-! Source: https://mathoverflow.net/questions/468782/discretization-of-oscillating-integral
The available samples are at `a, 2a, ..., Na`. The rule integrates the known weight
times the affine amplitude interpolant, extrapolating on the unsampled first cell.
It uses only the available samples and has two error bounds under a second derivative
bound, including one that depends on the variation of a primitive of the weight.
-/

open MeasureTheory Set Finset
open scoped Interval

namespace OMA.S_mo_468782

noncomputable def slopeOf (f : ℝ → ℝ) (u v : ℝ) : ℝ := (f v-f u)/(v-u)
noncomputable def affine (f : ℝ → ℝ) (u v x : ℝ) : ℝ := f u+slopeOf f u v*(x-u)

noncomputable def grid (a : ℝ) (i : ℕ) : ℝ := (i:ℝ)*a
noncomputable def firstNode (a : ℝ) (j : ℕ) : ℝ := grid a (max 1 j)
noncomputable def secondNode (a : ℝ) (j : ℕ) : ℝ := grid a (max 1 j+1)

/-- The data-dependent rule. On `[0,a]` it uses the line through `a` and `2a`. -/
noncomputable def rule (f g : ℝ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, ∫ x in grid a j..grid a (j+1), g x * affine f (firstNode a j) (secondNode a j) x

/-- The weight obtained by integrating the pointwise interpolation error bound. -/
noncomputable def errorWeight (g : ℝ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, ∫ x in grid a j..grid a (j+1),
    |g x| * |(x-firstNode a j)*(x-secondNode a j)|

noncomputable def cancellationWeight (G : ℝ → ℝ) (a : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, (if j=0 then (2:ℝ) else 1) *
    ∫ x in grid a j..grid a (j+1), |G x-G (grid a j)|

theorem main : ∀ (f g : ℝ → ℝ) (a M : ℝ) (N : ℕ),
    0 < a → 2 ≤ N → 0 ≤ M → ContDiff ℝ 2 f → Continuous g →
    (∀ x ∈ Icc 0 (grid a N), |deriv (deriv f) x| ≤ M) →
    (∀ f' : ℝ → ℝ, (∀ i : ℕ, 1 ≤ i → i ≤ N → f' (grid a i)=f (grid a i)) →
      rule f' g a N = rule f g a N) ∧
    |(∫ x in (0:ℝ)..grid a N, g x*f x)-rule f g a N| ≤ M/2*errorWeight g a N ∧
    ∀ G : ℝ → ℝ, (∀ x : ℝ, HasDerivAt G (g x) x) →
      |(∫ x in (0:ℝ)..grid a N, g x*f x)-rule f g a N| ≤ M*a*cancellationWeight G a N := by sorry

end OMA.S_mo_468782

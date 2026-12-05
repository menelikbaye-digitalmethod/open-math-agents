import Mathlib
/-! # Do geodesics avoid regions where the curvature diverges?
https://mathoverflow.net/questions/432371

On the half-plane use the metric A² dx² + B² dy². A geodesic graph over x
satisfies the first integral of the length equation: its y-momentum is constant.
Hits expresses continuation of this graph to x = 0 with finite ordinate and slope.
-/
namespace OMA.S_mo_432371
noncomputable def K (A B : ℝ → ℝ) (x : ℝ) :=
  -deriv (fun r => deriv B r / A r) x / (A x * B x)
def Hits (A B : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  ∃ (y v : ℝ → ℝ) (c : ℝ),
    ContinuousOn y (Set.Icc 0 p.1) ∧ ContinuousOn v (Set.Icc 0 p.1) ∧
    y p.1 = p.2.1 ∧ v p.1 = p.2.2 ∧
    ∀ x ∈ Set.Ioc 0 p.1, HasDerivAt y (v x) x ∧
      B x ^ 2 * v x / Real.sqrt (A x ^ 2 + B x ^ 2 * v x ^ 2) = c
theorem main : ∃ A B : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) A ∧ ContDiff ℝ (⊤ : ℕ∞) B ∧
    A 0 = 0 ∧ (∀ x > 0, 0 < A x ∧ 0 < B x) ∧
    Filter.Tendsto (K A B) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, 0 < p.1 ∧ Hits A B p := by sorry
end OMA.S_mo_432371

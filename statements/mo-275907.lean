import Mathlib
/-! # A criterion for a differential equation to be realized as an Euler-Lagrange equation on the infinite dimensional space
https://mathoverflow.net/questions/275907

An integral (zero circulation) test on a star-shaped Banach chart, for a prescribed continuous first variation. Only triangles lying in the chart are tested. -/
namespace OMA.S_mo_275907
open Set
noncomputable def work {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → E →L[ℝ] ℝ) (x y : E) : ℝ := ∫ t in (0:ℝ)..1, A (x + t • (y-x)) (y-x)
theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (U : Set E) (a : E), IsOpen U → a ∈ U → StarConvex ℝ a U → ∀ (A : E → E →L[ℝ] ℝ), ContinuousOn A U → ((∃ S : E → ℝ, ∀ x ∈ U, HasFDerivAt S (A x) x) ↔ ∀ x ∈ U, ∀ y ∈ U, segment ℝ x y ⊆ U → work A a x + work A x y = work A a y) := by sorry
end OMA.S_mo_275907

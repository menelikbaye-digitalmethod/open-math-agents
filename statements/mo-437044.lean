import Mathlib
/-! # Complex manifold with conjugate complex structure
https://mathoverflow.net/questions/437044

We use atlas coordinates in ℂⁿ. The inverse chart expression starts in a conjugated chart. The criterion uses real differentiability and conjugate-linearity of the differential in ordinary charts, in both directions. -/
namespace OMA.S_mo_437044
open scoped Manifold ContDiff
abbrev V (n : ℕ) := Fin n → ℂ
noncomputable def C (n : ℕ) : V n ≃L[ℝ] V n := ContinuousLinearEquiv.piCongrRight (fun _ => Complex.conjCLE)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (V n) M]
def InCharts (f : M → M) (P : (V n → V n) → V n → Prop) : Prop :=
  ∀ x : M, ∀ a ∈ atlas (V n) M, ∀ b ∈ atlas (V n) M, x ∈ a.source → f x ∈ b.source → P (b ∘ f ∘ a.symm) (a x)
def Anti (g : V n → V n) (x : V n) : Prop := ∃ L : V n →L[ℝ] V n, HasFDerivAt g L x ∧ ∀ (z : ℂ) v, L (z • v) = (star z) • L v
theorem main : ∀ (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M] [T2Space M]
 [ChartedSpace (V n) M] [IsManifold (𝓘(ℂ, V n)) ω M],
 (∃ f : M ≃ₜ M, InCharts f (fun g x => DifferentiableAt ℂ (C n ∘ g) x) ∧ InCharts f.symm (fun g x => DifferentiableAt ℂ (g ∘ C n) (C n x))) ↔
 (∃ f : M ≃ₜ M, InCharts f (Anti (n := n)) ∧ InCharts f.symm (Anti (n := n))) := by sorry
end OMA.S_mo_437044

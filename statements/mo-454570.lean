import Mathlib

/-! # What is the topology on the space of differential forms?
https://mathoverflow.net/questions/454570

We use the weak smooth (compact-open in all spatial derivatives) topology,
in charts on a real smooth manifold without boundary. -/
namespace OMA.S_mo_454570
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [hm : IsManifold 𝓘(ℝ,E) ∞ M]
abbrev Raw (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] := (x : M) → TangentSpace 𝓘(ℝ,E) x [⋀^Fin 2]→L[ℝ] ℝ
noncomputable def coeff (w : Raw E M) (c : M) (y : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  (w ((chartAt E c).symm y)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E c).symm y)
structure Form (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] where
  val : Raw E M
  smooth : ∀ c, ContDiffOn ℝ ∞ (coeff val c) (chartAt E c).target
noncomputable def jet (w : Form E M) (c : M) (k : ℕ) : C((chartAt E c).target, E [×k]→L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) :=
  ⟨fun y => iteratedFDerivWithin ℝ k (coeff w.val c) (chartAt E c).target y, continuousOn_iff_continuous_domRestrict.mp ((w.smooth c).continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast (show (k : ENat) ≤ ⊤ from le_top)) (chartAt E c).open_target.uniqueDiffOn)⟩
noncomputable instance formTopology : TopologicalSpace (Form E M) := TopologicalSpace.induced (fun w => fun (p : M × ℕ) => jet w p.1 p.2) inferInstance
abbrev Symp (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] := {w : Form E M // (∀ c y, y ∈ (chartAt E c).target → extDeriv (coeff w.val c) y = 0) ∧ ∀ x v, (∀ u, w.val x ![v,u] = 0) → v = 0}
include hm in
theorem main : ∀ {P : Type*} [TopologicalSpace P] (f : P → Symp E M), Continuous f ↔ ∀ (c : M) (k : ℕ), Continuous (fun p : P × (chartAt E c).target => jet (f p.1).val c k p.2) := by sorry
end OMA.S_mo_454570

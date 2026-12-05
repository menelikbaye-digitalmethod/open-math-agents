import Mathlib
/-! Number of rational points of a connected reductive group in a compact subset
https://mathoverflow.net/questions/470101

GL₂ over Q, with its adelic points split into real and finite factors. Take the
upper triangular parabolic, ω={1}, k=1 and a=diag(t,1) at infinity. The sole
positive root evaluates to t. Both proposed uniform estimates fail.
-/
namespace OMA.S_mo_470101
open Set MeasureTheory
open scoped Pointwise
abbrev F := IsDedekindDomain.FiniteAdeleRing ℤ ℚ
abbrev G := GL (Fin 2) ℝ × GL (Fin 2) F
noncomputable def rat (g : GL (Fin 2) ℚ) : G := (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g, Matrix.GeneralLinearGroup.map (algebraMap ℚ F) g)
noncomputable def a (t : ℝ) (ht : 0 < t) : G := (Matrix.GeneralLinearGroup.mkOfDetNeZero !![t,0;0,1] (by simpa [Matrix.det_fin_two] using ht.ne'), 1)
noncomputable def box (B : Set G) (t : ℝ) (ht : 0 < t) := (fun g => a t ht * g * (a t ht)⁻¹) '' B
theorem main : ∀ (μ : @Measure G (borel G)) [@Measure.IsHaarMeasure G _ _ (borel G) μ] (B U : Set G), IsCompact B → (1 : G) ∈ B → 0 < μ.real B → IsCompact U → U ∈ nhds (1 : G) → U⁻¹ = U → 0 < μ.real U →
  (¬ ∃ c : ℝ, 0 < c ∧ ∀ (t : ℝ) (ht : 0 < t), μ.real (U * box B t ht * U) ≤ c * μ.real B * t) ∧
  (¬ ∃ c : ℝ, 0 < c ∧ ∀ (t : ℝ) (ht : 0 < t), (rat ⁻¹' box B t ht).Finite ∧ ((rat ⁻¹' box B t ht).ncard : ℝ) ≤ c * μ.real B * t) := by sorry
end OMA.S_mo_470101

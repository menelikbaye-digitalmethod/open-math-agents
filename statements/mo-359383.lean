import Mathlib
/-! # Analogous H¹-space for pseudo inner products
Source: https://mathoverflow.net/questions/359383
The proposed energy cannot be an inner-product squared norm, even on smooth
functions on any bounded open domain of positive finite volume. Consequently
the conditional questions about that inner product have a negative premise.
This does not exclude ordinary positive-definite Sobolev theory.
-/
namespace OMA.S_mo_359383
abbrev Space := Fin 4 → ℝ
noncomputable def coordDeriv (u : Space → ℝ) (i : Fin 4) (x : Space) : ℝ :=
  deriv (fun t => u (Function.update x i t)) (x i)
noncomputable def energy (Ω : Set Space) (u : Space → ℝ) : ℝ :=
  ∫ x in Ω, -(coordDeriv u 0 x)^2 + ∑ i : Fin 3, (coordDeriv u i.succ x)^2
theorem main : ∀ Ω : Set Space, IsOpen Ω → Bornology.IsBounded Ω →
    0 < MeasureTheory.volume Ω → MeasureTheory.volume Ω < ⊤ →
    ¬ (∀ u : Space → ℝ, ContDiff ℝ ⊤ u → 0 ≤ energy Ω u) := by sorry
end OMA.S_mo_359383

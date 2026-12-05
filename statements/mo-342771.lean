import Mathlib

/-! # Approximating a volume along a submersion
https://mathoverflow.net/questions/342771

Open domains in the cylinder with the projection submersion. The ambient product
volume is the standard area form, and the relative form on each fiber is length.
-/
namespace OMA.S_mo_342771
open MeasureTheory Set Filter
open scoped ENNReal Topology
abbrev CircleT := AddCircle (1 : ℝ)
noncomputable def fiberVol (X : Set (CircleT × ℝ)) (t : CircleT) : ℝ≥0∞ :=
  volume (Prod.mk t ⁻¹' X)
noncomputable def sampled (X : Set (CircleT × ℝ)) (k : ℕ) : ℝ≥0∞ :=
  ∑ j : Fin k, fiberVol X (((j.val : ℝ) / (k : ℝ) : ℝ) : CircleT)

theorem main : ∀ X : Set (CircleT × ℝ), IsOpen X → (∀ t, ∃ y, (t,y) ∈ X) →
    (∀ k : ℕ, 0 < k → sampled X k < ⊤) → ∀ L : ℝ≥0∞, L < ⊤ →
    Tendsto (fun k : ℕ => sampled X k / k) atTop (𝓝 L) →
    volume X < ⊤ ∧ volume X = L := by sorry
end OMA.S_mo_342771

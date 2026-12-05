import Mathlib

namespace OMA.S_mo_265224
open Set Filter Topology
open scoped ContDiff
noncomputable section

def speedSq (I : Set ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (derivWithin x I t)^2 - (derivWithin y I t)^2

def curvature (I : Set ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (derivWithin x I t * derivWithin (derivWithin y I) I t -
   derivWithin y I t * derivWithin (derivWithin x I) I t) /
  (Real.sqrt |speedSq I x y t|)^3

theorem main :
    ∀ (I : Set ℝ) (_ : I.OrdConnected) (x y : ℝ → ℝ),
      ContDiffOn ℝ ∞ x I → ContDiffOn ℝ ∞ y I →
      (∀ t ∈ I, derivWithin x I t ≠ 0 ∨ derivWithin y I t ≠ 0) →
      ∀ t₀ ∈ I, ∀ r : ℝ, 0 < r → Ioo (t₀ - r) t₀ ⊆ I →
      speedSq I x y t₀ = 0 → (∀ t ∈ Ioo (t₀ - r) t₀, speedSq I x y t ≠ 0) →
      Tendsto (fun t => |curvature I x y t|) (𝓝[<] t₀) atTop := by sorry

end
end OMA.S_mo_265224

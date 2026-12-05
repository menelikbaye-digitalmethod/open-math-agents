import Mathlib

/-!
# Smooth maps into products of real lines

Source: https://mathoverflow.net/questions/93192
Credit: @marcusbuffett

Use the product locally convex topology and Bastiani smoothness.
The (C^{k+1}) condition is continuity and existence of the jointly
(C^k) directional derivative on pairs of a point and a direction.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_93192

def HasDirectionalDerivative
    {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F]
    (U : Set E) (f : E → F) (df : E × E → F) : Prop :=
  ∀ x ∈ U, ∀ v,
    Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x))
      (𝓝[{t | t ≠ 0 ∧ x + t • v ∈ U}] 0) (𝓝 (df (x, v)))

def Bastiani (k : ℕ) {E F : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (U : Set E) (f : E → F) : Prop :=
  match k with
  | 0 => ContinuousOn f U
  | k + 1 => ContinuousOn f U ∧ ∃ df : E × E → F,
      HasDirectionalDerivative U f df ∧
        Bastiani k (Prod.fst ⁻¹' U) df

theorem main :
    ∀ (E ι : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
      (U : Set E) (_ : IsOpen U) (f : E → ι → ℝ),
      (∀ k : ℕ, Bastiani k U f) ↔
        ∀ i : ι, ∀ k : ℕ, Bastiani k U (fun x => f x i) := by
  sorry

end OMA.S_mo_93192

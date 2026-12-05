import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ExtremallyDisconnected

/-!
# Does this construction yield an injective hull?

Source: https://mathoverflow.net/questions/114156
Credit: @priit2000

The question identifies essentiality of the pullback as the remaining
injective-hull condition. The scalars below include both ℝ and ℂ.
-/

namespace OMA.S_mo_114156

universe u v w z

/-- An irreducible continuous surjection from a projective compact Hausdorff
space. Irreducibility says that any closed subset mapping onto the target is
the whole source. -/
def IsProjectiveCover {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space X]
    [CompactSpace K] [T2Space K] (p : C(X, K)) : Prop :=
  CompactT2.Projective X ∧ Function.Surjective p ∧
    ∀ F : Set X, IsClosed F → p '' F = Set.univ → F = Set.univ

/-- Continuous scalar-valued functions odd under the specified map. On a
compact domain their norm is inherited from the continuous-function sup norm. -/
def odd (𝕜 : Type w) [RCLike 𝕜] {K : Type v} [TopologicalSpace K]
    (σ : C(K, K)) : Submodule 𝕜 C(K, 𝕜) where
  carrier := {f | ∀ x, f (σ x) = -f x}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x
    simp [hf x, hg x, add_comm]
  smul_mem' := by
    intro a f hf x
    simp [hf x]

/-- Pullback along a map intertwining the two involutions. -/
def pullback (𝕜 : Type w) [RCLike 𝕜] {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] (p : C(X, K)) (σ : C(K, K))
    (ρ : C(X, X)) (h : ∀ x, p (ρ x) = σ (p x)) : odd 𝕜 σ →ₗ[𝕜] odd 𝕜 ρ where
  toFun f := ⟨f.val.comp p, fun x ↦ by
    change f.val (p (ρ x)) = - f.val (p x)
    rw [h]
    exact f.property _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : ∀ (𝕜 : Type w) [RCLike 𝕜] (X : Type u) (K : Type v)
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space X]
    [CompactSpace K] [T2Space K] (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X)),
    IsProjectiveCover p → Function.Involutive σ → (∀ x, σ x ≠ x) →
    Function.Involutive ρ → (∀ x, ρ x ≠ x) → ∀ h : ∀ x, p (ρ x) = σ (p x),
    ∀ (Z : Type z) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (r : odd 𝕜 ρ →L[𝕜] Z),
      ‖r‖ ≤ 1 → Isometry (fun f : odd 𝕜 σ ↦ r (pullback 𝕜 p σ ρ h f)) → Isometry r := by
  sorry

end OMA.S_mo_114156

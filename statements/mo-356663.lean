import Mathlib

/-!
# Quantitative operator approximation and the bounded approximation property

Source: https://mathoverflow.net/questions/356663

The question asks for the converse of the estimate in the post. If the
operator-norm distance from each weak-star-to-weak continuous operator
T : X* → Y to the weak-star-to-weak continuous finite-rank operators is
at most a fixed multiple of the Hausdorff measure of noncompactness of T*,
does X have the bounded approximation property?
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_356663

universe u v

/-- Weak-star-to-weak continuity tested against all continuous functionals on the codomain. -/
def WeakStarToWeak {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : StrongDual 𝕜 X →L[𝕜] Y) : Prop :=
  ∀ y' : StrongDual 𝕜 Y, ∃ x : X, ∀ x' : StrongDual 𝕜 X, y' (T x') = x' x

/-- A radius for a finite cover of the dual unit ball's image in the bidual of X. -/
def AdjointCover {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : StrongDual 𝕜 X →L[𝕜] Y) (r : ℝ) : Prop :=
  ∃ centers : Finset (StrongDual 𝕜 (StrongDual 𝕜 X)),
    ∀ y' : StrongDual 𝕜 Y, ‖y'‖ ≤ 1 →
      ∃ c ∈ centers, ‖y'.comp T - c‖ ≤ r

/-- The uniform estimate is written using finite cover radii and arbitrarily
small additive slack in the norm approximation, which implements the two infima. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜]
    (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    (∃ M : ℝ, 0 < M ∧
      ∀ (Y : Type (max u v)) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (T : StrongDual 𝕜 X →L[𝕜] Y), WeakStarToWeak T →
        ∀ r : ℝ, AdjointCover T r → ∀ ε > (0 : ℝ),
          ∃ S : StrongDual 𝕜 X →L[𝕜] Y, WeakStarToWeak S ∧
            FiniteDimensional 𝕜 S.toLinearMap.range ∧ ‖T - S‖ ≤ M * r + ε) →
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K : Set X, IsCompact K → ∀ ε > (0 : ℝ),
      ∃ S : X →L[𝕜] X, FiniteDimensional 𝕜 S.toLinearMap.range ∧
        ‖S‖ ≤ B ∧ ∀ x ∈ K, ‖S x - x‖ < ε := by
  sorry

end OMA.S_mo_356663

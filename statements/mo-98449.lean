import Mathlib

/-!
# Strictly singular operators and their adjoints

Source: Kevin Beanland, https://mathoverflow.net/questions/98449
Credit: @nikcron

The source asks about infinite-dimensional separable Banach spaces `X` and `Y`.
We use the real or complex scalar field and the norm-closed subspace convention
of Section 7 of https://arxiv.org/abs/2607.17388.
-/

namespace OMA.S_mo_98449

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

/-- The restriction to each closed infinite-dimensional subspace fails to be bounded below. -/
def StrictlySingular (T : X →L[𝕜] Y) : Prop :=
  ∀ Z : Submodule 𝕜 X, IsClosed (Z : Set X) → ¬ FiniteDimensional 𝕜 Z →
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ z : Z, c * ‖(z : X)‖ ≤ ‖T z‖

/-- Composing with any quotient by a closed subspace of infinite codimension fails to be onto. -/
def StrictlyCosingular (T : X →L[𝕜] Y) : Prop :=
  ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → ¬ FiniteDimensional 𝕜 (Y ⧸ Z) →
    ¬ Function.Surjective (fun x : X => Z.mkQ (T x))

/-- The Banach-space adjoint, given by precomposition on continuous linear functionals. -/
noncomputable def banachAdjoint (T : X →L[𝕜] Y) :
    StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip T

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type*) (Y : Type*)
      [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
      [CompleteSpace X] [CompleteSpace Y]
      [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y],
      ¬ FiniteDimensional 𝕜 X → ¬ FiniteDimensional 𝕜 Y →
      ∀ T : X →L[𝕜] Y, StrictlyCosingular T → StrictlySingular (banachAdjoint T) := by
  sorry

end OMA.S_mo_98449

import Mathlib

/-!
# Fredholm theory on Fréchet spaces

Source: https://mathoverflow.net/questions/113790

Let `X`, `Y`, and `Z` be Fréchet spaces over `𝕜` (`ℝ` or `ℂ`). A continuous linear operator
`T : X →L[𝕜] Y` is upper semi-Fredholm if `ker T` is finite-dimensional and `range T` is closed
in `Y`. In this case its index is `ind(T) = dim(ker T) - dim(Y / range T)`, valued in
`WithBot ℤ` (`ℤ ∪ {-∞}`), where `⊥` represents `-∞` when `Y / range T` is infinite-dimensional.

MathOverflow 113790 asks whether the composition `S ∘ T` of two upper semi-Fredholm operators
`T : X →L[𝕜] Y` and `S : Y →L[𝕜] Z` between Fréchet spaces is again upper semi-Fredholm and
satisfies `ind(S ∘ T) = ind(S) + ind(T)`.

Conventions:
* Fréchet space over `𝕜` (`[RCLike 𝕜]`): a Hausdorff (`T2Space`), locally convex
  (`LocallyConvexSpace ℝ`), metrizable (`TopologicalSpace.MetrizableSpace`) topological vector
  space (`IsUniformAddGroup`, `ContinuousSMul 𝕜`) that is complete (`CompleteSpace`) with respect
  to its translation-invariant uniform structure.
* Index: valued in `WithBot ℤ`, where addition satisfies `⊥ + a = ⊥`, `a + ⊥ = ⊥`, and
  `(m : WithBot ℤ) + (n : WithBot ℤ) = ((m + n : ℤ) : WithBot ℤ)`.
-/

namespace OMA.S_mo_113790

/-- A continuous linear operator `T : X →L[𝕜] Y` is upper semi-Fredholm if its kernel is
finite-dimensional and its range is closed in `Y`. -/
def IsUpperSemiFredholm {𝕜 X Y : Type} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (T : X →L[𝕜] Y) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.ker (T : X →ₗ[𝕜] Y)) ∧
    IsClosed (LinearMap.range (T : X →ₗ[𝕜] Y) : Set Y)

/-- The index of an upper semi-Fredholm operator `T : X →L[𝕜] Y` in `WithBot ℤ`:
`dim(ker T) - dim(Y / range T)` when `Y / range T` is finite-dimensional, and `⊥` (`-∞`)
otherwise. -/
noncomputable def upperSemiFredholmIndex {𝕜 X Y : Type} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (T : X →L[𝕜] Y) : WithBot ℤ := by
  classical
  exact if FiniteDimensional 𝕜 (Y ⧸ LinearMap.range (T : X →ₗ[𝕜] Y)) then
    (((Module.finrank 𝕜 (LinearMap.ker (T : X →ₗ[𝕜] Y)) : ℤ) -
      (Module.finrank 𝕜 (Y ⧸ LinearMap.range (T : X →ₗ[𝕜] Y)) : ℤ) : ℤ) : WithBot ℤ)
  else
    ⊥

/-- If `T : X →L[𝕜] Y` and `S : Y →L[𝕜] Z` are upper semi-Fredholm operators between Fréchet
spaces over `𝕜`, then `S.comp T` is upper semi-Fredholm and
`upperSemiFredholmIndex (S.comp T) = upperSemiFredholmIndex S + upperSemiFredholmIndex T`. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜]
      (X : Type) [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
        [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]
        [LocallyConvexSpace ℝ X] [T2Space X] [TopologicalSpace.MetrizableSpace X]
        [CompleteSpace X]
      (Y : Type) [AddCommGroup Y] [Module 𝕜 Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]
        [UniformSpace Y] [IsUniformAddGroup Y] [ContinuousSMul 𝕜 Y]
        [LocallyConvexSpace ℝ Y] [T2Space Y] [TopologicalSpace.MetrizableSpace Y]
        [CompleteSpace Y]
      (Z : Type) [AddCommGroup Z] [Module 𝕜 Z] [Module ℝ Z] [IsScalarTower ℝ 𝕜 Z]
        [UniformSpace Z] [IsUniformAddGroup Z] [ContinuousSMul 𝕜 Z]
        [LocallyConvexSpace ℝ Z] [T2Space Z] [TopologicalSpace.MetrizableSpace Z]
        [CompleteSpace Z]
      (T : X →L[𝕜] Y) (S : Y →L[𝕜] Z),
      IsUpperSemiFredholm T → IsUpperSemiFredholm S →
        IsUpperSemiFredholm (S.comp T) ∧
          upperSemiFredholmIndex (S.comp T) =
            upperSemiFredholmIndex S + upperSemiFredholmIndex T := by
  sorry

end OMA.S_mo_113790

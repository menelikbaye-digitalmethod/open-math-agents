import Mathlib

/-!
# Lifting a smooth family of curves to sections of a vector bundle

Source: https://mathoverflow.net/questions/470707
Credit: @futurum-dev

Given a smooth family of curves γ(t,λ) in a paracompact Hausdorff manifold and
a smooth section along γ(t,0), can it be extended to a smooth family of
sections along γ(t,λ)? The answer is yes. Sections along γ are written as
sections of its pullback bundle on the closed parameter square.
-/

namespace OMA.S_mo_470707

open Bundle
open scoped Manifold ContDiff

abbrev Square := unitInterval × unitInterval
noncomputable abbrev squareModel := (𝓡∂ 1).prod (𝓡∂ 1)

theorem main :
    ∀ {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [ParacompactSpace M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (V : M → Type*) [∀ x, AddCommGroup (V x)]
      [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
      [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
      [ContMDiffVectorBundle ∞ F V I] (γ : ContMDiffMap squareModel I Square M ∞)
      (s : (t : unitInterval) → (γ *ᵖ V) (t, 0)),
      ContMDiff (𝓡∂ 1) (squareModel.prod 𝓘(ℝ, F)) ∞
        (fun t ↦ TotalSpace.mk' F (E := γ *ᵖ V) (t, 0) (s t)) →
      ∃ S : (y : Square) → (γ *ᵖ V) y,
        ContMDiff squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
          (fun y ↦ TotalSpace.mk' F (E := γ *ᵖ V) y (S y)) ∧
        ∀ t, S (t, 0) = s t := by
  sorry

end OMA.S_mo_470707

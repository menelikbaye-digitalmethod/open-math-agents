import Mathlib

/-! # Smooth approximations to continuous families of diffeomorphisms
https://mathoverflow.net/questions/321712

Questions 1 and 3 with the compact-open subspace topology. The unrestricted
case is obtained by taking the allowed set of diffeomorphisms to be `Set.univ`.
-/
namespace OMA.S_mo_321712
open scoped Manifold ContDiff

noncomputable def familyTopology {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X]
    [ChartedSpace H X] (A : Set (Diffeomorph I I X X ∞)) : TopologicalSpace A :=
  TopologicalSpace.induced (fun d : A => (⟨d.val, d.val.continuous⟩ : C(X, X))) inferInstance

theorem main : ∀ {E H X S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (A : Set (Diffeomorph I I X X ∞)),
    letI := familyTopology I A
    ∀ g : S × X → X,
      (∃ f : C(S, A), ∀ s x, (f s).val x = g (s, x)) ↔
      Continuous g ∧ ∀ s, ∃ d : A, ∀ x, d.val x = g (s, x) := by sorry
end OMA.S_mo_321712

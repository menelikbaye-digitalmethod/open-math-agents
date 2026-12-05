import OMAStatements.S_mo_321712
import Mathlib

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_321712.main := by
  intro E H X S _ _ _ _ I _ _ _ _ _ _ _ _ A
  letI := OMA.S_mo_321712.familyTopology I A
  intro g
  let j : A → C(X, X) := fun d => ⟨d.val, d.val.continuous⟩
  constructor
  · rintro ⟨f, hf⟩
    have hc : Continuous (j ∘ f) := continuous_induced_rng.mp f.continuous
    let F : C(S, C(X, X)) := ⟨_, hc⟩
    refine ⟨F.uncurry.continuous.congr ?_, fun s => ⟨f s, hf s⟩⟩
    intro p
    exact hf p.1 p.2
  · rintro ⟨hg, h⟩
    choose f hf using h
    have hc : Continuous (j ∘ f) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      apply hg.congr
      intro p
      exact (hf p.1 p.2).symm
    exact ⟨⟨f, continuous_induced_rng.mpr hc⟩, hf⟩

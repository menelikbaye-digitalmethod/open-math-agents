import OMAStatements.S_mo_335936
import Mathlib
open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_335936

theorem OMA.solution : type_of% @OMA.S_mo_335936.main := by
  intro C inst ab G hG
  constructor
  · intro h Q q he hQ
    exact h Q hQ
  · intro h X hX
    have hf : ∃ f : G ⟶ X, f ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hX
      apply (IsZero.iff_id_eq_zero X).2
      apply hG.def (𝟙 X) 0
      intro f
      simp [hn f]
    obtain ⟨f, hf⟩ := hf
    have hi : ¬ IsZero (image f) := by
      intro hz
      apply hf
      rw [← image.fac f]
      have he : factorThruImage f = 0 := hz.eq_of_tgt _ _
      simp [he]
    obtain ⟨Y, S, i, p, hm, he, hs⟩ := h (image f) (factorThruImage f) inferInstance hi
    let _ := hm
    exact ⟨Y, S, i ≫ image.ι f, p, inferInstance, he, hs⟩

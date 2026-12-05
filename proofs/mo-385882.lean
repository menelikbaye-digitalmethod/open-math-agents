import OMAStatements.S_mo_385882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385882.main := by
  intro V _ _ P A B C L G T n p q hp hq starType greenType lowerType bb closedExact splitClosed greenA greenB kahler greenExact a ha
  constructor
  · rintro ⟨b, _, rfl⟩
    exact ⟨B b, by simp [LinearMap.add_apply, bb]⟩
  · rintro ⟨y, hy⟩
    have ht := starType a ha
    have hc := closedExact y
    rw [hy] at hc
    obtain ⟨hA,hB⟩ := splitClosed _ ht hc
    have h := greenExact y
    dsimp only at h
    rw [hy, greenA, hA, map_zero, map_zero, add_zero, kahler, greenB, hB, map_zero, map_zero, sub_zero] at h
    exact ⟨_, lowerType _ (greenType _ ht), by rw [h, T.apply_symm_apply]⟩

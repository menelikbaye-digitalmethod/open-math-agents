import OMAStatements.S_mo_485130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485130.main := by
  intro X Y _ _ _ _ _ _ _ _ _ d e hed hde sd se
  obtain ⟨s, hs⟩ := sd
  obtain ⟨t, ht⟩ := se
  constructor
  · intro x _ hx
    have h : x - d (s x) ≠ 0 := fun hz => hx ⟨s x, (sub_eq_zero.mp hz).symm⟩
    obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℂ) h
    refine ⟨l - (l.comp d).comp s, ?_, ?_⟩
    · intro y
      change l (d y) - l (d (s (d y))) = 0
      rw [hs, sub_self]
    · change l x - l (d (s x)) ≠ 0
      rwa [map_sub] at hl
  · intro f _ hf
    by_contra! h
    apply hf
    refine ⟨f.comp t, fun x => ?_⟩
    have hz : e (x - t (e x)) = 0 := by rw [map_sub, ht, sub_self]
    have hh := h (x - t (e x)) hz
    rw [map_sub, sub_eq_zero] at hh
    exact hh

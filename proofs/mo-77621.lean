import OMAStatements.S_mo_77621
import Mathlib

open OMA.S_mo_77621

theorem OMA.solution : type_of% @OMA.S_mo_77621.main := by
  constructor
  · intro α R
    constructor
    · intro h
      rw [h]
      exact ⟨fun _ _ p => p, fun _ _ p => p⟩
    · intro h
      funext x y
      exact propext ⟨h.1 x y, h.2 x y⟩
  · intro X _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c d f g h
      apply Subtype.ext
      exact add_assoc _ _ _
    · intro a b f
      have hf := f.property
      refine ⟨a, ⟨(f.val - dist a b) / 2, ?_⟩, ⟨(f.val + dist a b) / 2, ?_⟩, ?_⟩
      · rw [dist_self]
        linarith
      · linarith
      · apply Subtype.ext
        change (f.val - dist a b) / 2 + (f.val + dist a b) / 2 = f.val
        ring
    · intro a b
      exact ⟨⟨dist a b + 1, lt_add_one _⟩⟩
    · intro a e he
      have hp := e.property
      have hd : dist a a = 0 := dist_self a
      have he' : e.val + e.val = e.val := congrArg Subtype.val he
      linarith

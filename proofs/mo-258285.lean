import OMAStatements.S_mo_258285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258285.main := by
  intro O E A B C H K _ _ i delta boundary hex eff f g hf hg base
  funext n
  induction n with
  | zero => exact funext base
  | succ n ih =>
    funext X
    ext x
    obtain ⟨e, h, he⟩ := eff n X x
    subst X
    obtain ⟨y, rfl⟩ := (hex n e x).mp he
    rw [hf, hg, ih]

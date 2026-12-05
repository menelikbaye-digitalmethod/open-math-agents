import OMAStatements.S_mo_405025
import Mathlib

open OMA.S_mo_405025

theorem OMA.solution : type_of% @OMA.S_mo_405025.main := by
  intro G inst A T S hT hS
  have transfer : ∀ (X Y : GTree G), Dominates G X Y →
      ∀ H : Subgroup G, Elliptic G X H → Elliptic G Y H := by
    intro X Y hd H he
    letI := X.action
    letI := Y.action
    obtain ⟨f, hf⟩ := hd
    obtain ⟨v, hv⟩ := he
    refine ⟨f v, ?_⟩
    intro h
    calc
      (h : G) • f v = f ((h : G) • v) := (hf (h : G) v).symm
      _ = f v := congrArg f (hv h)
  apply Set.Subset.antisymm
  · intro H hH
    exact transfer T S (hT.2.2 S hS.1 hS.2.1) H hH
  · intro H hH
    exact transfer S T (hS.2.2 T hT.1 hT.2.1) H hH

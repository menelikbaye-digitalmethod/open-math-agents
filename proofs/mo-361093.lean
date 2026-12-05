import OMAStatements.S_mo_361093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361093.main := by
  intro m n hm hn
  haveI : NeZero (m.gcd n) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n hm)⟩
  calc
    _ = Nat.card (rootsOfUnity (m.gcd n) ℂ) := Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      change (z ^ m = 1 ∧ z ^ n = 1) ↔ z ^ (m.gcd n) = 1
      exact pow_gcd_eq_one.symm)
    _ = _ := Complex.card_rootsOfUnity _

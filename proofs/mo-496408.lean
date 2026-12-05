import OMAStatements.S_mo_496408
import Mathlib
open OMA.S_mo_496408
theorem OMA.solution : type_of% @OMA.S_mo_496408.main := by
  rintro k N q hk he hN hq hd χ hc hp ψ ⟨h, hh⟩
  letI : NeZero q := ⟨hq.ne'⟩
  have H := ψ.conductor_changeLevel h
  rw [hh, show χ.conductor = q from hc] at H
  have e := Nat.dvd_antisymm hd (H ▸ ψ.conductor_dvd_level)
  refine ⟨e, eq_bot_iff.mpr (Submodule.span_le.mpr ?_)⟩
  rintro g ⟨M, hm, hpos, hlt, θ, heq, _⟩
  letI : NeZero N := ⟨hN.ne'⟩
  have K := θ.conductor_changeLevel hm
  rw [heq, ← H, ← e] at K
  have L := Nat.le_of_dvd hpos θ.conductor_dvd_level
  omega

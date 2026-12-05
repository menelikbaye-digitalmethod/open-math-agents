import OMAStatements.S_mo_472221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472221.main := by
  rintro ⟨A, rA, B, z, intg, pt, gw, p, hp, hpt, hzero, hall⟩
  let _ : Ring A := rA
  have hd := hall 3 z ![pt, (1 : A), (1 : A)]
  rw [hzero, mul_one, mul_one, hpt] at hd
  exact hp.ne_one (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

import OMAStatements.S_oeis_a026741
import Mathlib

open OMA.S_oeis_a026741 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026741.main := by
  intro p n hp hn
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp [a, hp.pos, (Nat.pos_of_mul_pos_left hn).ne']
  · have hc := (hp.coprime_iff_not_dvd.mpr h).symm
    simp [a, ← Nat.dvd_iff_mod_eq_zero, h, hc.lcm_eq_mul, hc.gcd_eq_one, Nat.div_self hn, mul_comm]

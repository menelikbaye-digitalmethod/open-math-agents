import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
A base-`p` digit of `X` that is at least `p / 2` forces the place value to be at most `X`,
so that place sits at index at most `log_p X + 1`.
-/

-- Credit: @eschsoftware

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro p X hp
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
  have hdigit : p ≤ 2 * ((X / p ^ (j - 1)) % p) := hj.2
  have hone : 1 ≤ (X / p ^ (j - 1)) % p := by
    have := hp.two_le
    omega
  have hq : 1 ≤ X / p ^ (j - 1) := le_trans hone (Nat.mod_le _ _)
  have hpos : 0 < p ^ (j - 1) := pow_pos hp.pos (j - 1)
  have hpow : p ^ (j - 1) ≤ X := by
    have := (Nat.le_div_iff_mul_le hpos).mp hq
    simpa using this
  have hlog : j - 1 ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt hpow
  omega

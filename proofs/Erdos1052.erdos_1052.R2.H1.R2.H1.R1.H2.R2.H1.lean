import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2
import Mathlib

namespace E1052P50471

lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ((2 : ZMod p)) ≠ 0 := by
  have hdvd : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    have hgt := hp.two_le
    omega
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hdvd

end E1052P50471

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H1 := by
  intro p q e hp hp2
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := E1052P50471.two_ne_zero_zmod hp hp2
  have hdvd_iff : p ∣ 1 + q ^ e ↔ (q : ZMod p) ^ e = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h
      linear_combination h
    · intro h
      rw [h]
      ring
  rw [hdvd_iff]
  constructor
  · intro hqe
    have h2e : orderOf (q : ZMod p) ∣ 2 * e := by
      rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hqe]
      norm_num
    have hne : ¬ orderOf (q : ZMod p) ∣ e := by
      intro he
      rw [orderOf_dvd_iff_pow_eq_one] at he
      have h1m1 : (1 : ZMod p) = -1 := he.symm.trans hqe
      have h20 : (2 : ZMod p) = 0 := by
        calc (2 : ZMod p) = 1 + 1 := by ring
          _ = 1 + (-1) := by nth_rw 2 [h1m1]
          _ = 0 := by ring
      exact h2ne h20
    have h0 : orderOf (q : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at h2e
      have he0 : e = 0 := by omega
      exact hne (he0 ▸ dvd_zero _)
    exact ⟨h0, h2e, hne⟩
  · rintro ⟨_, h2e, hne⟩
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul] at h2e
    rcases sq_eq_one_iff.mp h2e with h1 | hm1
    · exfalso
      exact hne (orderOf_dvd_iff_pow_eq_one.mpr h1)
    · exact hm1

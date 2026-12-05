import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R4.H2.R3.H1
-- Credit: @faddat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R3.H1
  intro a c S ha hc hS u hu
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    obtain ⟨hp, hnd⟩ := hS s hs
    apply hp.odd_of_ne_two
    rintro rfl
    exact hnd (Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') c)
  have h1 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  have h2 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have : 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = u * ∏ s ∈ S, (1 + s) := by
      rw [hu]; ring
    rw [this]
    exact Dvd.dvd.mul_left h1 u
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_left.mpr hc
    · apply Nat.Coprime.prod_right
      intro s hs
      exact Nat.coprime_two_left.mpr (hodd s hs)
  have h3 : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3

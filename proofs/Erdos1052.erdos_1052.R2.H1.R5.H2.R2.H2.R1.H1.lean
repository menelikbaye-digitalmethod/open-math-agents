import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1.H1 := by
  intro p q e hp hq he hd
  have hne : ¬ p ∣ q := by
    intro h
    have h1 : p ∣ q ^ e := dvd_pow h (by omega)
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hcop : Nat.Coprime q p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hne).symm
  have h1 : q ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  have h2 : q ^ e ≡ q ^ (e % (p - 1)) [MOD p] := by
    conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul]
    have := (h1.pow (e / (p - 1))).mul_right (q ^ (e % (p - 1)))
    simpa using this
  exact (Nat.modEq_zero_iff_dvd).mp
    (((Nat.ModEq.refl 1).add h2).symm.trans ((Nat.modEq_zero_iff_dvd).mpr hd))

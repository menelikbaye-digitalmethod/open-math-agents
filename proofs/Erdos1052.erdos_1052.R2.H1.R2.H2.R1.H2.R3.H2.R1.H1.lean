import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R3.H2.R1.H1: Fermat gives p dividing q ^ m + 1; lifting the exponent strips the p-part of r

namespace OMA.P_Erdos1052_ltedescent

theorem step : ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → 0 < r → r < Nat.totient (p ^ k) →
    p ^ k ∣ 1 + q ^ r →
    padicValNat p r < k ∧ ¬ p ∣ ordCompl[p] r ∧
      p ^ (k - padicValNat p r) ∣ 1 + q ^ (ordCompl[p] r) := by
  intro p k q r hp hp2 hk hr hlt hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hr0 : r ≠ 0 := by omega
  have hfac : r.factorization p = padicValNat p r := Nat.factorization_def r hp
  obtain ⟨v, hv⟩ : ∃ v, v = padicValNat p r := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ordCompl[p] r := ⟨_, rfl⟩
  have hrm : p ^ v * m = r := by
    rw [hv, hm, ← hfac]
    exact Nat.ordProj_mul_ordCompl_eq_self r p
  have hnd : ¬ p ∣ m := by
    rw [hm]
    exact Nat.not_dvd_ordCompl hp hr0
  rw [← hv, ← hm]
  have hvk : v < k := by
    by_contra h
    have h1 : p ^ k ∣ p ^ v := pow_dvd_pow p (by omega)
    have h2 : p ^ k ≤ r := Nat.le_of_dvd hr (h1.trans (Dvd.intro m hrm))
    have h3 : Nat.totient (p ^ k) ≤ p ^ k := Nat.totient_le _
    omega
  refine ⟨hvk, hnd, ?_⟩
  have hpd : p ∣ 1 + q ^ r := (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd
  have hpm : p ∣ q ^ m + 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hpd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at h0 ⊢
    rw [← hrm, mul_comm, pow_mul, ZMod.pow_card_pow] at h0
    linear_combination h0
  have hqn : ¬ p ∣ q ^ m := by
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_right h).mp hpm
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hoddn : Odd (p ^ v) := (hp.odd_of_ne_two hp2).pow
  have hl := padicValNat.pow_add_pow (p := p) (x := q ^ m) (y := 1) (hp.odd_of_ne_two hp2)
    hpm hqn hoddn
  rw [one_pow, ← pow_mul, mul_comm m, hrm, padicValNat.prime_pow] at hl
  have hk' : k ≤ padicValNat p (q ^ r + 1) :=
    (padicValNat_dvd_iff_le (by positivity)).mp (by rw [add_comm]; exact hdvd)
  rw [add_comm 1 (q ^ m)]
  exact (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)

end OMA.P_Erdos1052_ltedescent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1.H1 :=
  OMA.P_Erdos1052_ltedescent.step

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R2.H1: p ^ 2 divides 1 + q ^ e iff the order of q mod p ^ 2 divides 2 e but not e (square roots of 1 mod p ^ 2 are 1 and -1)

namespace OMA.P_Erdos1052_ordsq

theorem step : ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    (p ^ 2 ∣ 1 + q ^ e ↔
      orderOf (q : ZMod (p ^ 2)) ≠ 0 ∧
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * e ∧
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ e) := by
  intro p q e hp hp2
  have hp2' : 2 ≤ p := hp.two_le
  have hp4 : 4 ≤ p ^ 2 := by nlinarith
  have h2 : ¬ p ^ 2 ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hne : (-1 : ZMod (p ^ 2)) ≠ 1 := by
    intro h
    apply h2
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination -h
  have hcast : ((q : ZMod (p ^ 2)) ^ e = -1) ↔ p ^ 2 ∣ 1 + q ^ e := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      linear_combination h
  rw [← hcast]
  constructor
  · intro h
    have h1 : (q : ZMod (p ^ 2)) ^ (2 * e) = 1 := by
      rw [mul_comm, pow_mul, h]
      norm_num
    have he : e ≠ 0 := by
      rintro rfl
      rw [pow_zero] at h
      exact hne h.symm
    have hd := orderOf_dvd_of_pow_eq_one h1
    refine ⟨?_, hd, ?_⟩
    · intro h0
      rw [h0] at hd
      have := zero_dvd_iff.mp hd
      omega
    · intro hd'
      have h3 := orderOf_dvd_iff_pow_eq_one.mp hd'
      rw [h] at h3
      exact hne h3
  · rintro ⟨_, hd, hnd⟩
    have h1 : (q : ZMod (p ^ 2)) ^ (2 * e) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hn1 : (q : ZMod (p ^ 2)) ^ e ≠ 1 := fun h => hnd (orderOf_dvd_iff_pow_eq_one.mpr h)
    obtain ⟨N, hN⟩ : ∃ N, N = q ^ e := ⟨_, rfl⟩
    have hx : (q : ZMod (p ^ 2)) ^ e = (N : ZMod (p ^ 2)) := by rw [hN, Nat.cast_pow]
    rw [hx] at hn1 ⊢
    have hsq : (N : ZMod (p ^ 2)) ^ 2 = 1 := by
      rw [← hx, ← pow_mul, mul_comm]
      exact h1
    haveI : Fact (1 < p ^ 2) := ⟨by omega⟩
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0] at hsq
      simp at hsq
    · have hdvd : p ^ 2 ∣ (N - 1) * (N + 1) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hpos]
        push_cast
        linear_combination hsq
      by_cases hpd : p ∣ N - 1
      · have hnp : ¬ p ∣ N + 1 := by
          intro h
          have h3 : p ∣ (N + 1) - (N - 1) := Nat.dvd_sub h hpd
          have h4 : (N + 1) - (N - 1) = 2 := by omega
          rw [h4] at h3
          have := Nat.le_of_dvd (by norm_num) h3
          omega
        have hc : Nat.Coprime (p ^ 2) (N + 1) :=
          Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnp)
        have h5 : p ^ 2 ∣ N - 1 := hc.dvd_of_dvd_mul_right hdvd
        exfalso
        apply hn1
        have h6 := (ZMod.natCast_eq_zero_iff (N - 1) (p ^ 2)).mpr h5
        rw [Nat.cast_sub hpos] at h6
        push_cast at h6
        linear_combination h6
      · have hc : Nat.Coprime (p ^ 2) (N - 1) :=
          Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)
        have h5 : p ^ 2 ∣ N + 1 := hc.dvd_of_dvd_mul_left hdvd
        have h6 := (ZMod.natCast_eq_zero_iff (N + 1) (p ^ 2)).mpr h5
        push_cast at h6
        linear_combination h6

end OMA.P_Erdos1052_ordsq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2.H1 :=
  OMA.P_Erdos1052_ordsq.step

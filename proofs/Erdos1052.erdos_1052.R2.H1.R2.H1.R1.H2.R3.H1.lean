import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
import Mathlib

namespace E1052P50508

lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ((2 : ZMod p)) ≠ 0 := by
  have hdvd : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    have hgt := hp.two_le
    omega
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hdvd

lemma single_obs {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 1 + q ^ e) :
    2 ^ (padicValNat 2 e + 1) ∣ p - 1 ∧ p ∣ 1 + q ^ (e % (p - 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp2
  have hqe : (q : ZMod p) ^ e = -1 := by
    have hz : ((1 + q ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).mpr hdvd
    push_cast at hz
    linear_combination hz
  have he0 : e ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hqe
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := by nth_rw 2 [hqe]
        _ = 0 := by ring
    exact h2ne h20
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow he0] at hqe
    have : (1 : ZMod p) = 0 := by
      calc (1 : ZMod p) = -(-1) := by ring
        _ = -0 := by rw [← hqe]
        _ = 0 := by ring
    exact one_ne_zero this
  have hflt : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hmod_pow : (q : ZMod p) ^ (e % (p - 1)) = -1 := by
    have hdiv := (Nat.div_add_mod e (p - 1)).symm
    have h1 : (q : ZMod p) ^ e = (q : ZMod p) ^ ((p - 1) * (e / (p - 1)) + e % (p - 1)) := by
      rw [← hdiv]
    rw [pow_add, pow_mul, hflt, one_pow, one_mul] at h1
    exact h1.symm.trans hqe
  have hdvd_mod : p ∣ 1 + q ^ (e % (p - 1)) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hmod_pow]
    ring
  set d := orderOf (q : ZMod p)
  have hd2e : d ∣ 2 * e := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hqe]
    norm_num
  have hdne : ¬ d ∣ e := by
    intro he
    rw [orderOf_dvd_iff_pow_eq_one] at he
    have h1m1 : (1 : ZMod p) = -1 := he.symm.trans hqe
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := by nth_rw 2 [h1m1]
        _ = 0 := by ring
    exact h2ne h20
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd2e
    omega
  have hdp : d ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hflt
  have h2d : 2 ^ (padicValNat 2 e + 1) ∣ d := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0]
    have hnotle : ¬ d.factorization ≤ e.factorization := by
      rwa [Nat.factorization_le_iff_dvd hd0 he0]
    have hle2 : d.factorization ≤ (2 * e).factorization :=
      (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero (by decide) he0)).mpr hd2e
    by_contra hlt
    apply hnotle
    intro r
    by_cases hr2 : r = 2
    · subst hr2
      have hfac2 : e.factorization 2 = padicValNat 2 e := Nat.factorization_def e Nat.prime_two
      omega
    · have h2r : (2 : ℕ).factorization r = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hr2)]
      have hmul : (2 * e).factorization r = e.factorization r := by
        rw [Nat.factorization_mul (by decide) he0, Finsupp.add_apply, h2r, zero_add]
      exact (hle2 r).trans_eq hmul
  exact ⟨dvd_trans h2d hdp, hdvd_mod⟩

end E1052P50508

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H1 := by
  intro p q r e f hp hp2 hq hr
  obtain ⟨h2e, hqmod⟩ := E1052P50508.single_obs hp hp2 hq
  obtain ⟨h2f, hrmod⟩ := E1052P50508.single_obs hp hp2 hr
  refine ⟨?_, hqmod, hrmod⟩
  rcases max_choice (padicValNat 2 e) (padicValNat 2 f) with hm | hm <;> rw [hm]
  · exact h2e
  · exact h2f

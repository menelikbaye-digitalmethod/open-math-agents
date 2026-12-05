import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1

-- Direct proof of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R1.H2
-- Credit: @tsik2011-dev

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1 (odd_part_balance_of_pos)

private lemma seed_two_adic_congr {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2_ne0
    linear_combination -h
  let d := orderOf (2 : ZMod p)
  have hd_dvd_2a : d ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    norm_num
  have hd_not_dvd_a : ¬ d ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hneg1_ne1 (h2a_mod.symm.trans h1)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_2a (by omega)
  have hd_dvd_pm1 : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne0
  have hd_val_ge : a.factorization 2 + 1 ≤ d.factorization 2 := by
    by_contra! hlt
    have hle : d.factorization 2 ≤ a.factorization 2 := by omega
    apply hd_not_dvd_a
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' ha]
    intro r
    by_cases hr2 : r = 2
    · subst hr2; exact hle
    · have h := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd_2a r
      rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2), zero_add] at h
      exact h
  exact ((Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hd_val_ge).trans hd_dvd_pm1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1.H2 := by
  intro n hn ha1
  obtain ⟨hdiv, h2pow_dvd, hbal⟩ := odd_part_balance_of_pos hn ha1
  set a := padicValNat 2 n
  have ha0 : a ≠ 0 := by omega
  have h2a_odd : ¬ 2 ∣ 2 ^ a + 1 := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right h2).mpr h
    omega
  have hcop2 : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2a_odd).symm).pow_right (a + 1)
  have hdvd_mul : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
    rw [← hdiv]
    exact ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), hbal.symm⟩
  have hdvd_odd : 2 ^ a + 1 ∣ n / 2 ^ a := hcop2.dvd_of_dvd_mul_left hdvd_mul
  have hfermat : 2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := by
    let e := 2 ^ a.factorization 2
    let m := ordCompl[2] a
    have hem : e * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two ha0
      omega
    have hd := hm_odd.nat_add_dvd_pow_add_pow (2 ^ e) 1
    rw [one_pow, ← pow_mul, hem] at hd
    exact hd
  refine ⟨hdvd_odd, hfermat, fun r hr hrdvd => ?_⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right h2).mpr hrdvd
    omega
  have hr_n : r ∣ n := (hrdvd.trans hdvd_odd).trans (Nat.div_dvd_of_dvd h2pow_dvd)
  exact ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hr_n, hn.2.ne'⟩⟩,
    seed_two_adic_congr hr hr2 ha0 hrdvd⟩

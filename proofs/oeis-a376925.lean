import OMAStatements.S_oeis_a376925
import Mathlib

open OMA.S_oeis_a376925

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := by
  have h1 := Nat.nth_count Nat.prime_three
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rwa [hc] at h1

private lemma smooth3_eq_pow_mul_pow : ∀ m : ℕ, IsSmooth 3 m → ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ⟨hm0, hm⟩
    by_cases h1 : m = 1
    · exact ⟨0, 0, by omega⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
      have hp3 : p ≤ 3 := hm p hp hpm
      have hp2 : 2 ≤ p := hp.two_le
      have hcases : p = 2 ∨ p = 3 := by omega
      rcases hpm with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hm0
        · exact hpos
      have hk_lt : k < p * k := by nlinarith
      have hk_sm : IsSmooth 3 k := ⟨hk_pos, fun q hq hqk => hm q hq (dvd_mul_of_dvd_right hqk p)⟩
      obtain ⟨a, b, rfl⟩ := ih k hk_lt hk_sm
      rcases hcases with rfl | rfl
      · exact ⟨a + 1, b, by ring⟩
      · exact ⟨a, b + 1, by ring⟩

private lemma smooth3_eq_pow_of_not_dvd_two {m : ℕ} (hm : IsSmooth 3 m) (h2 : ¬ 2 ∣ m) :
    ∃ b : ℕ, m = 3 ^ b := by
  obtain ⟨a, b, rfl⟩ := smooth3_eq_pow_mul_pow m hm
  cases a with
  | zero => exact ⟨b, by simp⟩
  | succ a =>
    exfalso
    exact h2 ⟨2 ^ a * 3 ^ b, by ring⟩

private lemma smooth3_eq_pow_of_not_dvd_three {m : ℕ} (hm : IsSmooth 3 m) (h3 : ¬ 3 ∣ m) :
    ∃ a : ℕ, m = 2 ^ a := by
  obtain ⟨a, b, rfl⟩ := smooth3_eq_pow_mul_pow m hm
  cases b with
  | zero => exact ⟨a, by simp⟩
  | succ b =>
    exfalso
    exact h3 ⟨2 ^ a * 3 ^ b, by ring⟩

private lemma two_pow_sub_three_pow_eq_one {a b : ℕ} (h : 2 ^ a = 3 ^ b + 1) : 2 ^ a ≤ 9 := by
  by_cases hb : b = 0
  · subst hb; omega
  · have ha_even : Even a := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨k, rfl⟩
      have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul]
        have h4 : (2 ^ 2 : ℕ) % 3 = 1 := by decide
        rw [Nat.mul_mod, Nat.pow_mod, h4]
        simp
      have hmod2 : (3 ^ b + 1) % 3 = 1 := by
        have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 hb
        rcases h3 with ⟨c, hc⟩
        rw [hc]; omega
      rw [h] at hmod
      omega
    rcases ha_even with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      have : 3 ^ b ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hpow : 2 ^ (k + k) = 2 ^ k * 2 ^ k := by rw [pow_add]
    have h2k_ge : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos
    have hfac : (2 ^ k - 1) * (2 ^ k + 1) = 3 ^ b := by
      have h1 : 1 ≤ 2 ^ k := by omega
      zify [h1]
      have hz1 : ((2 ^ (k + k) : ℕ) : ℤ) = ((3 ^ b + 1 : ℕ) : ℤ) := by exact_mod_cast h
      have hz2 : ((2 ^ (k + k) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hpow
      push_cast at hz1
      nlinarith
    have hcop : Nat.Coprime (2 ^ k - 1) (2 ^ k + 1) := by
      have hodd : Odd (2 ^ k - 1) := by
        have hev : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        rcases hev with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      have hdiff : 2 ^ k + 1 = (2 ^ k - 1) + 2 := by omega
      rw [hdiff, Nat.coprime_self_add_right]
      exact hodd.coprime_two_right
    have hd1 : 2 ^ k - 1 ∣ 3 ^ b := ⟨2 ^ k + 1, hfac.symm⟩
    have hd2 : 2 ^ k + 1 ∣ 3 ^ b := ⟨2 ^ k - 1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd1
    obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd2
    have hu0 : u = 0 := by
      by_contra hu_ne
      have h3_1 : 3 ∣ 2 ^ k - 1 := hu ▸ dvd_pow_self 3 hu_ne
      have hv_ne : v ≠ 0 := by
        intro hv0; rw [hv0, pow_zero] at hv; omega
      have h3_2 : 3 ∣ 2 ^ k + 1 := hv ▸ dvd_pow_self 3 hv_ne
      have h3_gcd : 3 ∣ Nat.gcd (2 ^ k - 1) (2 ^ k + 1) := Nat.dvd_gcd h3_1 h3_2
      rw [hcop.gcd_eq_one] at h3_gcd
      omega
    rw [hu0, pow_zero] at hu
    have hk1 : k = 1 := by
      have h2k : 2 ^ k = 2 := by omega
      have : 2 ^ k = 2 ^ 1 := by simpa using h2k
      exact Nat.pow_right_injective (by norm_num) this
    subst hk1
    norm_num

private lemma three_pow_sub_two_pow_eq_one {a b : ℕ} (h : 3 ^ b = 2 ^ a + 1) : 3 ^ b ≤ 9 := by
  by_cases ha : a ≤ 2
  · interval_cases a <;> omega
  · have ha3 : 3 ≤ a := by omega
    have hb_even : Even b := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨m, rfl⟩
      have hmod1 : 3 ^ (2 * m + 1) % 8 = 3 := by
        rw [pow_succ, pow_mul]
        have h9 : (3 ^ 2 : ℕ) % 8 = 1 := by decide
        rw [Nat.mul_mod, Nat.pow_mod, h9]
        simp
      have h8 : 8 ∣ 2 ^ a := by
        have : 8 = 2 ^ 3 := by norm_num
        rw [this]
        exact Nat.pow_dvd_pow 2 ha3
      rcases h8 with ⟨c, hc⟩
      have hmod2 : (2 ^ a + 1) % 8 = 1 := by rw [hc]; omega
      rw [h] at hmod1
      omega
    rcases hb_even with ⟨m, rfl⟩
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      have : 2 ^ a ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hpow : 3 ^ (m + m) = 3 ^ m * 3 ^ m := by rw [pow_add]
    have h3m_ge : 3 ≤ 3 ^ m := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
    have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ a := by
      have h1 : 1 ≤ 3 ^ m := by omega
      zify [h1]
      have hz1 : ((3 ^ (m + m) : ℕ) : ℤ) = ((2 ^ a + 1 : ℕ) : ℤ) := by exact_mod_cast h
      have hz2 : ((3 ^ (m + m) : ℕ) : ℤ) = ((3 ^ m : ℕ) : ℤ) * ((3 ^ m : ℕ) : ℤ) := by exact_mod_cast hpow
      push_cast at hz1
      nlinarith
    have hd1 : 3 ^ m - 1 ∣ 2 ^ a := ⟨3 ^ m + 1, hfac.symm⟩
    have hd2 : 3 ^ m + 1 ∣ 2 ^ a := ⟨3 ^ m - 1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
    obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
    have hdiff : 2 ^ v = 2 ^ u + 2 := by omega
    have hu_le : u ≤ 1 := by
      by_contra hu2
      have h4u : 4 ∣ 2 ^ u := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ∣ 2 ^ u := Nat.pow_dvd_pow 2 (by omega)
      have hv_gt : u < v := by
        by_contra hle
        have : 2 ^ v ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h4v : 4 ∣ 2 ^ v := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
      rcases h4u with ⟨c1, hc1⟩
      rcases h4v with ⟨c2, hc2⟩
      omega
    have hu1 : u = 1 := by
      interval_cases u
      · omega
      · rfl
    rw [hu1, pow_one] at hu
    have hm1 : m = 1 := by
      have h3m : 3 ^ m = 3 ^ 1 := by omega
      exact Nat.pow_right_injective (by norm_num) h3m
    subst hm1
    norm_num

private lemma smooth3_sum_le_nine {x y : ℕ} (hcop : Nat.Coprime x y)
    (hx : IsSmooth 3 x) (hy : IsSmooth 3 y) (hxy : IsSmooth 3 (x + y)) : x + y ≤ 9 := by
  have h1 : x = 1 ∨ y = 1 := by
    by_contra hne
    push Not at hne
    have h2_not_both : ¬ (2 ∣ x ∧ 2 ∣ y) := fun ⟨h2x, h2y⟩ => by
      have := Nat.dvd_gcd h2x h2y
      rw [hcop.gcd_eq_one] at this; omega
    have h3_not_both : ¬ (3 ∣ x ∧ 3 ∣ y) := fun ⟨h3x, h3y⟩ => by
      have := Nat.dvd_gcd h3x h3y
      rw [hcop.gcd_eq_one] at this; omega
    have hcop_x : Nat.Coprime x (x + y) := Nat.coprime_self_add_right.mpr hcop
    have hcop_y : Nat.Coprime y (x + y) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr hcop.symm
    obtain ⟨px, hpx, hpxd⟩ := Nat.exists_prime_and_dvd hne.1
    obtain ⟨py, hpy, hpyd⟩ := Nat.exists_prime_and_dvd hne.2
    have hpx_c : px = 2 ∨ px = 3 := by have := hx.2 px hpx hpxd; have := hpx.two_le; omega
    have hpy_c : py = 2 ∨ py = 3 := by have := hy.2 py hpy hpyd; have := hpy.two_le; omega
    have hxy_ne1 : x + y ≠ 1 := by have := hx.1; have := hy.1; omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hxy_ne1
    have hp_c : p = 2 ∨ p = 3 := by have := hxy.2 p hp hpd; have := hp.two_le; omega
    rcases hpx_c with rfl | rfl <;> rcases hpy_c with rfl | rfl <;> rcases hp_c with rfl | rfl
    · exact h2_not_both ⟨hpxd, hpyd⟩
    · exact h2_not_both ⟨hpxd, hpyd⟩
    · have := Nat.dvd_gcd hpxd hpd; rw [hcop_x.gcd_eq_one] at this; omega
    · have := Nat.dvd_gcd hpyd hpd; rw [hcop_y.gcd_eq_one] at this; omega
    · have := Nat.dvd_gcd hpyd hpd; rw [hcop_y.gcd_eq_one] at this; omega
    · have := Nat.dvd_gcd hpxd hpd; rw [hcop_x.gcd_eq_one] at this; omega
    · exact h3_not_both ⟨hpxd, hpyd⟩
    · exact h3_not_both ⟨hpxd, hpyd⟩
  have haux : ∀ z : ℕ, IsSmooth 3 z → IsSmooth 3 (z + 1) → z + 1 ≤ 9 := by
    intro z hz hz1
    by_cases hz_eq1 : z = 1
    · omega
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hz_eq1
      have hp_c : p = 2 ∨ p = 3 := by have := hz.2 p hp hpd; have := hp.two_le; omega
      rcases hp_c with rfl | rfl
      · have h2_not : ¬ 2 ∣ z + 1 := fun h => by rcases hpd with ⟨c, rfl⟩; rcases h with ⟨d, hd⟩; omega
        obtain ⟨b, hb⟩ := smooth3_eq_pow_of_not_dvd_two hz1 h2_not
        have hb_pos : b ≠ 0 := by intro hb0; rw [hb0, pow_zero] at hb; have := hz.1; omega
        have h3_z1 : 3 ∣ z + 1 := hb ▸ dvd_pow_self 3 hb_pos
        have h3_not : ¬ 3 ∣ z := fun h => by rcases h with ⟨c, rfl⟩; rcases h3_z1 with ⟨d, hd⟩; omega
        obtain ⟨a, ha⟩ := smooth3_eq_pow_of_not_dvd_three hz h3_not
        have heq : 3 ^ b = 2 ^ a + 1 := by omega
        have hle := three_pow_sub_two_pow_eq_one heq
        omega
      · have h3_not : ¬ 3 ∣ z + 1 := fun h => by rcases hpd with ⟨c, rfl⟩; rcases h with ⟨d, hd⟩; omega
        obtain ⟨a, ha⟩ := smooth3_eq_pow_of_not_dvd_three hz1 h3_not
        have ha_pos : a ≠ 0 := by intro ha0; rw [ha0, pow_zero] at ha; have := hz.1; omega
        have h2_z1 : 2 ∣ z + 1 := ha ▸ dvd_pow_self 2 ha_pos
        have h2_not : ¬ 2 ∣ z := fun h => by rcases h with ⟨c, rfl⟩; rcases h2_z1 with ⟨d, hd⟩; omega
        obtain ⟨b, hb⟩ := smooth3_eq_pow_of_not_dvd_two hz h2_not
        have heq : 2 ^ a = 3 ^ b + 1 := by omega
        have hle := two_pow_sub_three_pow_eq_one heq
        omega
  rcases h1 with rfl | rfl
  · rw [add_comm]; exact haux y hy (by rwa [add_comm])
  · exact haux x hx hxy

theorem OMA.solution : type_of% @OMA.S_oeis_a376925.main := by
  constructor
  · refine ⟨8, 1, by decide, ?_, ?_, ?_, by norm_num⟩
    · rw [nth_prime_one]
      refine ⟨by norm_num, fun q hq hqd => ?_⟩
      have h8 : 8 = 2 ^ 3 := by norm_num
      rw [h8] at hqd
      have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
      omega
    · rw [nth_prime_one]
      exact ⟨by norm_num, fun q hq hqd => absurd (Nat.dvd_one.mp hqd) hq.ne_one⟩
    · rw [nth_prime_one]
      refine ⟨by norm_num, fun q hq hqd => ?_⟩
      have h9 : 8 + 1 = 3 ^ 2 := by norm_num
      rw [h9] at hqd
      have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hqd)
      omega
  · rintro s ⟨x, y, hcop, hx, hy, hxy, rfl⟩
    rw [show 2 - 1 = 1 from rfl, nth_prime_one] at hx hy hxy
    exact smooth3_sum_le_nine hcop hx hy hxy

import OMAStatements.S_oeis_a307303
import Mathlib

open OMA.S_oeis_a307303

theorem AW_Q : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, (k : ℤ) ∣ z ^ 2 - 2 →
    ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = -(k : ℤ) ∧ (k : ℤ) ∣ x - z * y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk z hz
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · exact ⟨1, 1, by norm_num, by simp⟩
  · refine ⟨0, 1, by norm_num, ?_⟩
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' z
    · subst hm
      exact ⟨-m, by push_cast; ring⟩
    · exfalso
      subst hm
      have e : (2 * m + 1) ^ 2 - 2 = 2 * (2 * m ^ 2 + 2 * m - 1) + 1 := by ring
      rw [e] at hz
      generalize 2 * m ^ 2 + 2 * m - 1 = u at hz
      push_cast at hz
      omega
  · have hk0 : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
    obtain ⟨z0, hzz, hb1, hb2⟩ : ∃ z0 : ℤ, (k : ℤ) ∣ z - z0 ∧ -(k : ℤ) ≤ 2 * z0 ∧ 2 * z0 ≤ k := by
      have h1 := Int.emod_nonneg z hk0.ne'
      have h2 := Int.emod_lt_of_pos z hk0
      have hd : (k : ℤ) ∣ z - z % k := ⟨z / k, by rw [Int.emod_def]; ring⟩
      by_cases hc : 2 * (z % k) ≤ k
      · exact ⟨z % k, hd, by omega, hc⟩
      · refine ⟨z % k - k, ?_, by omega, by omega⟩
        have : z - (z % k - k) = (z - z % k) + k := by ring
        rw [this]
        exact dvd_add hd (dvd_refl _)
    have hz0 : (k : ℤ) ∣ z0 ^ 2 - 2 := by
      have : z0 ^ 2 - 2 = (z ^ 2 - 2) - (z - z0) * (z + z0) := by ring
      rw [this]
      exact dvd_sub hz (dvd_mul_of_dvd_left hzz _)
    obtain ⟨k', hk'⟩ := hz0
    have hsq : 4 * z0 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith
    have hk'lt : k' < k := by nlinarith
    have hk'pos : 1 ≤ k' := by
      by_contra hneg
      push Not at hneg
      have hz2 : z0 ^ 2 ≤ 2 := by nlinarith
      have hz1 : -1 ≤ z0 ∧ z0 ≤ 1 := by constructor <;> nlinarith
      obtain ⟨hz1a, hz1b⟩ := hz1
      have : z0 = -1 ∨ z0 = 0 ∨ z0 = 1 := by omega
      have hk3' : (3 : ℤ) ≤ k := by exact_mod_cast hk3
      have hk'0 : k' = 0 ∨ k' ≤ -1 := by omega
      rcases hk'0 with h0 | h0
      · rw [h0] at hk'
        rcases this with rfl | rfl | rfl <;> norm_num at hk'
      · have hm := mul_le_mul_of_nonneg_left h0 hk0.le
        rcases this with rfl | rfl | rfl <;> nlinarith
    obtain ⟨kn, hkn⟩ : ∃ kn : ℕ, (kn : ℤ) = k' := ⟨k'.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hknlt : kn < k := by omega
    have hkn1 : 1 ≤ kn := by omega
    have hdiv : (kn : ℤ) ∣ z0 ^ 2 - 2 := ⟨k, by rw [hk', hkn]; ring⟩
    obtain ⟨x', y', he, hc⟩ := ih kn hknlt hkn1 z0 hdiv
    rw [hkn] at he hc
    obtain ⟨t, ht⟩ := hc
    have hk'0 : k' ≠ 0 := by omega
    have e1 : k' * (k' * t ^ 2 + 2 * t * z0 * y' + k * y' ^ 2 + 1) = 0 := by
      have hx : x' = k' * t + z0 * y' := by linarith
      rw [hx] at he
      linear_combination he - y' ^ 2 * hk'
    have e2 := (mul_eq_zero.1 e1).resolve_left hk'0
    refine ⟨z0 * t + k * y', t, ?_, ?_⟩
    · linear_combination t ^ 2 * hk' + (k : ℤ) * e2
    · have : z0 * t + k * y' - z * t = k * y' - (z - z0) * t := by ring
      rw [this]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hzz _)

theorem AW_cop (k : ℕ) (hk : 1 ≤ k) (x y z : ℤ) (he : x ^ 2 - 2 * y ^ 2 = -(k : ℤ))
    (hc : (k : ℤ) ∣ x - z * y) (hz : (k : ℤ) ∣ z ^ 2 - 2) : Int.gcd x y = 1 := by
  set g := Int.gcd x y with hg
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left (a := x) (b := y)
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right (a := x) (b := y)
  rw [← hg] at ha hb
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  set m := -(a ^ 2 - 2 * b ^ 2) with hm
  have hkm : (k : ℤ) = g * (g * m) := by
    rw [ha, hb] at he
    linear_combination he
  have hg0 : (g : ℤ) ≠ 0 := by
    intro h0
    rw [h0] at hkm
    simp at hkm
    omega
  have hgpos : (0 : ℤ) < g := by positivity
  have hmpos : 0 < m := by
    by_contra hneg
    push Not at hneg
    have h1 : (g : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgpos.le hneg
    have h2 : (g : ℤ) * (g * m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgpos.le h1
    omega
  have h1 : (g * m : ℤ) ∣ a - z * b := by
    have : (g : ℤ) * (g * m) ∣ g * (a - z * b) := by
      rw [← hkm]
      have : (g : ℤ) * (a - z * b) = x - z * y := by rw [ha, hb]; ring
      rw [this]
      exact hc
    exact (mul_dvd_mul_iff_left hg0).1 this
  have h2 : (g * m : ℤ) ∣ z ^ 2 - 2 := (Dvd.intro_left _ hkm.symm).trans hz
  have h3 : (g * m : ℤ) ∣ m := by
    have e : -((a - z * b) * (a + z * b) + (z ^ 2 - 2) * b ^ 2) = m := by rw [hm]; ring
    have h3' := (dvd_add (dvd_mul_of_dvd_left h1 (a + z * b)) (dvd_mul_of_dvd_left h2 (b ^ 2))).neg_right
    rw [e] at h3'
    exact h3'
  have h4 := Int.le_of_dvd hmpos h3
  have h5 : (g : ℤ) ≤ 1 := by nlinarith
  have h6 : g ≤ 1 := by exact_mod_cast h5
  have h7 : 0 < g := by exact_mod_cast hgpos
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a307303.main := by
  intro k hk
  have : NeZero k := ⟨by omega⟩
  constructor
  · rintro ⟨x, y, hg, he⟩
    have hcop : IsCoprime y (k : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hxy : IsCoprime (x ^ 2) y := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_left
      have hd1 : ((Int.gcd y k : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y k
      have hd2 : ((Int.gcd y k : ℕ) : ℤ) ∣ (k : ℤ) := Int.gcd_dvd_right y k
      have hd3 : ((Int.gcd y k : ℕ) : ℤ) ∣ x ^ 2 := by
        have : x ^ 2 = 2 * y ^ 2 - k := by linarith
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hd1 (by norm_num)) _) hd2
      have hu := hxy.isUnit_of_dvd' hd3 hd1
      rw [Int.isUnit_iff] at hu
      omega
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨(x : ZMod k) * (u : ZMod k), ?_⟩
    have h1 : ((u * y + v * k : ℤ) : ZMod k) = 1 := by rw [huv]; simp
    push_cast at h1
    rw [ZMod.natCast_self, mul_zero, add_zero] at h1
    have h2 : ((x ^ 2 - 2 * y ^ 2 : ℤ) : ZMod k) = ((-(k : ℤ)) : ZMod k) := by rw [he]; push_cast; ring
    push_cast at h2
    rw [ZMod.natCast_self, neg_zero] at h2
    linear_combination (u : ZMod k) ^ 2 * h2 + 2 * ((u : ZMod k) * y + 1) * h1
  · rintro ⟨z, hz⟩
    set zi : ℤ := (z.val : ℤ) with hzi
    have hdz : (k : ℤ) ∣ zi ^ 2 - 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hzi]
      push_cast
      rw [ZMod.natCast_zmod_val, hz]
      ring
    obtain ⟨x, y, he, hc⟩ := AW_Q k hk zi hdz
    exact ⟨x, y, AW_cop k hk x y zi he hc hdz, he⟩

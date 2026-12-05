import OMAStatements.S_mo_143065
import Mathlib

namespace OMA.W239b
open OMA.S_mo_143065

lemma N_eq (z : O) : N z = z.re * z.re + z.re * z.im + 3 * z.im * z.im := by
  simp only [N, QuadraticAlgebra.norm_def]; ring

lemma N_nonneg (z : O) : 0 ≤ N z := by
  rw [N_eq]; nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma N_eq_zero (z : O) : N z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [N_eq] at h
    have h1 : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have h2 : z.re = 0 := by rw [h1] at h; nlinarith
    ext <;> simp [h1, h2]
  · rintro rfl; simp [N]

lemma N_mul (z w : O) : N (z * w) = N z * N w := by
  simp only [N, map_mul]

lemma bnd (z : O) (n : ℤ) (h : N z < n) : 11 * z.im ^ 2 < 4 * n ∧ (2 * z.re + z.im) ^ 2 < 4 * n := by
  rw [N_eq] at h
  constructor <;> nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma sqb (y K : ℤ) (hK : 0 ≤ K) (h : y ^ 2 < (K + 1) ^ 2) : -K ≤ y ∧ y ≤ K := by
  constructor <;> nlinarith

lemma euclid (a b : O) (hb : b ≠ 0) : ∃ q r : O, a = q * b + r ∧ N r < N b := by
  have hn : 0 < N b := lt_of_le_of_ne (N_nonneg b) (fun h => hb ((N_eq_zero b).1 h.symm))
  set n := N b with hn_def
  set u := a.re * b.re + a.re * b.im + 3 * a.im * b.im
  set v := a.im * b.re - a.re * b.im
  set t := (2 * v + n) / (2 * n)
  set f := v - t * n
  set s := (2 * u + f + n) / (2 * n)
  set e := u - s * n
  have h2n : 0 < 2 * n := by linarith
  have hf1 := Int.emod_nonneg (2 * v + n) (ne_of_gt h2n)
  have hf2 := Int.emod_lt_of_pos (2 * v + n) h2n
  have hf3 := Int.mul_ediv_add_emod (2 * v + n) (2 * n)
  have he1 := Int.emod_nonneg (2 * u + f + n) (ne_of_gt h2n)
  have he2 := Int.emod_lt_of_pos (2 * u + f + n) h2n
  have he3 := Int.mul_ediv_add_emod (2 * u + f + n) (2 * n)
  have hF1 : -n ≤ 2 * f := by simp only [f]; nlinarith
  have hF2 : 2 * f < n := by simp only [f]; nlinarith
  have hE1 : -n ≤ 2 * e + f := by simp only [e]; nlinarith
  have hE2 : 2 * e + f < n := by simp only [e]; nlinarith
  refine ⟨⟨s, t⟩, a - ⟨s, t⟩ * b, by ring, ?_⟩
  have key : N (a - ⟨s, t⟩ * b) * n = e * e + e * f + 3 * f * f := by
    simp only [e, f, u, v, hn_def, N_eq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring
  have hsq1 : (2 * e + f) ^ 2 ≤ n ^ 2 := by nlinarith
  have hsq2 : (2 * f) ^ 2 ≤ n ^ 2 := by nlinarith
  have : N (a - ⟨s, t⟩ * b) * n < n * n := by nlinarith
  exact lt_of_mul_lt_mul_right this (le_of_lt hn)

lemma isDomain : IsDomain O := by
  have : NoZeroDivisors O := ⟨fun {z w} h => by
    have := congrArg N h
    rw [N_mul, show N 0 = 0 from (N_eq_zero 0).2 rfl] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl ((N_eq_zero z).1 h1)
    · exact Or.inr ((N_eq_zero w).1 h1)⟩
  exact NoZeroDivisors.to_isDomain O

lemma rem_m3_4_m5_2 (r : O) (h : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨1, -3⟩ ∨ r = ⟨2, 2⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-3, 4⟩ - ⟨s, t⟩ * ⟨-5, 2⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-5, 2⟩ = 27 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-3, 4⟩ : O) - ⟨s, t⟩ * ⟨-5, 2⟩).im 3 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-3, 4⟩ : O) - ⟨s, t⟩ * ⟨-5, 2⟩).re + ((⟨-3, 4⟩ : O) - ⟨s, t⟩ * ⟨-5, 2⟩).im) 10 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 3 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_m5_2_m4_m1 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨-4, -1⟩ r) : r = ⟨2, -2⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-5, 2⟩ - ⟨s, t⟩ * ⟨-4, -1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-4, -1⟩ = 23 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨-4, -1⟩).im 2 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨-4, -1⟩).re + ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨-4, -1⟩).im) 9 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_m4_m1_2_m2 (r : O) (h : IsRem ⟨-4, -1⟩ ⟨2, -2⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨2, -1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-4, -1⟩ - ⟨s, t⟩ * ⟨2, -2⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨2, -2⟩ = 12 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-4, -1⟩ : O) - ⟨s, t⟩ * ⟨2, -2⟩).im 2 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-4, -1⟩ : O) - ⟨s, t⟩ * ⟨2, -2⟩).re + ((⟨-4, -1⟩ : O) - ⟨s, t⟩ * ⟨2, -2⟩).im) 6 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 0 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_2_m2_0_1 (r : O) (h : IsRem ⟨2, -2⟩ ⟨0, 1⟩ r) : r = ⟨-1, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨2, -2⟩ - ⟨s, t⟩ * ⟨0, 1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨0, 1⟩ = 3 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨2, -2⟩ : O) - ⟨s, t⟩ * ⟨0, 1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨2, -2⟩ : O) - ⟨s, t⟩ * ⟨0, 1⟩).re + ((⟨2, -2⟩ : O) - ⟨s, t⟩ * ⟨0, 1⟩).im) 3 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -3 ≤ s := by omega
  have hs2 : s ≤ 0 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 0 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_2_m2_2_m1 (r : O) (h : IsRem ⟨2, -2⟩ ⟨2, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨0, -1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨2, -2⟩ - ⟨s, t⟩ * ⟨2, -1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨2, -1⟩ = 5 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨2, -2⟩ : O) - ⟨s, t⟩ * ⟨2, -1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨2, -2⟩ : O) - ⟨s, t⟩ * ⟨2, -1⟩).re + ((⟨2, -2⟩ : O) - ⟨s, t⟩ * ⟨2, -1⟩).im) 4 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : 0 ≤ s := by omega
  have hs2 : s ≤ 3 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_m5_2_1_m3 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨1, -3⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨4, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-5, 2⟩ - ⟨s, t⟩ * ⟨1, -3⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨1, -3⟩ = 25 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨1, -3⟩).im 3 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨1, -3⟩).re + ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨1, -3⟩).im) 9 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -2 ≤ s := by omega
  have hs2 : s ≤ 1 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_1_m3_m4_m1 (r : O) (h : IsRem ⟨1, -3⟩ ⟨-4, -1⟩ r) : r = ⟨-2, 2⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨1, -3⟩ - ⟨s, t⟩ * ⟨-4, -1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-4, -1⟩ = 23 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨1, -3⟩ : O) - ⟨s, t⟩ * ⟨-4, -1⟩).im 2 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨1, -3⟩ : O) - ⟨s, t⟩ * ⟨-4, -1⟩).re + ((⟨1, -3⟩ : O) - ⟨s, t⟩ * ⟨-4, -1⟩).im) 9 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : -1 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_m4_m1_m2_2 (r : O) (h : IsRem ⟨-4, -1⟩ ⟨-2, 2⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨2, -1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-4, -1⟩ - ⟨s, t⟩ * ⟨-2, 2⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-2, 2⟩ = 12 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-4, -1⟩ : O) - ⟨s, t⟩ * ⟨-2, 2⟩).im 2 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-4, -1⟩ : O) - ⟨s, t⟩ * ⟨-2, 2⟩).re + ((⟨-4, -1⟩ : O) - ⟨s, t⟩ * ⟨-2, 2⟩).im) 6 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -2 ≤ s := by omega
  have hs2 : s ≤ 1 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_1_m3_4_0 (r : O) (h : IsRem ⟨1, -3⟩ ⟨4, 0⟩ r) : r = ⟨-3, 1⟩ ∨ r = ⟨1, 1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨1, -3⟩ - ⟨s, t⟩ * ⟨4, 0⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨4, 0⟩ = 16 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨1, -3⟩ : O) - ⟨s, t⟩ * ⟨4, 0⟩).im 2 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨1, -3⟩ : O) - ⟨s, t⟩ * ⟨4, 0⟩).re + ((⟨1, -3⟩ : O) - ⟨s, t⟩ * ⟨4, 0⟩).im) 7 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 0 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_4_0_m3_1 (r : O) (h : IsRem ⟨4, 0⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨4, 0⟩ - ⟨s, t⟩ * ⟨-3, 1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-3, 1⟩ = 9 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨4, 0⟩ : O) - ⟨s, t⟩ * ⟨-3, 1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨4, 0⟩ : O) - ⟨s, t⟩ * ⟨-3, 1⟩).re + ((⟨4, 0⟩ : O) - ⟨s, t⟩ * ⟨-3, 1⟩).im) 5 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -2 ≤ s := by omega
  have hs2 : s ≤ 1 := by omega
  have ht1 : -1 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_4_0_1_1 (r : O) (h : IsRem ⟨4, 0⟩ ⟨1, 1⟩ r) : r = ⟨-1, 0⟩ ∨ r = ⟨0, 1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨4, 0⟩ - ⟨s, t⟩ * ⟨1, 1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨1, 1⟩ = 5 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨4, 0⟩ : O) - ⟨s, t⟩ * ⟨1, 1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨4, 0⟩ : O) - ⟨s, t⟩ * ⟨1, 1⟩).re + ((⟨4, 0⟩ : O) - ⟨s, t⟩ * ⟨1, 1⟩).im) 4 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : 0 ≤ s := by omega
  have hs2 : s ≤ 3 := by omega
  have ht1 : -2 ≤ t := by omega
  have ht2 : t ≤ 0 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_m5_2_2_2 (r : O) (h : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ r) : r = ⟨1, -2⟩ ∨ r = ⟨3, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-5, 2⟩ - ⟨s, t⟩ * ⟨2, 2⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨2, 2⟩ = 20 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨2, 2⟩).im 2 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨2, 2⟩).re + ((⟨-5, 2⟩ : O) - ⟨s, t⟩ * ⟨2, 2⟩).im) 8 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -2 ≤ s := by omega
  have hs2 : s ≤ 1 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_2_2_1_m2 (r : O) (h : IsRem ⟨2, 2⟩ ⟨1, -2⟩ r) : r = ⟨-3, 1⟩ ∨ r = ⟨-2, -1⟩ ∨ r = ⟨3, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨2, 2⟩ - ⟨s, t⟩ * ⟨1, -2⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨1, -2⟩ = 11 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨2, 2⟩ : O) - ⟨s, t⟩ * ⟨1, -2⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨2, 2⟩ : O) - ⟨s, t⟩ * ⟨1, -2⟩).re + ((⟨2, 2⟩ : O) - ⟨s, t⟩ * ⟨1, -2⟩).im) 6 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -3 ≤ s := by omega
  have hs2 : s ≤ 0 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_1_m2_m3_1 (r : O) (h : IsRem ⟨1, -2⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨1, -2⟩ - ⟨s, t⟩ * ⟨-3, 1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-3, 1⟩ = 9 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨-3, 1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨-3, 1⟩).re + ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨-3, 1⟩).im) 5 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -2 ≤ s := by omega
  have hs2 : s ≤ 1 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_1_m2_m2_m1 (r : O) (h : IsRem ⟨1, -2⟩ ⟨-2, -1⟩ r) : r = ⟨-2, 1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨1, -2⟩ - ⟨s, t⟩ * ⟨-2, -1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-2, -1⟩ = 9 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨-2, -1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨-2, -1⟩).re + ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨-2, -1⟩).im) 5 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_1_m2_3_0 (r : O) (h : IsRem ⟨1, -2⟩ ⟨3, 0⟩ r) : r = ⟨-2, 1⟩ ∨ r = ⟨1, 1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨1, -2⟩ - ⟨s, t⟩ * ⟨3, 0⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨3, 0⟩ = 9 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨3, 0⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨3, 0⟩).re + ((⟨1, -2⟩ : O) - ⟨s, t⟩ * ⟨3, 0⟩).im) 5 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : -1 ≤ t := by omega
  have ht2 : t ≤ 0 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_2_2_3_0 (r : O) (h : IsRem ⟨2, 2⟩ ⟨3, 0⟩ r) : r = ⟨-1, -1⟩ ∨ r = ⟨2, -1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨2, 2⟩ - ⟨s, t⟩ * ⟨3, 0⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨3, 0⟩ = 9 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨2, 2⟩ : O) - ⟨s, t⟩ * ⟨3, 0⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨2, 2⟩ : O) - ⟨s, t⟩ * ⟨3, 0⟩).re + ((⟨2, 2⟩ : O) - ⟨s, t⟩ * ⟨3, 0⟩).im) 5 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_3_0_m1_m1 (r : O) (h : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨-1, 1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨3, 0⟩ - ⟨s, t⟩ * ⟨-1, -1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-1, -1⟩ = 5 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨3, 0⟩ : O) - ⟨s, t⟩ * ⟨-1, -1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨3, 0⟩ : O) - ⟨s, t⟩ * ⟨-1, -1⟩).re + ((⟨3, 0⟩ : O) - ⟨s, t⟩ * ⟨-1, -1⟩).im) 4 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -3 ≤ s := by omega
  have hs2 : s ≤ 0 := by omega
  have ht1 : -1 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_3_0_2_m1 (r : O) (h : IsRem ⟨3, 0⟩ ⟨2, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨0, -1⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨3, 0⟩ - ⟨s, t⟩ * ⟨2, -1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨2, -1⟩ = 5 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨3, 0⟩ : O) - ⟨s, t⟩ * ⟨2, -1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨3, 0⟩ : O) - ⟨s, t⟩ * ⟨2, -1⟩).re + ((⟨3, 0⟩ : O) - ⟨s, t⟩ * ⟨2, -1⟩).im) 4 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : -1 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_m1_m1_m1_1 (r : O) (h : IsRem ⟨-1, -1⟩ ⟨-1, 1⟩ r) : r = ⟨1, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-1, -1⟩ - ⟨s, t⟩ * ⟨-1, 1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-1, 1⟩ = 3 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-1, -1⟩ : O) - ⟨s, t⟩ * ⟨-1, 1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-1, -1⟩ : O) - ⟨s, t⟩ * ⟨-1, 1⟩).re + ((⟨-1, -1⟩ : O) - ⟨s, t⟩ * ⟨-1, 1⟩).im) 3 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -2 ≤ s := by omega
  have hs2 : s ≤ 0 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_m1_1_1_0 (r : O) (h : IsRem ⟨-1, 1⟩ ⟨1, 0⟩ r) : r = ⟨0, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨-1, 1⟩ - ⟨s, t⟩ * ⟨1, 0⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨1, 0⟩ = 1 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨-1, 1⟩ : O) - ⟨s, t⟩ * ⟨1, 0⟩).im 0 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨-1, 1⟩ : O) - ⟨s, t⟩ * ⟨1, 0⟩).re + ((⟨-1, 1⟩ : O) - ⟨s, t⟩ * ⟨1, 0⟩).im) 1 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -2 ≤ s := by omega
  have hs2 : s ≤ 0 := by omega
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_2_m1_0_m1 (r : O) (h : IsRem ⟨2, -1⟩ ⟨0, -1⟩ r) : r = ⟨-1, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨2, -1⟩ - ⟨s, t⟩ * ⟨0, -1⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨0, -1⟩ = 3 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨2, -1⟩ : O) - ⟨s, t⟩ * ⟨0, -1⟩).im 1 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨2, -1⟩ : O) - ⟨s, t⟩ * ⟨0, -1⟩).re + ((⟨2, -1⟩ : O) - ⟨s, t⟩ * ⟨0, -1⟩).im) 3 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 2 := by omega
  have ht1 : 0 ≤ t := by omega
  have ht2 : t ≤ 2 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_0_m1_m1_0 (r : O) (h : IsRem ⟨0, -1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨0, -1⟩ - ⟨s, t⟩ * ⟨-1, 0⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-1, 0⟩ = 1 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨0, -1⟩ : O) - ⟨s, t⟩ * ⟨-1, 0⟩).im 0 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨0, -1⟩ : O) - ⟨s, t⟩ * ⟨-1, 0⟩).re + ((⟨0, -1⟩ : O) - ⟨s, t⟩ * ⟨-1, 0⟩).im) 1 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 1 := by omega
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])

lemma rem_0_1_m1_0 (r : O) (h : IsRem ⟨0, 1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ := by
  obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
  have hr : r = ⟨0, 1⟩ - ⟨s, t⟩ * ⟨-1, 0⟩ := by rw [hq]; ring
  subst hr
  have hb : N ⟨-1, 0⟩ = 1 := by norm_num [N, QuadraticAlgebra.norm_def]
  rw [hb] at hn
  obtain ⟨h1, h2⟩ := bnd _ _ hn
  have hy := sqb ((⟨0, 1⟩ : O) - ⟨s, t⟩ * ⟨-1, 0⟩).im 0 (by norm_num) (by linarith)
  have hz := sqb (2 * ((⟨0, 1⟩ : O) - ⟨s, t⟩ * ⟨-1, 0⟩).re + ((⟨0, 1⟩ : O) - ⟨s, t⟩ * ⟨-1, 0⟩).im) 1 (by norm_num) (by linarith)
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hy hz
  have hs1 : -1 ≤ s := by omega
  have hs2 : s ≤ 1 := by omega
  have ht1 : -1 ≤ t := by omega
  have ht2 : t ≤ -1 := by omega
  interval_cases s <;> interval_cases t <;> first | (norm_num [N, QuadraticAlgebra.norm_def] at hn; done) | (norm_num [QuadraticAlgebra.ext_iff])
lemma chain_pos {g : Bool} {a b : O} {k : ℕ} (h : Chain g a b k) : 1 ≤ k := by
  cases h <;> omega

lemma ng_2_m2_0_1 : ∀ k, Chain false ⟨2, -2⟩ ⟨0, 1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_m2_0_1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_2_m2_0_1 _ hr with rfl
    · have := chain_pos hc; omega

lemma ng_2_m2_2_m1 : ∀ k, Chain false ⟨2, -2⟩ ⟨2, -1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_m2_2_m1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_2_m2_2_m1 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma ng_m4_m1_m2_2 : ∀ k, Chain false ⟨-4, -1⟩ ⟨-2, 2⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_m4_m1_m2_2 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_m4_m1_m2_2 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma ng_4_0_m3_1 : ∀ k, Chain false ⟨4, 0⟩ ⟨-3, 1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_4_0_m3_1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_4_0_m3_1 _ hr with rfl
    · have := chain_pos hc; omega

lemma ng_4_0_1_1 : ∀ k, Chain false ⟨4, 0⟩ ⟨1, 1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_4_0_1_1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_4_0_1_1 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma ng_1_m2_m3_1 : ∀ k, Chain false ⟨1, -2⟩ ⟨-3, 1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_1_m2_m3_1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_1_m2_m3_1 _ hr with rfl
    · have := chain_pos hc; omega

lemma ng_1_m2_m2_m1 : ∀ k, Chain false ⟨1, -2⟩ ⟨-2, -1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_1_m2_m2_m1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_1_m2_m2_m1 _ hr with rfl
    · have := chain_pos hc; omega

lemma ng_1_m2_3_0 : ∀ k, Chain false ⟨1, -2⟩ ⟨3, 0⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_1_m2_3_0 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_1_m2_3_0 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma ng_3_0_m1_m1 : ∀ k, Chain false ⟨3, 0⟩ ⟨-1, -1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_3_0_m1_m1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_3_0_m1_m1 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma ng_3_0_2_m1 : ∀ k, Chain false ⟨3, 0⟩ ⟨2, -1⟩ k → 2 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_3_0_2_m1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_3_0_2_m1 _ hr with rfl | rfl
    · have := chain_pos hc; omega
    · have := chain_pos hc; omega

lemma ng_m4_m1_2_m2 : ∀ k, Chain false ⟨-4, -1⟩ ⟨2, -2⟩ k → 3 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_m4_m1_2_m2 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_m4_m1_2_m2 _ hr with rfl | rfl
    · have := ng_2_m2_0_1 _ hc; omega
    · have := ng_2_m2_2_m1 _ hc; omega

lemma ng_1_m3_m4_m1 : ∀ k, Chain false ⟨1, -3⟩ ⟨-4, -1⟩ k → 3 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_1_m3_m4_m1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_1_m3_m4_m1 _ hr with rfl
    · have := ng_m4_m1_m2_2 _ hc; omega

lemma ng_1_m3_4_0 : ∀ k, Chain false ⟨1, -3⟩ ⟨4, 0⟩ k → 3 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_1_m3_4_0 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_1_m3_4_0 _ hr with rfl | rfl
    · have := ng_4_0_m3_1 _ hc; omega
    · have := ng_4_0_1_1 _ hc; omega

lemma ng_2_2_1_m2 : ∀ k, Chain false ⟨2, 2⟩ ⟨1, -2⟩ k → 3 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_2_1_m2 0 h0 with h | h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_2_2_1_m2 _ hr with rfl | rfl | rfl
    · have := ng_1_m2_m3_1 _ hc; omega
    · have := ng_1_m2_m2_m1 _ hc; omega
    · have := ng_1_m2_3_0 _ hc; omega

lemma ng_2_2_3_0 : ∀ k, Chain false ⟨2, 2⟩ ⟨3, 0⟩ k → 3 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_2_3_0 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_2_2_3_0 _ hr with rfl | rfl
    · have := ng_3_0_m1_m1 _ hc; omega
    · have := ng_3_0_2_m1 _ hc; omega

lemma ng_m5_2_m4_m1 : ∀ k, Chain false ⟨-5, 2⟩ ⟨-4, -1⟩ k → 4 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_m5_2_m4_m1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_m5_2_m4_m1 _ hr with rfl
    · have := ng_m4_m1_2_m2 _ hc; omega

lemma ng_m5_2_1_m3 : ∀ k, Chain false ⟨-5, 2⟩ ⟨1, -3⟩ k → 4 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_m5_2_1_m3 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_m5_2_1_m3 _ hr with rfl | rfl
    · have := ng_1_m3_m4_m1 _ hc; omega
    · have := ng_1_m3_4_0 _ hc; omega

lemma ng_m5_2_2_2 : ∀ k, Chain false ⟨-5, 2⟩ ⟨2, 2⟩ k → 4 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_m5_2_2_2 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_m5_2_2_2 _ hr with rfl | rfl
    · have := ng_2_2_1_m2 _ hc; omega
    · have := ng_2_2_3_0 _ hc; omega

lemma ng_m3_4_m5_2 : ∀ k, Chain false ⟨-3, 4⟩ ⟨-5, 2⟩ k → 5 ≤ k := by
  intro k h
  cases h with
  | last h0 => rcases rem_m3_4_m5_2 0 h0 with h | h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne _ hc =>
    rcases rem_m3_4_m5_2 _ hr with rfl | rfl | rfl
    · have := ng_m5_2_m4_m1 _ hc; omega
    · have := ng_m5_2_1_m3 _ hc; omega
    · have := ng_m5_2_2_2 _ hc; omega

lemma g_m1_1_1_0 : ∀ k, Chain true ⟨-1, 1⟩ ⟨1, 0⟩ k → k = 1 := by
  intro k h
  cases h with
  | last h0 => rfl
  | step hr hne hmin hc =>
    rcases rem_m1_1_1_0 _ hr with rfl
    · exact absurd rfl hne

lemma g_0_m1_m1_0 : ∀ k, Chain true ⟨0, -1⟩ ⟨-1, 0⟩ k → k = 1 := by
  intro k h
  cases h with
  | last h0 => rfl
  | step hr hne hmin hc =>
    rcases rem_0_m1_m1_0 _ hr with rfl
    · exact absurd rfl hne

lemma g_m1_m1_m1_1 : ∀ k, Chain true ⟨-1, -1⟩ ⟨-1, 1⟩ k → k = 2 := by
  intro k h
  cases h with
  | last h0 => rcases rem_m1_m1_m1_1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_m1_m1_m1_1 _ hr with rfl
    · have := g_m1_1_1_0 _ hc; omega

lemma g_2_m1_0_m1 : ∀ k, Chain true ⟨2, -1⟩ ⟨0, -1⟩ k → k = 2 := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_m1_0_m1 0 h0 with h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_2_m1_0_m1 _ hr with rfl
    · have := g_0_m1_m1_0 _ hc; omega

lemma g_3_0_m1_m1 : ∀ k, Chain true ⟨3, 0⟩ ⟨-1, -1⟩ k → k = 3 := by
  intro k h
  cases h with
  | last h0 => rcases rem_3_0_m1_m1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_3_0_m1_m1 _ hr with rfl | rfl
    · have := hmin rfl _ (⟨⟨⟨-1, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ ⟨-1, 1⟩); norm_num [N_eq] at this
    · have := g_m1_m1_m1_1 _ hc; omega

lemma g_3_0_2_m1 : ∀ k, Chain true ⟨3, 0⟩ ⟨2, -1⟩ k → k = 3 := by
  intro k h
  cases h with
  | last h0 => rcases rem_3_0_2_m1 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_3_0_2_m1 _ hr with rfl | rfl
    · have := hmin rfl _ (⟨⟨⟨0, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨3, 0⟩ ⟨2, -1⟩ ⟨0, -1⟩); norm_num [N_eq] at this
    · have := g_2_m1_0_m1 _ hc; omega

lemma g_2_2_3_0 : ∀ k, Chain true ⟨2, 2⟩ ⟨3, 0⟩ k → k = 4 := by
  intro k h
  cases h with
  | last h0 => rcases rem_2_2_3_0 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_2_2_3_0 _ hr with rfl | rfl
    · have := g_3_0_m1_m1 _ hc; omega
    · have := g_3_0_2_m1 _ hc; omega

lemma g_m5_2_2_2 : ∀ k, Chain true ⟨-5, 2⟩ ⟨2, 2⟩ k → k = 5 := by
  intro k h
  cases h with
  | last h0 => rcases rem_m5_2_2_2 0 h0 with h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_m5_2_2_2 _ hr with rfl | rfl
    · have := hmin rfl _ (⟨⟨⟨-1, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ ⟨3, 0⟩); norm_num [N_eq] at this
    · have := g_2_2_3_0 _ hc; omega

lemma g_m3_4_m5_2 : ∀ k, Chain true ⟨-3, 4⟩ ⟨-5, 2⟩ k → k = 6 := by
  intro k h
  cases h with
  | last h0 => rcases rem_m3_4_m5_2 0 h0 with h | h | h <;> simp_all [QuadraticAlgebra.ext_iff]
  | step hr hne hmin hc =>
    rcases rem_m3_4_m5_2 _ hr with rfl | rfl | rfl
    · have := hmin rfl _ (⟨⟨⟨1, 0⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩); norm_num [N_eq] at this
    · have := hmin rfl _ (⟨⟨⟨1, 0⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩); norm_num [N_eq] at this
    · have := g_m5_2_2_2 _ hc; omega

lemma c5 : Chain false ⟨-3, 4⟩ ⟨-5, 2⟩ 5 :=
  Chain.step (⟨⟨⟨1, -1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨-4, -1⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun h => absurd h (by decide))
    (Chain.step (⟨⟨⟨1, -1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-5, 2⟩ ⟨-4, -1⟩ ⟨2, -2⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun h => absurd h (by decide))
    (Chain.step (⟨⟨⟨1, -1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-4, -1⟩ ⟨2, -2⟩ ⟨0, 1⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun h => absurd h (by decide))
    (Chain.step (⟨⟨⟨-1, -1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨2, -2⟩ ⟨0, 1⟩ ⟨-1, 0⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun h => absurd h (by decide))
    (Chain.last (⟨⟨⟨0, -1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨0, 1⟩ ⟨-1, 0⟩ 0)))))

lemma c6 : Chain true ⟨-3, 4⟩ ⟨-5, 2⟩ 6 :=
  Chain.step (⟨⟨⟨1, 0⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_m3_4_m5_2 r' h' with rfl | rfl | rfl <;> norm_num [N_eq])
    (Chain.step (⟨⟨⟨-1, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-5, 2⟩ ⟨2, 2⟩ ⟨3, 0⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_m5_2_2_2 r' h' with rfl | rfl <;> norm_num [N_eq])
    (Chain.step (⟨⟨⟨1, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨2, 2⟩ ⟨3, 0⟩ ⟨-1, -1⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_2_2_3_0 r' h' with rfl | rfl <;> norm_num [N_eq])
    (Chain.step (⟨⟨⟨-1, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨3, 0⟩ ⟨-1, -1⟩ ⟨-1, 1⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_3_0_m1_m1 r' h' with rfl | rfl <;> norm_num [N_eq])
    (Chain.step (⟨⟨⟨-1, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-1, -1⟩ ⟨-1, 1⟩ ⟨1, 0⟩) (by simp [QuadraticAlgebra.ext_iff]) (fun _ r' h' => by rcases rem_m1_m1_m1_1 r' h' with rfl <;> norm_num [N_eq])
    (Chain.last (⟨⟨⟨-1, 1⟩, by norm_num [QuadraticAlgebra.ext_iff]⟩, by norm_num [N_eq]⟩ : IsRem ⟨-1, 1⟩ ⟨1, 0⟩ 0))))))

end OMA.W239b

theorem OMA.solution : type_of% @OMA.S_mo_143065.main :=
  ⟨OMA.W239b.isDomain, fun z => ⟨OMA.W239b.N_nonneg z, OMA.W239b.N_eq_zero z⟩,
    OMA.W239b.euclid, OMA.W239b.c5, OMA.W239b.ng_m3_4_m5_2, OMA.W239b.c6, OMA.W239b.g_m3_4_m5_2⟩

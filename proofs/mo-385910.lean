import OMAStatements.S_mo_385910
import Mathlib

open Polynomial Finset

namespace PolynomialSamples

noncomputable def trial (r : ℝ) : Polynomial ℝ :=
  C (9 / r^2) * X^4 - C (20 / r) * X^3 + C 12 * X^2

lemma degree {r : ℝ} (hr : 0 < r) : (trial r).natDegree = 4 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have h4 : i ≠ 4 := by omega
    have h3 : i ≠ 3 := by omega
    have h2 : i ≠ 2 := by omega
    simp [trial, coeff_C_mul, coeff_X_pow, h4, h3, h2]
  · apply le_natDegree_of_ne_zero
    have hc : (trial r).coeff 4 = 9 / r^2 := by
      norm_num [trial, coeff_C_mul, coeff_X_pow]
    rw [hc]
    positivity

lemma at_scale {r : ℝ} (hr : 0 < r) :
    (trial r).eval r = r^2 ∧ (trial r).derivative.eval r = 0 ∧
      (trial r).derivative.derivative.eval r = 12 := by
  constructor
  · norm_num [trial]
    field_simp
    ring
  constructor
  · norm_num [trial, derivative_C_mul_X_pow]
    field_simp
    ring
  · norm_num [trial, derivative_C_mul_X_pow, derivative_C_mul_X]
    field_simp
    ring

lemma sample_bound {r v m : ℝ} (hr : 0 < r) (hv : 0 ≤ v)
    (hm : v ≤ m) (hvr : v ≤ r) : ((trial r).eval v)^2 ≤ (41 * m^2)^2 := by
  let t := v/r
  have ht0 : 0 ≤ t := div_nonneg hv hr.le
  have ht1 : t ≤ 1 := (div_le_one hr).mpr hvr
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have he : (trial r).eval v = v^2 * (9*t^2 - 20*t + 12) := by
    simp [trial, t]
    ring
  have hcore : |9*t^2 - 20*t + 12| ≤ 41 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg t]
  have hvsq : v^2 ≤ m^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m + v by linarith)]
  have h : |(trial r).eval v| ≤ 41 * m^2 := by
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg v)]
    calc
      _ ≤ v^2 * 41 := mul_le_mul_of_nonneg_left hcore (sq_nonneg v)
      _ ≤ _ := by nlinarith
  rw [← sq_abs ((trial r).eval v)]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

end PolynomialSamples

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385910.main) := by
  open PolynomialSamples in
  rintro ⟨f, hf⟩
  let m := f 4
  let B : ℝ := 1 + ((m : ℝ) + 1) * (41 * (m : ℝ)^2)^2
  let r : ℝ := (m : ℝ) + B + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hmr : (m : ℝ) ≤ r := by dsimp [r]; linarith
  have hBr : B ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := hf (trial r) r
  obtain ⟨hv, hd, hdd⟩ := at_scale hr
  rw [PolynomialSamples.degree hr, hv, hd, hdd, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  change r^2 * 12 ≤ (1 + ∑ i ∈ range (m + 1), ((trial r).eval (i : ℝ))^2)^2 at h
  have hs : (∑ i ∈ range (m + 1), ((trial r).eval (i : ℝ))^2) ≤
      ((m : ℝ) + 1) * (41 * (m : ℝ)^2)^2 := by
    calc
      _ ≤ ∑ _i ∈ range (m + 1), (41 * (m : ℝ)^2)^2 := by
        apply sum_le_sum
        intro i hi
        have him : (i : ℝ) ≤ m := by
          exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
        exact sample_bound hr (Nat.cast_nonneg _) him (him.trans hmr)
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  have hsmall : 0 ≤ 1 + ∑ i ∈ range (m + 1), ((trial r).eval (i : ℝ))^2 := by positivity
  have hsq := pow_le_pow_left₀ hsmall (show
      1 + ∑ i ∈ range (m + 1), ((trial r).eval (i : ℝ))^2 ≤ r from
    (show 1 + _ ≤ B by dsimp [B]; linarith).trans hBr) 2
  nlinarith [sq_pos_of_pos hr]
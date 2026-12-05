import OMAReductions.R_Hall_hall_conjecture_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Proves `Hall.hall_conjecture.R1.H1`: sets `C = (1 : ℝ) / M` (`M ≥ 2`), discharges `x = 0`,
`x < 0`, `x = 1`, `y = 0`, and the far regime `x ≤ |y ^ 2 - x ^ 3|` using `√a ≤ a` for `a ≥ 1`,
normalizes `y` to `y.natAbs`, and lifts the squared integer bound
`(x : ℤ) < M ^ 2 * (y ^ 2 - x ^ 3) ^ 2` back to `(1 / M) * (|x| : ℝ) ^ (2⁻¹ : ℝ) < |y ^ 2 - x ^ 3|`.
-/

open Hall

private lemma rpow_half_le_self {a : ℝ} (ha : 1 ≤ a) : a ^ (2⁻¹ : ℝ) ≤ a := by
  have ha0 : 0 ≤ a := by linarith
  rw [← one_div, ← Real.sqrt_eq_rpow]
  by_contra h
  push Not at h
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  nlinarith [Real.sqrt_nonneg a]

private lemma inv_M_mul_rpow_half_lt {M : ℕ} (hM : 2 ≤ M) {a : ℝ} (ha : 1 ≤ a) :
    ((1 : ℝ) / (M : ℝ)) * a ^ (2⁻¹ : ℝ) < a := by
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hhalf : (1 : ℝ) / (M : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hle : a ^ (2⁻¹ : ℝ) ≤ a := rpow_half_le_self ha
  have hnonneg : 0 ≤ a ^ (2⁻¹ : ℝ) := Real.rpow_nonneg (by linarith) _
  nlinarith

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R1.H1 := by
  rintro ⟨M, hM2, hM⟩
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  refine ⟨(1 : ℝ) / (M : ℝ), by positivity, fun x y hne => ?_⟩
  suffices hmain : ((1 : ℝ) / (M : ℝ)) * ((|x| : ℤ) : ℝ) ^ (2⁻¹ : ℝ) < ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) by
    simpa [Int.cast_abs, Int.cast_sub, Int.cast_pow] using hmain
  have hne_sub : y ^ 2 - x ^ 3 ≠ 0 := sub_ne_zero.mpr hne
  have habs_pos : (1 : ℤ) ≤ |y ^ 2 - x ^ 3| := by
    have : 0 < |y ^ 2 - x ^ 3| := abs_pos.mpr hne_sub
    omega
  by_cases hx0 : x = 0
  · subst hx0
    have hpow0 : ((|(0 : ℤ)| : ℤ) : ℝ) ^ (2⁻¹ : ℝ) = 0 := by
      simp [Real.zero_rpow (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
    rw [hpow0, mul_zero]
    have : (1 : ℝ) ≤ ((|y ^ 2 - 0 ^ 3| : ℤ) : ℝ) := by exact_mod_cast habs_pos
    linarith
  · by_cases hxneg : x < 0
    · have hax1 : (1 : ℤ) ≤ |x| := by rw [abs_of_neg hxneg]; omega
      have haxr : (1 : ℝ) ≤ ((|x| : ℤ) : ℝ) := by exact_mod_cast hax1
      have hgap : |x| ≤ |y ^ 2 - x ^ 3| := by
        have hxle : x ≤ -1 := by omega
        have hx2 : (1 : ℤ) ≤ x ^ 2 := by nlinarith
        have hx3 : x ^ 3 ≤ x := by nlinarith
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
        have hpos_diff : 0 ≤ y ^ 2 - x ^ 3 := by linarith
        rw [abs_of_nonneg hpos_diff, abs_of_neg hxneg]
        linarith
      have hgapr : ((|x| : ℤ) : ℝ) ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by exact_mod_cast hgap
      exact (inv_M_mul_rpow_half_lt hM2 haxr).trans_le hgapr
    · by_cases hx1 : x = 1
      · subst hx1
        have hpow1 : ((|(1 : ℤ)| : ℤ) : ℝ) ^ (2⁻¹ : ℝ) = 1 := by simp
        rw [hpow1, mul_one]
        have h1 : (1 : ℝ) ≤ ((|y ^ 2 - 1 ^ 3| : ℤ) : ℝ) := by exact_mod_cast habs_pos
        have hlt : (1 : ℝ) / (M : ℝ) < 1 := by
          rw [div_lt_one hMpos]
          linarith
        exact hlt.trans_le h1
      · have hx2 : 2 ≤ x := by omega
        set xn : ℕ := x.toNat
        have hxn_eq : (xn : ℤ) = x := Int.toNat_of_nonneg (by omega)
        have hxn2 : 2 ≤ xn := by omega
        set yn : ℕ := y.natAbs
        have hyn_sq : (yn : ℤ) ^ 2 = y ^ 2 := by
          simp only [yn, Int.natAbs_sq]
        have habs_x : |x| = (xn : ℤ) := by
          rw [← hxn_eq]
          exact abs_of_nonneg (Int.natCast_nonneg xn)
        have haxr : (1 : ℝ) ≤ (xn : ℝ) := by exact_mod_cast (show 1 ≤ xn by omega)
        by_cases hyn0 : yn = 0
        · have hy0 : y = 0 := Int.natAbs_eq_zero.mp hyn0
          subst hy0
          have hgap : (xn : ℤ) ≤ |(0 : ℤ) ^ 2 - x ^ 3| := by
            rw [← hxn_eq]
            have hxn2_z : (2 : ℤ) ≤ (xn : ℤ) := by exact_mod_cast hxn2
            have hx2' : (1 : ℤ) ≤ (xn : ℤ) ^ 2 := by nlinarith
            have h1 : (xn : ℤ) ≤ (xn : ℤ) ^ 3 := by nlinarith
            have h2 : (0 : ℤ) ^ 2 - (xn : ℤ) ^ 3 = -(xn : ℤ) ^ 3 := by ring
            rw [h2, abs_neg, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg xn) 3)]
            exact h1
          have hgapr : (xn : ℝ) ≤ ((|(0 : ℤ) ^ 2 - x ^ 3| : ℤ) : ℝ) := by exact_mod_cast hgap
          rw [habs_x, Int.cast_natCast]
          exact (inv_M_mul_rpow_half_lt hM2 haxr).trans_le hgapr
        · have hyn1 : 1 ≤ yn := Nat.one_le_iff_ne_zero.mpr hyn0
          by_cases hclose : |(yn : ℤ) ^ 2 - (xn : ℤ) ^ 3| < (xn : ℤ)
          · have hne' : (yn : ℤ) ^ 2 ≠ (xn : ℤ) ^ 3 := by
              rw [hyn_sq, hxn_eq]
              exact hne
            have hsq_int : (xn : ℤ) < (M : ℤ) ^ 2 * ((yn : ℤ) ^ 2 - (xn : ℤ) ^ 3) ^ 2 :=
              hM xn yn hxn2 hyn1 hne' hclose
            have hsq_eq : ((yn : ℤ) ^ 2 - (xn : ℤ) ^ 3) ^ 2 = |y ^ 2 - x ^ 3| ^ 2 := by
              rw [hyn_sq, hxn_eq, sq_abs]
            rw [hsq_eq] at hsq_int
            have hsq_real : (xn : ℝ) < ((M : ℝ) * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ)) ^ 2 := by
              have hcast : ((xn : ℤ) : ℝ) < (((M : ℤ) ^ 2 * |y ^ 2 - x ^ 3| ^ 2 : ℤ) : ℝ) := by
                exact_mod_cast hsq_int
              simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow] at hcast
              linarith [show (M : ℝ) ^ 2 * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) ^ 2 =
                ((M : ℝ) * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ)) ^ 2 by ring]
            have hsqrt_lt : Real.sqrt (xn : ℝ) < (M : ℝ) * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by
              by_contra h
              push Not at h
              have hsq : Real.sqrt (xn : ℝ) ^ 2 = (xn : ℝ) := Real.sq_sqrt (Nat.cast_nonneg xn)
              have habs_nn : (0 : ℝ) ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by
                exact_mod_cast (show (0 : ℤ) ≤ |y ^ 2 - x ^ 3| from abs_nonneg _)
              have hprod_nn : 0 ≤ (M : ℝ) * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) :=
                mul_nonneg hMpos.le habs_nn
              nlinarith [Real.sqrt_nonneg (xn : ℝ)]
            rw [habs_x, Int.cast_natCast, ← one_div, ← Real.sqrt_eq_rpow, one_div_mul_eq_div,
              div_lt_iff₀ hMpos]
            linarith
          · push Not at hclose
            have hclose' : (xn : ℤ) ≤ |y ^ 2 - x ^ 3| := by
              rw [← hyn_sq, ← hxn_eq]
              exact hclose
            have hgapr : (xn : ℝ) ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by exact_mod_cast hclose'
            rw [habs_x, Int.cast_natCast]
            exact (inv_M_mul_rpow_half_lt hM2 haxr).trans_le hgapr

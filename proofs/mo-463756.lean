import OMAStatements.S_mo_463756
import Mathlib

open OMA.S_mo_463756

private theorem parityGap (q : ℚ) : q.num ^ 2 ≠ 2 * (q.den : ℤ) ^ 2 := by
  intro he
  have h : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    simpa [Int.natAbs_mul, pow_two] using congrArg Int.natAbs he
  have hd : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow (h ▸ dvd_mul_right 2 _)
  obtain ⟨k,hk⟩ := hd
  have h2 : q.den ^ 2 = 2 * k ^ 2 := by rw [hk] at h; nlinarith
  have hd' : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow (h2 ▸ dvd_mul_right 2 _)
  have hh := Nat.dvd_gcd (show 2 ∣ q.num.natAbs from ⟨k,hk⟩) hd'
  rw [q.reduced.gcd_eq_one] at hh
  omega

theorem OMA.solution : type_of% @OMA.S_mo_463756.main := by
  intro q
  let r := Real.sqrt 2
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r < 2 := by nlinarith
  have hb : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hb1 : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have hgap := Int.one_le_abs (sub_ne_zero.mpr (parityGap q))
  have gap : (1 : ℝ) ≤ |(q.num : ℝ)^2 - 2 * (q.den : ℝ)^2| := by exact_mod_cast hgap
  have hpow : 5 * (q.den : ℝ)^2 < (2 : ℝ)^precision q := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (5 * q.den ^ 2)
  let e := 1 / (2 : ℝ)^precision q
  have ep : 0 < e := by dsimp [e]; positivity
  have es : e * (5 * (q.den : ℝ)^2) < 1 := by dsimp [e]; rw [one_div_mul_eq_div]; exact (div_lt_one (by positivity)).mpr hpow
  have e1 : e < 1 := by nlinarith [mul_nonneg ep.le (show 0 ≤ 5*(q.den : ℝ)^2 - 1 by nlinarith [sq_nonneg ((q.den : ℝ)-1)])]
  have sep : e ≤ |(q : ℝ) - r| := by
    by_contra! hc
    have hc' := abs_lt.mp hc
    have hsum : |(q : ℝ) + r| < 5 := abs_lt.mpr (by constructor <;> linarith [hc'.1,hc'.2])
    have small : |(q : ℝ)-r| * |(q : ℝ)+r| < e * 5 := by nlinarith [mul_le_mul_of_nonneg_left hsum.le (abs_nonneg ((q : ℝ)-r))]
    have id : (q.num : ℝ)^2 - 2*(q.den : ℝ)^2 = (((q : ℝ)-r)*((q : ℝ)+r)) * (q.den : ℝ)^2 := by rw [← hq, ← hr]; ring
    simp only [id, abs_mul, abs_of_nonneg (sq_nonneg (q.den : ℝ))] at gap
    nlinarith [mul_lt_mul_of_pos_right small (sq_pos_of_pos hb)]
  by_cases h : q < 0 ∨ q ^ 2 < 2
  · have side : (q : ℝ) < r := by
      rcases h with h|h
      · have hh : (q : ℝ) < 0 := by exact_mod_cast h
        linarith
      · have hh : (q : ℝ)^2 < 2 := by exact_mod_cast h
        by_contra! hn
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (q : ℝ)+r by linarith)]
    rw [abs_of_neg (sub_neg.mpr side)] at sep
    refine ⟨Or.inl side, ?_⟩
    simpa [below,h,e,r] using (show (q : ℝ)+e ≤ r by linarith)
  · have hh : 0 ≤ (q : ℝ) := by exact_mod_cast le_of_not_gt (fun hn => h (Or.inl hn))
    have hs : 2 ≤ (q : ℝ)^2 := by exact_mod_cast le_of_not_gt (fun hn => h (Or.inr hn))
    have side : r ≤ (q : ℝ) := by
      by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < r+(q : ℝ) by linarith)]
    rw [abs_of_nonneg (sub_nonneg.mpr side)] at sep
    refine ⟨Or.inr (by change r < _; linarith), ?_⟩
    simpa [below,h,e,r] using (show r+e ≤ (q : ℝ) by linarith)

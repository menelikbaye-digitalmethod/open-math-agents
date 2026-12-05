import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H2_R1
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A dyadic scale for the density parameter -/

open Filter Asymptotics

/-- Eight times the binary logarithm meets the exponential threshold and is
below every prescribed positive-power scale for sufficiently large inputs. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H2_R1.H2 := by
  intro C T
  have hSmall : (fun l : ℕ => (8 * (l : ℝ)) ^ C) =o[atTop] (fun l : ℕ => (2 : ℝ) ^ l) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) C (by norm_num : (1 : ℝ) < 2)
    simpa only [mul_pow] using h.const_mul_left ((8 : ℝ) ^ C)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hSmall.bound (by norm_num : (0 : ℝ) < 1))
  refine eventually_atTop.mpr ⟨2 ^ max 1 (max L T), fun j hj => ?_⟩
  let l := Nat.log 2 j
  have hjPos : 0 < j := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hj
  have hl : max 1 (max L T) ≤ l := Nat.le_log_of_pow_le (by decide) hj
  have hlL : L ≤ l := (le_max_left L T).trans ((le_max_right 1 _).trans hl)
  have hlT : T ≤ l := (le_max_right L T).trans ((le_max_right 1 _).trans hl)
  have hl1 : 1 ≤ l := (le_max_left 1 _).trans hl
  have hPolyReal : (8 * (l : ℝ)) ^ C ≤ (2 : ℝ) ^ l := by
    have h8 : 0 ≤ (8 * (l : ℝ)) ^ C := by positivity
    have h2 : 0 ≤ (2 : ℝ) ^ l := by positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg h8, abs_of_nonneg h2, one_mul] using hL l hlL
  have hPoly : (8 * l) ^ C ≤ (2 : ℕ) ^ l := by exact_mod_cast hPolyReal
  refine ⟨8 * l, by omega, hPoly.trans (Nat.pow_log_le_self 2 hjPos.ne'), ?_⟩
  calc
    j ^ 4 < (2 ^ (l + 1) : ℕ) ^ 4 :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) j) (by decide)
    _ = 2 ^ ((l + 1) * 4) := by rw [pow_mul]
    _ ≤ 2 ^ (8 * l) := Nat.pow_le_pow_right (by decide) (by omega)

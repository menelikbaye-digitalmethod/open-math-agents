import OMAStatements.S_arxiv_2410_18269
import Mathlib

open OMA.S_arxiv_2410_18269

private lemma mvt_rpow_neg {γ u v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hvu : v ≤ u) :
    (u - v) * (γ * u ^ (-γ - 1)) ≤ v ^ (-γ) - u ^ (-γ) ∧
    v ^ (-γ) - u ^ (-γ) ≤ (u - v) * (γ * v ^ (-γ - 1)) := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x : ℝ => x ^ (-γ)) (Set.Icc v u) := by
      intro x hx
      exact (Real.continuousAt_rpow_const x (-γ) (Or.inl (lt_of_lt_of_le hv hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo v u,
        HasDerivAt (fun t : ℝ => t ^ (-γ)) ((-γ) * x ^ (-γ - 1)) x := by
      intro x hx
      exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans hv hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-γ))
      (fun x => (-γ) * x ^ (-γ - 1)) hlt hcont hderiv
    have hdiff : v ^ (-γ) - u ^ (-γ) = (u - v) * (γ * ξ ^ (-γ - 1)) := by
      have huv : u - v ≠ 0 := by linarith
      field_simp at hslope
      linarith
    have hξ_pos : 0 < ξ := lt_trans hv hξ.1
    have hexp_neg : -γ - 1 < 0 := by linarith
    have hlow : u ^ (-γ - 1) ≤ ξ ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le hexp_neg.le
    have hhi : ξ ^ (-γ - 1) ≤ v ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hv hξ.1.le hexp_neg.le
    rw [hdiff]
    constructor
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hγ.le) (by linarith)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi hγ.le) (by linarith)

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18269.main := by
  constructor
  · intro γ α hα hαγ
    have hγ : 0 < γ := by linarith
    have hε : 0 < (γ + 1 - α) / (γ + 1) := div_pos (by linarith) (by linarith)
    have hlo := (isLittleO_log_rpow_atTop hε).bound (show 0 < γ ^ (1 / (γ + 1)) / 2 by positivity)
    rw [Filter.eventually_atTop] at hlo
    obtain ⟨R, hR⟩ := hlo
    refine ⟨max 2 ⌈R⌉₊, fun n hn u v hv hvu hu => ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hnR : R ≤ (n : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hbd := hR (n : ℝ) hnR
    rw [Real.norm_of_nonneg hlog_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbd
    have h2log : 2 * Real.log (n : ℝ) ≤ γ ^ (1 / (γ + 1)) * (n : ℝ) ^ ((γ + 1 - α) / (γ + 1)) := by
      linarith
    have hpow_le : (2 * Real.log (n : ℝ)) ^ (γ + 1) ≤ γ * (n : ℝ) ^ (γ + 1 - α) := by
      calc (2 * Real.log (n : ℝ)) ^ (γ + 1)
          ≤ (γ ^ (1 / (γ + 1)) * (n : ℝ) ^ ((γ + 1 - α) / (γ + 1))) ^ (γ + 1) :=
            Real.rpow_le_rpow (by positivity) h2log (by linarith)
        _ = γ * (n : ℝ) ^ (γ + 1 - α) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hγ.le, ← Real.rpow_mul hn_pos.le,
                one_div_mul_cancel (by linarith : γ + 1 ≠ 0), Real.rpow_one,
                div_mul_cancel₀ _ (by linarith : γ + 1 ≠ 0)]
    have hrate : (n : ℝ) ^ α ≤ γ * u ^ (-γ - 1) := by
      have hu_pos : 0 < u := lt_of_lt_of_le hv hvu
      have h1 : (2 * Real.log (n : ℝ) / (n : ℝ)) ^ (-γ - 1) ≤ u ^ (-γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hu_pos hu (by linarith)
      have h2 : (n : ℝ) ^ α ≤ γ * (2 * Real.log (n : ℝ) / (n : ℝ)) ^ (-γ - 1) := by
        rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by positivity),
            Real.div_rpow (by positivity) hn_pos.le, inv_div]
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        have hmul : (n : ℝ) ^ α * (2 * Real.log (n : ℝ)) ^ (γ + 1) ≤
            (n : ℝ) ^ α * (γ * (n : ℝ) ^ (γ + 1 - α)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have hexp : (n : ℝ) ^ α * (γ * (n : ℝ) ^ (γ + 1 - α)) = γ * (n : ℝ) ^ (γ + 1) := by
          rw [mul_left_comm, ← Real.rpow_add hn_pos]
          congr 2; ring
        linarith
      exact le_trans h2 (mul_le_mul_of_nonneg_left h1 hγ.le)
    have hmvt := (mvt_rpow_neg hγ hv hvu).1
    refine ⟨by unfold cFix; positivity, ?_, ?_⟩
    · unfold cFix cRun
      rw [← Real.exp_sub, ← Real.exp_sub, Real.exp_le_exp]
      have hmul : (u - v) * (n : ℝ) ^ α ≤ (u - v) * (γ * u ^ (-γ - 1)) :=
        mul_le_mul_of_nonneg_left hrate (by linarith)
      linarith
    · unfold cRun
      rw [← Real.exp_sub, Real.exp_le_one_iff]
      have : 0 ≤ (n : ℝ) ^ α * (u - v) := mul_nonneg (by positivity) (by linarith)
      linarith
  · intro γ hγ
    refine ⟨γ, hγ, fun n hn u v hv hvu _ => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv
    have hmvt := (mvt_rpow_neg hγ hv_pos hvu).2
    have hrate : γ * v ^ (-γ - 1) ≤ γ * (n : ℝ) ^ (γ + 1) := by
      have h1 : v ^ (-γ - 1) ≤ (2 / (n : ℝ)) ^ (-γ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hv (by linarith)
      have h2 : (2 / (n : ℝ)) ^ (-γ - 1) ≤ (n : ℝ) ^ (γ + 1) := by
        rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by positivity),
            Real.div_rpow (by norm_num) hn_pos.le, inv_div]
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (γ + 1) :=
          Real.one_le_rpow (by norm_num) (by linarith)
        exact div_le_self (by positivity) h2pow
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) hγ.le
    refine ⟨by unfold cRun; positivity, ?_, ?_⟩
    · unfold cRun cFix
      rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_mul, Real.exp_le_exp]
      have hmul : (u - v) * (γ * v ^ (-γ - 1)) ≤ (u - v) * (γ * (n : ℝ) ^ (γ + 1)) :=
        mul_le_mul_of_nonneg_left hrate (by linarith)
      linarith
    · unfold cFix
      rw [← Real.exp_sub, Real.exp_le_one_iff]
      have hle : u ^ (-γ) ≤ v ^ (-γ) := Real.rpow_le_rpow_of_nonpos hv_pos hvu (by linarith)
      linarith

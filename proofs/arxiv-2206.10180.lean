import OMAStatements.S_arxiv_2206_10180
import Mathlib

open OMA.S_arxiv_2206_10180 Real Filter Topology

private lemma gamma_pos_not_neg_nat {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := by
  intro m hm
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma rho_eq_shifted {p : ℝ} (hp : 0 < p) :
    rho p = 3 * Gamma (2 / p + 1) ^ 2 / (Gamma (1 / p + 1) * Gamma (3 / p + 1)) - 3 := by
  unfold rho
  have h1 : Gamma (1 / p + 1) = (1 / p) * Gamma (1 / p) := Real.Gamma_add_one (by positivity)
  have h2 : Gamma (2 / p + 1) = (2 / p) * Gamma (2 / p) := Real.Gamma_add_one (by positivity)
  have h3 : Gamma (3 / p + 1) = (3 / p) * Gamma (3 / p) := Real.Gamma_add_one (by positivity)
  rw [h1, h2, h3]
  have hg1 : Gamma (1 / p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg3 : Gamma (3 / p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hp.ne']
  ring

private lemma log_ratio_eq_sum (x : ℝ) (n : ℕ) :
    2 * BohrMollerup.logGammaSeq (2 * x) n - BohrMollerup.logGammaSeq x n -
        BohrMollerup.logGammaSeq (3 * x) n =
      ∑ m ∈ Finset.range (n + 1),
        (Real.log (x + (m : ℝ)) + Real.log (3 * x + (m : ℝ)) - 2 * Real.log (2 * x + (m : ℝ))) := by
  unfold BohrMollerup.logGammaSeq
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma term_eq_log {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.log (x + (m : ℝ)) + Real.log (3 * x + (m : ℝ)) - 2 * Real.log (2 * x + (m : ℝ)) =
      Real.log (((x + (m : ℝ)) * (3 * x + (m : ℝ))) / (2 * x + (m : ℝ)) ^ 2) := by
  have h1 : (0 : ℝ) < x + (m : ℝ) := by positivity
  have h2 : (0 : ℝ) < 3 * x + (m : ℝ) := by positivity
  have h3 : (0 : ℝ) < 2 * x + (m : ℝ) := by positivity
  rw [Real.log_div (mul_pos h1 h2).ne' (pow_pos h3 2).ne', Real.log_mul h1.ne' h2.ne',
      Real.log_pow]
  push_cast
  ring

private lemma term_strict_anti {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) {m : ℕ} (hm : 1 ≤ m) :
    Real.log (x₂ + (m : ℝ)) + Real.log (3 * x₂ + (m : ℝ)) - 2 * Real.log (2 * x₂ + (m : ℝ)) <
      Real.log (x₁ + (m : ℝ)) + Real.log (3 * x₁ + (m : ℝ)) - 2 * Real.log (2 * x₁ + (m : ℝ)) := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ h12
  rw [term_eq_log hx₁ m, term_eq_log hx₂ m]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply Real.log_lt_log
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : ((x₁ + (m : ℝ)) * (3 * x₁ + (m : ℝ))) * (2 * x₂ + (m : ℝ)) ^ 2 -
        ((x₂ + (m : ℝ)) * (3 * x₂ + (m : ℝ))) * (2 * x₁ + (m : ℝ)) ^ 2 =
        (m : ℝ) * (x₂ - x₁) * ((m : ℝ) * (x₁ + x₂) + 4 * x₁ * x₂) := by ring
    have hpos : 0 < (m : ℝ) * (x₂ - x₁) * ((m : ℝ) * (x₁ + x₂) + 4 * x₁ * x₂) := by
      have : 0 < x₂ - x₁ := by linarith
      positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10180.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hcont : ContinuousAt rho 1 := by
      unfold rho
      have hc1 : ContinuousAt (fun p : ℝ => Gamma (1 / p)) 1 :=
        (Real.differentiableAt_Gamma (gamma_pos_not_neg_nat (by norm_num : (0 : ℝ) < 1 / 1))).continuousAt.comp
          (continuousAt_const.div continuousAt_id one_ne_zero)
      have hc2 : ContinuousAt (fun p : ℝ => Gamma (2 / p)) 1 :=
        (Real.differentiableAt_Gamma (gamma_pos_not_neg_nat (by norm_num : (0 : ℝ) < 2 / 1))).continuousAt.comp
          (continuousAt_const.div continuousAt_id one_ne_zero)
      have hc3 : ContinuousAt (fun p : ℝ => Gamma (3 / p)) 1 :=
        (Real.differentiableAt_Gamma (gamma_pos_not_neg_nat (by norm_num : (0 : ℝ) < 3 / 1))).continuousAt.comp
          (continuousAt_const.div continuousAt_id one_ne_zero)
      have hden : Gamma (1 / 1) * Gamma (3 / 1) ≠ 0 := by
        simp only [div_one]
        exact mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
          (Real.Gamma_pos_of_pos (by norm_num)).ne'
      exact ((continuousAt_const.mul (hc2.pow 2)).div (hc1.mul hc3) hden).sub continuousAt_const
    have hval : rho 1 = -1 := by
      unfold rho
      have hg1 : Gamma 1 = 1 := Real.Gamma_one
      have hg2 : Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, hg1, mul_one]
      have hg3 : Gamma 3 = 2 := by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg2, mul_one]
      rw [div_one, div_one, div_one, hg1, hg2, hg3]
      norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have ht (c : ℝ) : Tendsto (fun p : ℝ => Gamma (c / p + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun p : ℝ => c / p + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      rw [zero_add] at h1
      have hc := (Real.differentiableAt_Gamma (gamma_pos_not_neg_nat zero_lt_one)).continuousAt.tendsto.comp h1
      rwa [Real.Gamma_one] at hc
    have hlim : Tendsto
        (fun p : ℝ => 3 * Gamma (2 / p + 1) ^ 2 / (Gamma (1 / p + 1) * Gamma (3 / p + 1)) - 3)
        atTop (𝓝 (3 * (1 : ℝ) ^ 2 / (1 * 1) - 3)) :=
      ((tendsto_const_nhds.mul ((ht 2).pow 2)).div ((ht 1).mul (ht 3)) (by norm_num)).sub
        tendsto_const_nhds
    rw [show 3 * (1 : ℝ) ^ 2 / (1 * 1) - 3 = 0 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (rho_eq_shifted hp).symm
  · intro p₁ hp₁ p₂ hp₂ hlt
    change 1 ≤ p₁ at hp₁
    change 1 ≤ p₂ at hp₂
    have hp₁_pos : 0 < p₁ := by linarith
    have hp₂_pos : 0 < p₂ := by linarith
    set x₁ := 1 / p₂
    set x₂ := 1 / p₁
    have hx₁ : 0 < x₁ := by positivity
    have hx₂ : 0 < x₂ := by positivity
    have h12 : x₁ < x₂ := one_div_lt_one_div_of_lt hp₁_pos hlt
    let L : ℝ → ℕ → ℝ := fun x n =>
      2 * BohrMollerup.logGammaSeq (2 * x) n - BohrMollerup.logGammaSeq x n -
        BohrMollerup.logGammaSeq (3 * x) n
    have hL_tend (x : ℝ) (hx : 0 < x) :
        Tendsto (L x) atTop (𝓝 (Real.log (Gamma (2 * x) ^ 2 / (Gamma x * Gamma (3 * x))))) := by
      have hlim := ((BohrMollerup.tendsto_log_gamma (by linarith : 0 < 2 * x)).const_mul 2).sub
        (BohrMollerup.tendsto_log_gamma hx) |>.sub
        (BohrMollerup.tendsto_log_gamma (by linarith : 0 < 3 * x))
      have heq : 2 * Real.log (Gamma (2 * x)) - Real.log (Gamma x) - Real.log (Gamma (3 * x)) =
          Real.log (Gamma (2 * x) ^ 2 / (Gamma x * Gamma (3 * x))) := by
        have hg1 := Real.Gamma_pos_of_pos hx
        have hg2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * x)
        have hg3 := Real.Gamma_pos_of_pos (by linarith : 0 < 3 * x)
        rw [Real.log_div (pow_pos hg2 2).ne' (mul_pos hg1 hg3).ne', Real.log_pow,
            Real.log_mul hg1.ne' hg3.ne']
        push_cast
        ring
      rwa [heq] at hlim
    let t : ℝ → ℕ → ℝ := fun x m =>
      Real.log (x + (m : ℝ)) + Real.log (3 * x + (m : ℝ)) - 2 * Real.log (2 * x + (m : ℝ))
    set δ : ℝ := t x₁ 1 - t x₂ 1
    have hδ : 0 < δ := sub_pos.mpr (term_strict_anti hx₁ h12 le_rfl)
    have hL_le : ∀ᶠ n : ℕ in atTop, L x₂ n + δ ≤ L x₁ n := by
      rw [eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      change 2 * BohrMollerup.logGammaSeq (2 * x₂) n - BohrMollerup.logGammaSeq x₂ n -
        BohrMollerup.logGammaSeq (3 * x₂) n + δ ≤
        2 * BohrMollerup.logGammaSeq (2 * x₁) n - BohrMollerup.logGammaSeq x₁ n -
        BohrMollerup.logGammaSeq (3 * x₁) n
      rw [log_ratio_eq_sum x₁ n, log_ratio_eq_sum x₂ n]
      have hsub : ∑ m ∈ Finset.range (n + 1), t x₁ m - ∑ m ∈ Finset.range (n + 1), t x₂ m =
          ∑ m ∈ Finset.range (n + 1), (t x₁ m - t x₂ m) :=
        (Finset.sum_sub_distrib _ _).symm
      have hge : δ ≤ ∑ m ∈ Finset.range (n + 1), (t x₁ m - t x₂ m) := by
        have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hnonneg : ∀ m ∈ Finset.range (n + 1), 0 ≤ t x₁ m - t x₂ m := by
          intro m _
          cases m with
          | zero =>
            have ht0 (x : ℝ) (hx : 0 < x) : t x 0 = Real.log (3 / 4) := by
              dsimp only [t]
              rw [term_eq_log hx 0]
              congr 1
              simp only [Nat.cast_zero, add_zero]
              field_simp [hx.ne']
              ring
            rw [ht0 x₁ hx₁, ht0 x₂ hx₂, sub_self]
          | succ k =>
            exact sub_nonneg.mpr (term_strict_anti hx₁ h12 (Nat.succ_pos k)).le
        exact Finset.single_le_sum hnonneg h1mem
      change ∑ m ∈ Finset.range (n + 1), t x₂ m + δ ≤ ∑ m ∈ Finset.range (n + 1), t x₁ m
      linarith
    have hlog_le :
        Real.log (Gamma (2 * x₂) ^ 2 / (Gamma x₂ * Gamma (3 * x₂))) + δ ≤
          Real.log (Gamma (2 * x₁) ^ 2 / (Gamma x₁ * Gamma (3 * x₁))) :=
      le_of_tendsto_of_tendsto ((hL_tend x₂ hx₂).add_const δ) (hL_tend x₁ hx₁) hL_le
    have hlog_lt :
        Real.log (Gamma (2 * x₂) ^ 2 / (Gamma x₂ * Gamma (3 * x₂))) <
          Real.log (Gamma (2 * x₁) ^ 2 / (Gamma x₁ * Gamma (3 * x₁))) := by linarith
    have hrat_lt :
        Gamma (2 * x₂) ^ 2 / (Gamma x₂ * Gamma (3 * x₂)) <
          Gamma (2 * x₁) ^ 2 / (Gamma x₁ * Gamma (3 * x₁)) := by
      have hp_l : 0 < Gamma (2 * x₂) ^ 2 / (Gamma x₂ * Gamma (3 * x₂)) :=
        div_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
          (mul_pos (Real.Gamma_pos_of_pos hx₂) (Real.Gamma_pos_of_pos (by linarith)))
      have hp_r : 0 < Gamma (2 * x₁) ^ 2 / (Gamma x₁ * Gamma (3 * x₁)) :=
        div_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
          (mul_pos (Real.Gamma_pos_of_pos hx₁) (Real.Gamma_pos_of_pos (by linarith)))
      exact (Real.log_lt_log_iff hp_l hp_r).mp hlog_lt
    unfold rho
    have e1 : 2 / p₁ = 2 * x₂ := by dsimp [x₂]; ring
    have e2 : 1 / p₁ = x₂ := rfl
    have e3 : 3 / p₁ = 3 * x₂ := by dsimp [x₂]; ring
    have e4 : 2 / p₂ = 2 * x₁ := by dsimp [x₁]; ring
    have e5 : 1 / p₂ = x₁ := rfl
    have e6 : 3 / p₂ = 3 * x₁ := by dsimp [x₁]; ring
    rw [e1, e2, e3, e4, e5, e6]
    have hmul := mul_lt_mul_of_pos_left hrat_lt (by norm_num : (0 : ℝ) < 4)
    have h4a : 4 * (Gamma (2 * x₂) ^ 2 / (Gamma x₂ * Gamma (3 * x₂))) =
        4 * Gamma (2 * x₂) ^ 2 / (Gamma x₂ * Gamma (3 * x₂)) := by ring
    have h4b : 4 * (Gamma (2 * x₁) ^ 2 / (Gamma x₁ * Gamma (3 * x₁))) =
        4 * Gamma (2 * x₁) ^ 2 / (Gamma x₁ * Gamma (3 * x₁)) := by ring
    linarith

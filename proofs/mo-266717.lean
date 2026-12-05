import OMAStatements.S_mo_266717
import Mathlib

namespace OMA.P_mo_266717

noncomputable section

open OMA.S_mo_266717 Filter Topology

private def f₀ (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0 + min (p 0) 0, p 1 + min (min (p 0) 0 + p 1) 0]

private def g₀ (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![q 0 - min (q 0) 0 / 2, q 1 - min (min (q 0) 0 / 2 + q 1) 0 / 2]

private def mkCLM (a b c d : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ![a * p 0 + b * p 1, c * p 0 + d * p 1]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by
        ext i; fin_cases i <;> simp <;> ring }

private lemma mkCLM_apply (a b c d : ℝ) (p : Fin 2 → ℝ) :
    mkCLM a b c d p = ![a * p 0 + b * p 1, c * p 0 + d * p 1] := rfl

private lemma mkCLM_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    mkCLM a₁ b₁ c₁ d₁ * mkCLM a₂ b₂ c₂ d₂ =
      mkCLM (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
            (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext p i
  fin_cases i <;> simp [mkCLM_apply] <;> ring

private lemma mkCLM_id : mkCLM 1 0 0 1 = 1 := by
  ext p i
  fin_cases i <;> simp [mkCLM_apply]

private lemma f₀_zero : f₀ 0 = 0 := by
  ext i; fin_cases i <;> simp [f₀]

private lemma g₀_leftInverse : Function.LeftInverse g₀ f₀ := by
  intro p
  ext i
  fin_cases i
  · change p 0 + min (p 0) 0 - min (p 0 + min (p 0) 0) 0 / 2 = p 0
    rcases le_total (p 0) 0 with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  · change p 1 + min (min (p 0) 0 + p 1) 0 -
        min (min (p 0 + min (p 0) 0) 0 / 2 + (p 1 + min (min (p 0) 0 + p 1) 0)) 0 / 2 = p 1
    rcases le_total (p 0) 0 with h0 | h0
    · rw [min_eq_left h0, min_eq_left (by linarith : p 0 + p 0 ≤ 0)]
      rcases le_total (p 0 + p 1) 0 with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, min_eq_right (by linarith)]; ring
    · rw [min_eq_right h0, min_eq_right (by linarith : 0 ≤ p 0 + 0)]
      rcases le_total (p 1) 0 with h1 | h1
      · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring

private lemma g₀_rightInverse : Function.RightInverse g₀ f₀ := by
  intro q
  ext i
  fin_cases i
  · change q 0 - min (q 0) 0 / 2 + min (q 0 - min (q 0) 0 / 2) 0 = q 0
    rcases le_total (q 0) 0 with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  · change q 1 - min (min (q 0) 0 / 2 + q 1) 0 / 2 +
        min (min (q 0 - min (q 0) 0 / 2) 0 + (q 1 - min (min (q 0) 0 / 2 + q 1) 0 / 2)) 0 = q 1
    rcases le_total (q 0) 0 with h0 | h0
    · rw [min_eq_left h0, min_eq_left (by linarith : q 0 - q 0 / 2 ≤ 0)]
      rcases le_total (q 0 / 2 + q 1) 0 with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, min_eq_right (by linarith)]; ring
    · rw [min_eq_right h0, min_eq_right (by linarith : 0 ≤ q 0 - 0 / 2)]
      rcases le_total (q 1) 0 with h1 | h1
      · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring

private lemma abs_min_zero_sub (a b : ℝ) : |min a 0 - min b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, sub_zero, abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg, abs_of_nonpos hb,
        abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma lipschitz_f₀ : LipschitzWith 3 f₀ := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  have hnn : 0 ≤ ‖p - q‖ := norm_nonneg _
  have h0 : |p 0 - q 0| ≤ ‖p - q‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) 0
  have h1 : |p 1 - q 1| ≤ ‖p - q‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) 1
  intro i
  fin_cases i
  · change |p 0 + min (p 0) 0 - (q 0 + min (q 0) 0)| ≤ 3 * ‖p - q‖
    have ha : |p 0 + min (p 0) 0 - (q 0 + min (q 0) 0)|
        ≤ |p 0 - q 0| + |min (p 0) 0 - min (q 0) 0| := by
      rw [show p 0 + min (p 0) 0 - (q 0 + min (q 0) 0) =
        (p 0 - q 0) + (min (p 0) 0 - min (q 0) 0) by ring]
      exact abs_add_le _ _
    linarith [abs_min_zero_sub (p 0) (q 0)]
  · change |p 1 + min (min (p 0) 0 + p 1) 0 - (q 1 + min (min (q 0) 0 + q 1) 0)| ≤ 3 * ‖p - q‖
    have ha : |p 1 + min (min (p 0) 0 + p 1) 0 - (q 1 + min (min (q 0) 0 + q 1) 0)|
        ≤ |p 1 - q 1| + |min (min (p 0) 0 + p 1) 0 - min (min (q 0) 0 + q 1) 0| := by
      rw [show p 1 + min (min (p 0) 0 + p 1) 0 - (q 1 + min (min (q 0) 0 + q 1) 0) =
        (p 1 - q 1) + (min (min (p 0) 0 + p 1) 0 - min (min (q 0) 0 + q 1) 0) by ring]
      exact abs_add_le _ _
    have hb : |min (min (p 0) 0 + p 1) 0 - min (min (q 0) 0 + q 1) 0|
        ≤ |(min (p 0) 0 + p 1) - (min (q 0) 0 + q 1)| :=
      abs_min_zero_sub _ _
    have hc : |(min (p 0) 0 + p 1) - (min (q 0) 0 + q 1)|
        ≤ |min (p 0) 0 - min (q 0) 0| + |p 1 - q 1| := by
      rw [show (min (p 0) 0 + p 1) - (min (q 0) 0 + q 1) =
        (min (p 0) 0 - min (q 0) 0) + (p 1 - q 1) by ring]
      exact abs_add_le _ _
    linarith [abs_min_zero_sub (p 0) (q 0)]

private lemma lipschitz_g₀ : LipschitzWith 3 g₀ := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  have hnn : 0 ≤ ‖p - q‖ := norm_nonneg _
  have h0 : |p 0 - q 0| ≤ ‖p - q‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) 0
  have h1 : |p 1 - q 1| ≤ ‖p - q‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (p - q) 1
  intro i
  fin_cases i
  · change |p 0 - min (p 0) 0 / 2 - (q 0 - min (q 0) 0 / 2)| ≤ 3 * ‖p - q‖
    have ha : |p 0 - min (p 0) 0 / 2 - (q 0 - min (q 0) 0 / 2)|
        ≤ |p 0 - q 0| + |(min (q 0) 0 - min (p 0) 0) / 2| := by
      rw [show p 0 - min (p 0) 0 / 2 - (q 0 - min (q 0) 0 / 2) =
        (p 0 - q 0) + (min (q 0) 0 - min (p 0) 0) / 2 by ring]
      exact abs_add_le _ _
    have hdiv : |(min (q 0) 0 - min (p 0) 0) / 2| = |min (p 0) 0 - min (q 0) 0| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    linarith [abs_min_zero_sub (p 0) (q 0)]
  · change |p 1 - min (min (p 0) 0 / 2 + p 1) 0 / 2 -
        (q 1 - min (min (q 0) 0 / 2 + q 1) 0 / 2)| ≤ 3 * ‖p - q‖
    have ha : |p 1 - min (min (p 0) 0 / 2 + p 1) 0 / 2 -
          (q 1 - min (min (q 0) 0 / 2 + q 1) 0 / 2)|
        ≤ |p 1 - q 1| + |(min (min (q 0) 0 / 2 + q 1) 0 -
            min (min (p 0) 0 / 2 + p 1) 0) / 2| := by
      rw [show p 1 - min (min (p 0) 0 / 2 + p 1) 0 / 2 -
          (q 1 - min (min (q 0) 0 / 2 + q 1) 0 / 2) =
        (p 1 - q 1) + (min (min (q 0) 0 / 2 + q 1) 0 -
          min (min (p 0) 0 / 2 + p 1) 0) / 2 by ring]
      exact abs_add_le _ _
    have hdiv : |(min (min (q 0) 0 / 2 + q 1) 0 - min (min (p 0) 0 / 2 + p 1) 0) / 2|
        = |min (min (p 0) 0 / 2 + p 1) 0 - min (min (q 0) 0 / 2 + q 1) 0| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    have hb : |min (min (p 0) 0 / 2 + p 1) 0 - min (min (q 0) 0 / 2 + q 1) 0|
        ≤ |(min (p 0) 0 / 2 + p 1) - (min (q 0) 0 / 2 + q 1)| :=
      abs_min_zero_sub _ _
    have hc : |(min (p 0) 0 / 2 + p 1) - (min (q 0) 0 / 2 + q 1)|
        ≤ |(min (p 0) 0 - min (q 0) 0) / 2| + |p 1 - q 1| := by
      rw [show (min (p 0) 0 / 2 + p 1) - (min (q 0) 0 / 2 + q 1) =
        (min (p 0) 0 - min (q 0) 0) / 2 + (p 1 - q 1) by ring]
      exact abs_add_le _ _
    have hd : |(min (p 0) 0 - min (q 0) 0) / 2| = |min (p 0) 0 - min (q 0) 0| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_min_zero_sub (p 0) (q 0)]

private lemma not_differentiableAt_kink (a b c : ℝ) (hb : b ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => c + a * t + b * min t 0) 0 := by
  intro h
  have hL := h.hasDerivAt
  have hpos : HasDerivWithinAt (fun t : ℝ => c + a * t + b * min t 0) a (Set.Ioi 0) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => c + a * t) a (Set.Ioi 0) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add c
      simpa using this.hasDerivWithinAt
    refine h1.congr (fun t ht => ?_) (by simp)
    rw [min_eq_right (le_of_lt ht)]; ring
  have hneg : HasDerivWithinAt (fun t : ℝ => c + a * t + b * min t 0) (a + b) (Set.Iio 0) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => c + (a + b) * t) (a + b) (Set.Iio 0) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (a + b)).const_add c
      simpa using this.hasDerivWithinAt
    refine h1.congr (fun t ht => ?_) (by simp)
    rw [min_eq_left (le_of_lt ht)]; ring
  have e1 : a = deriv (fun t : ℝ => c + a * t + b * min t 0) 0 :=
    (hpos.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have e2 : a + b = deriv (fun t : ℝ => c + a * t + b * min t 0) 0 :=
    (hneg.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
      (hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0))
  exact hb (by linarith)

private def M₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM 1 0 0 1
private def M₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM 2 0 0 1
private def M₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM 2 0 1 2
private def M₃ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM 1 0 0 2

private def N₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM 1 0 0 1
private def N₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM (1/2) 0 0 1
private def N₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM (1/2) 0 (-1/4) (1/2)
private def N₃ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := mkCLM 1 0 0 (1/2)

private lemma hasFDerivAt_f₀_M₀ {p : Fin 2 → ℝ} (h0 : 0 < p 0) (h1 : 0 < p 1) :
    HasFDerivAt f₀ M₀ p := by
  have hev : f₀ =ᶠ[nhds p] M₀ := by
    have hU : IsOpen {q : Fin 2 → ℝ | 0 < q 0 ∧ 0 < q 1} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with q ⟨hq0, hq1⟩
    ext i; fin_cases i
    · simp [f₀, M₀, mkCLM_apply, min_eq_right (le_of_lt hq0)]
    · simp [f₀, M₀, mkCLM_apply, min_eq_right (le_of_lt hq0), min_eq_right (le_of_lt hq1)]
  exact M₀.hasFDerivAt.congr_of_eventuallyEq hev

private lemma hasFDerivAt_f₀_M₁ {p : Fin 2 → ℝ} (h0 : p 0 < 0) (h1 : 0 < p 0 + p 1) :
    HasFDerivAt f₀ M₁ p := by
  have hev : f₀ =ᶠ[nhds p] M₁ := by
    have hU : IsOpen {q : Fin 2 → ℝ | q 0 < 0 ∧ 0 < q 0 + q 1} :=
      (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 1)))
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with q ⟨hq0, hq1⟩
    ext i; fin_cases i
    · simp [f₀, M₁, mkCLM_apply, min_eq_left (le_of_lt hq0)]; ring
    · simp [f₀, M₁, mkCLM_apply, min_eq_left (le_of_lt hq0), min_eq_right (le_of_lt hq1)]
  exact M₁.hasFDerivAt.congr_of_eventuallyEq hev

private lemma hasFDerivAt_f₀_M₂ {p : Fin 2 → ℝ} (h0 : p 0 < 0) (h1 : p 0 + p 1 < 0) :
    HasFDerivAt f₀ M₂ p := by
  have hev : f₀ =ᶠ[nhds p] M₂ := by
    have hU : IsOpen {q : Fin 2 → ℝ | q 0 < 0 ∧ q 0 + q 1 < 0} :=
      (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const)
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with q ⟨hq0, hq1⟩
    ext i; fin_cases i
    · simp [f₀, M₂, mkCLM_apply, min_eq_left (le_of_lt hq0)]; ring
    · simp [f₀, M₂, mkCLM_apply, min_eq_left (le_of_lt hq0), min_eq_left (le_of_lt hq1)]; ring
  exact M₂.hasFDerivAt.congr_of_eventuallyEq hev

private lemma hasFDerivAt_f₀_M₃ {p : Fin 2 → ℝ} (h0 : 0 < p 0) (h1 : p 1 < 0) :
    HasFDerivAt f₀ M₃ p := by
  have hev : f₀ =ᶠ[nhds p] M₃ := by
    have hU : IsOpen {q : Fin 2 → ℝ | 0 < q 0 ∧ q 1 < 0} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with q ⟨hq0, hq1⟩
    ext i; fin_cases i
    · simp [f₀, M₃, mkCLM_apply, min_eq_right (le_of_lt hq0)]
    · simp [f₀, M₃, mkCLM_apply, min_eq_right (le_of_lt hq0), min_eq_left (le_of_lt hq1)]; ring
  exact M₃.hasFDerivAt.congr_of_eventuallyEq hev

private lemma diff_slice {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p : Fin 2 → ℝ}
    (hF : DifferentiableAt ℝ F p) (j k : Fin 2) :
    DifferentiableAt ℝ (fun t : ℝ => F (p + t • Pi.single j 1) k) 0 := by
  have hpath : DifferentiableAt ℝ (fun t : ℝ => p + t • Pi.single j (1 : ℝ)) 0 :=
    (differentiableAt_const p).add (differentiableAt_id.smul_const _)
  have h1 : DifferentiableAt ℝ (F ∘ fun t : ℝ => p + t • Pi.single j (1 : ℝ)) 0 :=
    (by simpa using hF : DifferentiableAt ℝ F (p + (0 : ℝ) • Pi.single j (1 : ℝ))).comp 0 hpath
  exact (ContinuousLinearMap.proj (R := ℝ) k).differentiableAt.comp 0 h1

private lemma fderiv_f₀_mem {p : Fin 2 → ℝ} (hp : DifferentiableAt ℝ f₀ p) :
    fderiv ℝ f₀ p ∈ ({M₀, M₁, M₂, M₃} : Set _) := by
  rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
  · rcases lt_trichotomy (p 0 + p 1) 0 with h1 | h1 | h1
    · simp [(hasFDerivAt_f₀_M₂ h0 h1).fderiv]
    · exfalso
      have hcomp := diff_slice hp 1 1
      have heq : (fun t : ℝ => f₀ (p + t • Pi.single 1 1) 1) =
          (fun t : ℝ => p 1 + 1 * t + 1 * min t 0) := by
        ext t
        simp [f₀, min_eq_left (le_of_lt h0), show p 0 + (p 1 + t) = t by linarith]
      rw [heq] at hcomp
      exact not_differentiableAt_kink 1 1 (p 1) one_ne_zero hcomp
    · simp [(hasFDerivAt_f₀_M₁ h0 h1).fderiv]
  · exfalso
    have hcomp := diff_slice hp 0 0
    have heq : (fun t : ℝ => f₀ (p + t • Pi.single 0 1) 0) =
        (fun t : ℝ => 0 + 1 * t + 1 * min t 0) := by
      ext t; simp [f₀, h0]
    rw [heq] at hcomp
    exact not_differentiableAt_kink 1 1 0 one_ne_zero hcomp
  · rcases lt_trichotomy (p 1) 0 with h1 | h1 | h1
    · simp [(hasFDerivAt_f₀_M₃ h0 h1).fderiv]
    · exfalso
      have hcomp := diff_slice hp 1 1
      have heq : (fun t : ℝ => f₀ (p + t • Pi.single 1 1) 1) =
          (fun t : ℝ => 0 + 1 * t + 1 * min t 0) := by
        ext t; simp [f₀, h1, min_eq_right (le_of_lt h0)]
      rw [heq] at hcomp
      exact not_differentiableAt_kink 1 1 0 one_ne_zero hcomp
    · simp [(hasFDerivAt_f₀_M₀ h0 h1).fderiv]

private lemma hasFDerivAt_g₀_N₀ {q : Fin 2 → ℝ} (h0 : 0 < q 0) (h1 : 0 < q 1) :
    HasFDerivAt g₀ N₀ q := by
  have hev : g₀ =ᶠ[nhds q] N₀ := by
    have hU : IsOpen {r : Fin 2 → ℝ | 0 < r 0 ∧ 0 < r 1} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with r ⟨hr0, hr1⟩
    ext i; fin_cases i
    · simp [g₀, N₀, mkCLM_apply, min_eq_right (le_of_lt hr0)]
    · simp [g₀, N₀, mkCLM_apply, min_eq_right (le_of_lt hr0), min_eq_right (le_of_lt hr1)]
  exact N₀.hasFDerivAt.congr_of_eventuallyEq hev

private lemma hasFDerivAt_g₀_N₁ {q : Fin 2 → ℝ} (h0 : q 0 < 0) (h1 : 0 < q 0 / 2 + q 1) :
    HasFDerivAt g₀ N₁ q := by
  have hev : g₀ =ᶠ[nhds q] N₁ := by
    have hU : IsOpen {r : Fin 2 → ℝ | r 0 < 0 ∧ 0 < r 0 / 2 + r 1} :=
      (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt continuous_const (((continuous_apply 0).div_const 2).add (continuous_apply 1)))
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with r ⟨hr0, hr1⟩
    ext i; fin_cases i
    · simp [g₀, N₁, mkCLM_apply, min_eq_left (le_of_lt hr0)]; ring
    · simp [g₀, N₁, mkCLM_apply, min_eq_left (le_of_lt hr0), min_eq_right (le_of_lt hr1)]
  exact N₁.hasFDerivAt.congr_of_eventuallyEq hev

private lemma hasFDerivAt_g₀_N₂ {q : Fin 2 → ℝ} (h0 : q 0 < 0) (h1 : q 0 / 2 + q 1 < 0) :
    HasFDerivAt g₀ N₂ q := by
  have hev : g₀ =ᶠ[nhds q] N₂ := by
    have hU : IsOpen {r : Fin 2 → ℝ | r 0 < 0 ∧ r 0 / 2 + r 1 < 0} :=
      (isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt (((continuous_apply 0).div_const 2).add (continuous_apply 1)) continuous_const)
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with r ⟨hr0, hr1⟩
    ext i; fin_cases i
    · simp [g₀, N₂, mkCLM_apply, min_eq_left (le_of_lt hr0)]; ring
    · simp [g₀, N₂, mkCLM_apply, min_eq_left (le_of_lt hr0), min_eq_left (le_of_lt hr1)]; ring
  exact N₂.hasFDerivAt.congr_of_eventuallyEq hev

private lemma hasFDerivAt_g₀_N₃ {q : Fin 2 → ℝ} (h0 : 0 < q 0) (h1 : q 1 < 0) :
    HasFDerivAt g₀ N₃ q := by
  have hev : g₀ =ᶠ[nhds q] N₃ := by
    have hU : IsOpen {r : Fin 2 → ℝ | 0 < r 0 ∧ r 1 < 0} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with r ⟨hr0, hr1⟩
    ext i; fin_cases i
    · simp [g₀, N₃, mkCLM_apply, min_eq_right (le_of_lt hr0)]
    · simp [g₀, N₃, mkCLM_apply, min_eq_right (le_of_lt hr0), min_eq_left (le_of_lt hr1)]; ring
  exact N₃.hasFDerivAt.congr_of_eventuallyEq hev

private lemma fderiv_g₀_mem {q : Fin 2 → ℝ} (hq : DifferentiableAt ℝ g₀ q) :
    fderiv ℝ g₀ q ∈ ({N₀, N₁, N₂, N₃} : Set _) := by
  rcases lt_trichotomy (q 0) 0 with h0 | h0 | h0
  · rcases lt_trichotomy (q 0 / 2 + q 1) 0 with h1 | h1 | h1
    · simp [(hasFDerivAt_g₀_N₂ h0 h1).fderiv]
    · exfalso
      have hcomp := diff_slice hq 1 1
      have heq : (fun t : ℝ => g₀ (q + t • Pi.single 1 1) 1) =
          (fun t : ℝ => q 1 + 1 * t + (-1 / 2) * min t 0) := by
        ext t
        simp [g₀, min_eq_left (le_of_lt h0), show q 0 / 2 + (q 1 + t) = t by linarith]
        ring
      rw [heq] at hcomp
      exact not_differentiableAt_kink 1 (-1 / 2) (q 1) (by norm_num) hcomp
    · simp [(hasFDerivAt_g₀_N₁ h0 h1).fderiv]
  · exfalso
    have hcomp := diff_slice hq 0 0
    have heq : (fun t : ℝ => g₀ (q + t • Pi.single 0 1) 0) =
        (fun t : ℝ => 0 + 1 * t + (-1 / 2) * min t 0) := by
      ext t; simp [g₀, h0]; ring
    rw [heq] at hcomp
    exact not_differentiableAt_kink 1 (-1 / 2) 0 (by norm_num) hcomp
  · rcases lt_trichotomy (q 1) 0 with h1 | h1 | h1
    · simp [(hasFDerivAt_g₀_N₃ h0 h1).fderiv]
    · exfalso
      have hcomp := diff_slice hq 1 1
      have heq : (fun t : ℝ => g₀ (q + t • Pi.single 1 1) 1) =
          (fun t : ℝ => 0 + 1 * t + (-1 / 2) * min t 0) := by
        ext t
        simp [g₀, h1, min_eq_right (le_of_lt h0)]
        ring
      rw [heq] at hcomp
      exact not_differentiableAt_kink 1 (-1 / 2) 0 (by norm_num) hcomp
    · simp [(hasFDerivAt_g₀_N₀ h0 h1).fderiv]

private lemma clarke_f₀_isUnit : ∀ M ∈ clarkeJacobian f₀ 0, IsUnit M := by
  let S : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    {M | M (Pi.single 1 1) 0 = 0 ∧ 1 ≤ M (Pi.single 0 1) 0 ∧ 1 ≤ M (Pi.single 1 1) 1}
  have hS_closed : IsClosed S := by
    have c1 : Continuous (fun M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => M (Pi.single 1 1) 0) :=
      (continuous_apply 0).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single 1 1)).continuous
    have c2 : Continuous (fun M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => M (Pi.single 0 1) 0) :=
      (continuous_apply 0).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single 0 1)).continuous
    have c3 : Continuous (fun M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => M (Pi.single 1 1) 1) :=
      (continuous_apply 1).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single 1 1)).continuous
    exact (isClosed_eq c1 continuous_const).inter
      ((isClosed_le continuous_const c2).inter (isClosed_le continuous_const c3))
  have hS_conv : Convex ℝ S := by
    intro A hA B hB a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp [hA.1, hB.1]
    · simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hA.2.1, hB.2.1]
    · simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hA.2.2, hB.2.2]
  have hsub : clarkeJacobian f₀ 0 ⊆ S := by
    apply convexHull_min _ hS_conv
    rintro L ⟨u, -, hdiff, htend⟩
    refine hS_closed.mem_of_tendsto htend (Eventually.of_forall fun i => ?_)
    have hmem := fderiv_f₀_mem (hdiff i)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h <;> rw [h] <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [M₀, M₁, M₂, M₃, mkCLM_apply]
  intro M hM
  obtain ⟨hb, ha, hd⟩ := hsub hM
  set a := M (Pi.single 0 1) 0
  set c := M (Pi.single 0 1) 1
  set d := M (Pi.single 1 1) 1
  have hM_eq : M = mkCLM a 0 c d := by
    ext p i
    have hp : p = p 0 • Pi.single 0 1 + p 1 • Pi.single 1 1 := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hp]
    fin_cases i
    · simp [map_add, map_smul, mkCLM_apply, a, hb]; ring
    · simp [map_add, map_smul, mkCLM_apply, c, d]; ring
  have ha0 : a ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  refine ⟨⟨M, mkCLM (1 / a) 0 (-c / (a * d)) (1 / d), ?_, ?_⟩, rfl⟩
  · rw [hM_eq, mkCLM_mul, ← mkCLM_id]
    congr 1 <;> field_simp <;> ring
  · rw [hM_eq, mkCLM_mul, ← mkCLM_id]
    congr 1 <;> field_simp <;> ring

private def phi (N : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : ℝ :=
  N (Pi.single 1 1) 1 - 2 * N (Pi.single 0 1) 1

private lemma clarke_g₀_phi_le : ∀ N ∈ clarkeJacobian g₀ 0, phi N ≤ 1 := by
  let T : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := {N | phi N ≤ 1}
  have hT_closed : IsClosed T := by
    have c1 : Continuous (fun N : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => N (Pi.single 1 1) 1) :=
      (continuous_apply 1).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single 1 1)).continuous
    have c2 : Continuous (fun N : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => N (Pi.single 0 1) 1) :=
      (continuous_apply 1).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single 0 1)).continuous
    exact isClosed_le (c1.sub (continuous_const.mul c2)) continuous_const
  have hT_conv : Convex ℝ T := by
    intro A hA B hB a b ha hb hab
    change phi A ≤ 1 at hA
    change phi B ≤ 1 at hB
    show phi (a • A + b • B) ≤ 1
    have hlin : phi (a • A + b • B) = a * phi A + b * phi B := by
      simp [phi]; ring
    rw [hlin]
    nlinarith
  have hsub : clarkeJacobian g₀ 0 ⊆ T := by
    apply convexHull_min _ hT_conv
    rintro L ⟨u, -, hdiff, htend⟩
    refine hT_closed.mem_of_tendsto htend (Eventually.of_forall fun i => ?_)
    have hmem := fderiv_g₀_mem (hdiff i)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h <;> rw [h] <;>
      show phi _ ≤ 1 <;>
      simp [phi, N₀, N₁, N₂, N₃, mkCLM_apply] <;> norm_num
  exact fun N hN => hsub hN

private lemma M₀_mem_clarke : M₀ ∈ clarkeJacobian f₀ 0 := by
  apply subset_convexHull ℝ
  refine ⟨fun i => ![1 / (i + 1 : ℝ), 1 / (i + 1 : ℝ)], ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro j
    have h : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    fin_cases j
    · exact h
    · exact h
  · intro i
    have hpos : (0 : ℝ) < 1 / (i + 1 : ℝ) := by positivity
    exact (hasFDerivAt_f₀_M₀ (by simpa using hpos) (by simpa using hpos)).differentiableAt
  · refine tendsto_const_nhds.congr fun i => ?_
    have hpos : (0 : ℝ) < 1 / (i + 1 : ℝ) := by positivity
    exact (hasFDerivAt_f₀_M₀ (by simpa using hpos) (by simpa using hpos)).fderiv.symm

private lemma M₂_mem_clarke : M₂ ∈ clarkeJacobian f₀ 0 := by
  apply subset_convexHull ℝ
  refine ⟨fun i => ![-1 / (i + 1 : ℝ), -1 / (i + 1 : ℝ)], ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro j
    have h : Tendsto (fun i : ℕ => -1 / ((i : ℝ) + 1)) atTop (nhds 0) := by
      simpa [neg_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    fin_cases j
    · exact h
    · exact h
  · intro i
    have hneg : -1 / (i + 1 : ℝ) < 0 := by
      rw [neg_div]; exact neg_lt_zero.mpr (by positivity)
    have hsum : -1 / (i + 1 : ℝ) + -1 / (i + 1 : ℝ) < 0 := by linarith
    exact (hasFDerivAt_f₀_M₂ hneg hsum).differentiableAt
  · refine tendsto_const_nhds.congr fun i => ?_
    have hneg : -1 / (i + 1 : ℝ) < 0 := by
      rw [neg_div]; exact neg_lt_zero.mpr (by positivity)
    have hsum : -1 / (i + 1 : ℝ) + -1 / (i + 1 : ℝ) < 0 := by linarith
    exact (hasFDerivAt_f₀_M₂ hneg hsum).fderiv.symm

end

end OMA.P_mo_266717

theorem OMA.solution : type_of% @OMA.S_mo_266717.main := by
  open OMA.S_mo_266717 OMA.P_mo_266717 in
  intro hall
  have heq := hall 2 f₀ g₀ 0 ⟨3, lipschitz_f₀⟩ ⟨3, lipschitz_g₀⟩
    g₀_leftInverse g₀_rightInverse clarke_f₀_isUnit
  rw [f₀_zero] at heq
  have hM_mid : (1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M₂ ∈ clarkeJacobian f₀ 0 :=
    convex_convexHull ℝ _ M₀_mem_clarke M₂_mem_clarke (by norm_num) (by norm_num) (by norm_num)
  have hM_eq : (1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M₂ = mkCLM (3 / 2) 0 (1 / 2) (3 / 2) := by
    ext p i; fin_cases i <;> simp [M₀, M₂, mkCLM_apply] <;> ring
  let N_mid := mkCLM (2 / 3) 0 (-2 / 9) (2 / 3)
  have hN_mem : N_mid ∈ convexHull ℝ
      {N | ∃ M ∈ clarkeJacobian f₀ 0, M * N = 1 ∧ N * M = 1} := by
    apply subset_convexHull ℝ
    refine ⟨(1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M₂, hM_mid, ?_, ?_⟩
    · rw [hM_eq, mkCLM_mul, ← mkCLM_id]; congr 1 <;> norm_num
    · rw [hM_eq, mkCLM_mul, ← mkCLM_id]; congr 1 <;> norm_num
  rw [← heq] at hN_mem
  have hle : phi N_mid ≤ 1 := clarke_g₀_phi_le N_mid hN_mem
  have hgt : (1 : ℝ) < phi N_mid := by
    simp [phi, N_mid, mkCLM_apply]
    norm_num
  linarith

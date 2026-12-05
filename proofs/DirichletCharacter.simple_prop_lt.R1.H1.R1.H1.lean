import OMAReductions.R_DirichletCharacter_simple_prop_lt_R1_H1_R1
import Mathlib.Analysis.Calculus.Deriv.Star

/-! An off-line zero of a primitive Dirichlet L-function has a reflected zero
of positive order at the same height. -/

-- Credit: @DTitovAI

open Complex DirichletCharacter Filter Set ZetaZeros
open scoped ComplexConjugate Topology

private theorem analyticLFunctionAwayFromOne {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) : AnalyticOnNhd ℂ (LFunction χ) ({1} : Set ℂ)ᶜ :=
  DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt)
    isOpen_compl_singleton

private theorem conjugateLFunction {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : s ≠ 1) :
    conj (LFunction χ (conj s)) = LFunction χ⁻¹ s := by
  have han : AnalyticOnNhd ℂ (fun z ↦ conj (LFunction χ (conj z))) ({1} : Set ℂ)ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr <|
        differentiableAt_LFunction χ (conj z)
          (Or.inl ((map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hz))).differentiableWithinAt)
      isOpen_compl_singleton
  have hseries (z : ℂ) (hz : 1 < z.re) :
      conj (LFunction χ (conj z)) = LFunction χ⁻¹ z := by
    rw [LFunction_eq_LSeries χ (by simpa only [conj_re] using hz),
      LFunction_eq_LSeries χ⁻¹ hz]
    simp only [LSeries, conj_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, if_neg hn, map_div₀]
      have hχ : conj (χ (n : ZMod M)) = χ⁻¹ (n : ZMod M) := MulChar.star_apply' χ _
      rw [hχ, ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
  have heq : EqOn (fun z ↦ conj (LFunction χ (conj z))) (LFunction χ⁻¹) ({1} : Set ℂ)ᶜ :=
    han.eqOn_of_preconnected_of_eventuallyEq (analyticLFunctionAwayFromOne χ⁻¹)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (by norm_num : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ)
      (eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) hseries)
  exact heq hs

private theorem reflectedLFunctionZero {M : ℕ} [NeZero M]
    {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) {z : ℂ}
    (hpos : 0 < z.re) (hlt : z.re < 1) (hz : LFunction χ z = 0) :
    LFunction χ (1 - conj z) = 0 := by
  have hc : (conj z).re = z.re := conj_re z
  have hc0 : conj z ≠ 0 := by
    intro h
    rw [h, zero_re] at hc
    linarith
  have hc1 : conj z ≠ 1 := by
    intro h
    rw [h, one_re] at hc
    linarith
  have hw0 : 1 - conj z ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hzero : LFunction χ⁻¹ (conj z) = 0 := by
    simpa [hz] using (conjugateLFunction χ hc1).symm
  have hgamma : gammaFactor χ⁻¹ (conj z) ≠ 0 := by
    rcases (χ⁻¹).even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Gammaℝ_ne_zero_of_re_pos (by simpa only [hc] using hpos)
    · rw [ho.gammaFactor_def]
      apply Gammaℝ_ne_zero_of_re_pos
      rw [add_re, hc, one_re]
      linarith
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hc0)] at hzero
  have hcompleted : completedLFunction χ⁻¹ (conj z) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right hgamma
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hw0),
    hχ.completedLFunction_one_sub, hcompleted, mul_zero, zero_div]

private theorem positiveLFunctionOrder {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {w : ℂ} (hw : w ≠ 1)
    (hz : LFunction χ w = 0) : 0 < analyticOrderNatAt (LFunction χ) w := by
  have han := analyticLFunctionAwayFromOne χ
  have hfinite : analyticOrderAt (LFunction χ) w ≠ ⊤ := by
    intro ht
    have heq : EqOn (LFunction χ) (fun _ ↦ 0) ({1} : Set ℂ)ᶜ :=
      han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
        hw (analyticOrderAt_eq_top.mp ht)
    exact LFunction_ne_zero_of_one_le_re χ (s := (2 : ℂ)) (Or.inr (by norm_num)) (by norm_num)
      (heq (by norm_num : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ))
  apply Nat.pos_of_ne_zero
  intro hzero
  have hne := (han w hw).analyticOrderAt_ne_zero.mpr hz
  apply hne
  rw [← Nat.cast_analyticOrderNatAt hfinite, hzero, Nat.cast_zero]

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1.H1 := by
  intro M _ χ hχ T hT Z hZ
  dsimp only
  intro z hz hoff _hsimple
  have hzmem : z ∈ nontrivialZeros (LFunction χ) T (2 * T) := by
    rw [← hZ]
    exact hz
  obtain ⟨hz0, hpos, hlt, him_lo, him_hi⟩ := hzmem
  let w : ℂ := 1 - conj z
  have hwr : w.re = 1 - z.re := by simp [w, sub_re]
  have hwi : w.im = z.im := by simp [w, sub_im]
  have hw0 : LFunction χ w = 0 := reflectedLFunctionZero hχ hpos hlt hz0
  have hwne : w ≠ z := by
    intro h
    apply hoff
    rw [h] at hwr
    linarith
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, one_re] at hwr
    linarith
  refine ⟨w, ?_, hwne, hwi, positiveLFunctionOrder χ hw1 hw0⟩
  change w ∈ (Z : Set ℂ)
  rw [hZ]
  exact ⟨hw0, by rw [hwr]; linarith, by rw [hwr]; linarith,
    by simpa only [hwi] using him_lo, by simpa only [hwi] using him_hi⟩

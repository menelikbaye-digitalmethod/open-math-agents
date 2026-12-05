import OMAStatements.S_mo_408139
import Mathlib

open MeasureTheory Set OMA.S_mo_408139

theorem OMA.solution : type_of% @OMA.S_mo_408139.main := by
  intro H _ _ _ J h
  obtain ⟨A,hA⟩ := h
  let b := ‖A‖ + 1
  have hb : 1 ≤ b := by dsimp [b]; linarith [norm_nonneg A]
  let s := Ioc b (b+1)
  have hs : MeasurableSet s := measurableSet_Ioc
  have hv : volume s ≠ ⊤ := by simp [s, Real.volume_Ioc]
  let f : Packets := indicatorConstLp 2 hs hv (1 : ℂ)
  have hf : ∀ᵐ p : ℝ, f p = s.indicator (fun _ => (1:ℂ)) p := indicatorConstLp_coeFn
  have hf1 : ‖f‖ = 1 := by simp [f, norm_indicatorConstLp, Measure.real, s, Real.volume_Ioc]
  have hsupport : ∀ᵐ p : ℝ, b+1 < |p| → f p = 0 := by
    filter_upwards [hf] with p hp
    intro hbig
    have hout : p ∉ s := by
      intro hin
      have hlo : b < p := hin.1
      have hhi : p ≤ b+1 := hin.2
      rw [abs_of_nonneg (by linarith : 0 ≤ p)] at hbig
      linarith
    simp [hp, indicator_of_notMem hout]
  obtain ⟨g,hg,hval⟩ := hA f ⟨b+1, hsupport⟩
  have hle : ‖(b : ℂ) • f‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul (b : ℂ) f, hval, hf] with p hsm hp hfp
    rw [hsm, Pi.smul_apply, smul_eq_mul, hp, norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ b), Complex.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hps : p ∈ s
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hbp : b < p := hps.1
      have h1 : 0 ≤ p * (p-1) := mul_nonneg (by linarith) (by linarith)
      nlinarith [Real.add_one_le_exp (p^2)]
    · simp [hfp, indicator_of_notMem hps]
  rw [norm_smul, Complex.norm_of_nonneg (by linarith : 0 ≤ b), hf1, mul_one] at hle
  have hu := A.le_opNorm (J f)
  rw [hg, J.norm_map, J.norm_map, hf1, mul_one] at hu
  dsimp [b] at hle
  linarith

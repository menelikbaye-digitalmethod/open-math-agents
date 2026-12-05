import OMAStatements.S_mo_72688
import Mathlib
open MeasureTheory Set OMA.S_mo_72688
private lemma boundInt {g : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) {C : ℝ} (h : ∀ u ∈ Icc 0 s, |g u| ≤ C) : |∫ u in (0 : ℝ)..s, g u| ≤ s*C := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hs, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := C) (f := g) (fun u hu => h u ⟨(show 0 < u from (uIoc_of_le hs ▸ hu).1).le, (uIoc_of_le hs ▸ hu).2⟩)
theorem OMA.solution : type_of% @OMA.S_mo_72688.main := by
  intro Ω m P inst X a b k T M hk hT hX f hreg hf hg hM
  obtain ⟨F, _, _, _, law⟩ := hX.law
  have dyn (p : ℝ → ℝ) (hp : ContDiff ℝ 2 p) (hfin : finiteTest P X a b p T) (u : ℝ) (hu : u ∈ Icc 0 T) : mean P X p u = mean P X p 0 + ∫ r in (0 : ℝ)..u, mean P X (gen a b p) r := by
    simpa [mean] using law p hp hfin 0 ⟨le_rfl, hT.le⟩ u hu univ MeasurableSet.univ
  let g := mean P X (gen a b f)
  have hi := (hf T ⟨hT.le, le_rfl⟩).2.2.2
  have he : ∀ u ∈ Icc 0 T, |g u - g 0| ≤ u*M := by
    intro u hu
    dsimp only [g]
    rw [dyn _ hreg hg u hu, add_sub_cancel_left]
    exact boundInt hu.1 (fun v hv => hM v ⟨hv.1, hv.2.trans hu.2⟩)
  have hd : IntervalIntegrable (fun u => g u - g 0) volume 0 T := hi.sub intervalIntegrable_const
  have hlin : IntervalIntegrable (fun u : ℝ => u*M) volume 0 T := (continuous_id.mul continuous_const).intervalIntegrable ..
  have hb : |∫ u in (0 : ℝ)..T, g u - g 0| ≤ M*T^2/2 := by
    calc
      _ ≤ ∫ u in (0 : ℝ)..T, |g u - g 0| := intervalIntegral.abs_integral_le_integral_abs hT.le
      _ ≤ ∫ u in (0 : ℝ)..T, u*M := intervalIntegral.integral_mono_on hT.le hd.norm hlin he
      _ = M*T^2/2 := by rw [intervalIntegral.integral_mul_const, integral_id]; ring
  rw [dyn f (contDiff_id.pow k) hf T ⟨hT.le, le_rfl⟩, add_sub_add_left_eq_sub]
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const] at hb
  simpa [g] using hb

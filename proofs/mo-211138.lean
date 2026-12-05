import OMAStatements.S_mo_211138
import Mathlib
noncomputable section
open OMA.S_mo_211138
private lemma hpos (x : Plane) : 0 < 1 + dot x x := by
  unfold dot
  nlinarith [sq_nonneg x.1, sq_nonneg x.2]
private lemma height_pos (x : Plane) : 0 < height x := Real.sqrt_pos.2 (hpos x)
private lemma height_sq (x : Plane) : height x ^ 2 = 1 + dot x x := Real.sq_sqrt (hpos x).le
private lemma smooth_height : ContDiff ℝ ⊤ height := by
  unfold height dot
  apply ContDiff.sqrt (by fun_prop)
  intro x
  exact (hpos x).ne'
private def fan (p : Ambient) : Ambient := (height p.2 • p.1, p.2)
private def unfan (p : Ambient) : Ambient := ((height p.2)⁻¹ • p.1, p.2)
private lemma fan_diff (a x : Plane) : HasFDerivAt (fun y : Plane => fan (a,y))
    (((fderiv ℝ height x).smulRight a).prod (ContinuousLinearMap.id ℝ Plane)) x := by
  exact ((smooth_height.differentiable (by simp) x).hasFDerivAt.smul_const a).prodMk (hasFDerivAt_id x)
private lemma hd (x v : Plane) : fderiv ℝ height x v = dot x v / height x := by
  have h := (smooth_height.differentiable (by simp) x).hasFDerivAt
  have hh := h.mul h
  have h₁ : HasFDerivAt (fun y : Plane => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun y : Plane => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have hv := HasFDerivAt.const_add 1 ((h₁.mul h₁).add (h₂.mul h₂))
  have he : height * height = fun y => 1 + dot y y := by
    funext y
    simpa [pow_two] using height_sq y
  rw [he] at hh
  have hvv := congrArg (fun L : Plane →L[ℝ] ℝ => L v) (hh.unique hv)
  simp [smul_eq_mul] at hvv
  apply (eq_div_iff (height_pos x).ne').2
  unfold dot
  linarith
private lemma dot_smul (a : Plane) (r s : ℝ) : dot (r • a) (s • a) = r*s*dot a a := by
  simp [dot]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_211138.main := by
  refine ⟨fan, unfan, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((smooth_height.comp contDiff_snd).smul contDiff_fst).prodMk contDiff_snd
  · exact (((smooth_height.comp contDiff_snd).inv (fun p => (height_pos p.2).ne')).smul contDiff_fst).prodMk contDiff_snd
  · rintro ⟨a,x⟩ ⟨ha,-⟩
    change dot a a = 1 at ha
    change -dot (height x • a) (height x • a) + dot x x = -1
    rw [dot_smul, ha, mul_one, ← pow_two, height_sq]
    ring
  · rintro ⟨a,x⟩ hp
    change -dot a a + dot x x = -1 at hp
    refine ⟨?_, Set.mem_univ _⟩
    change dot ((height x)⁻¹ • a) ((height x)⁻¹ • a) = 1
    rw [dot_smul, show dot a a = height x ^ 2 by rw [height_sq]; linarith]
    field_simp [(height_pos x).ne']
  · rintro ⟨a,x⟩ _
    simp [fan, unfan, smul_smul, (height_pos x).ne']
  · rintro ⟨a,x⟩ _
    simp [fan, unfan, smul_smul, (height_pos x).ne']
  · intro a ha x v w
    change dot a a = 1 at ha
    rw [(fan_diff a x).fderiv]
    change -dot (fderiv ℝ height x v • a) (fderiv ℝ height x w • a) + dot v w = hyperbolicMetric x v w
    rw [dot_smul, ha, mul_one]
    rfl
  · intro x v hv
    have hvv : 0 < dot v v := by
      rcases ne_or_eq v.1 0 with h | h
      · unfold dot
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
      · have hh : v.2 ≠ 0 := fun hh => hv (Prod.ext h hh)
        unfold dot
        nlinarith [sq_pos_of_ne_zero hh, sq_nonneg v.1]
    have cs : dot x x * dot v v - dot x v ^ 2 = (x.1 * v.2 - x.2 * v.1)^2 := by unfold dot; ring
    have hp : 0 < height x ^ 2 := pow_pos (height_pos x) 2
    have he : hyperbolicMetric x v v * height x ^ 2 = dot v v * (1 + dot x x) - dot x v ^ 2 := by
      rw [← height_sq]
      unfold hyperbolicMetric
      rw [hd]
      field_simp [(height_pos x).ne']
      <;> ring
    have hh : 0 < hyperbolicMetric x v v * height x ^ 2 := by
      rw [he, mul_add, mul_one, mul_comm (dot v v) (dot x x), add_sub_assoc, cs]
      exact add_pos_of_pos_of_nonneg hvv (sq_nonneg _)
    exact (mul_pos_iff_of_pos_right hp).mp hh

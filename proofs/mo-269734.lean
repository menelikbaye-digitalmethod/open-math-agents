import OMAStatements.S_mo_269734
import Mathlib
open Filter Topology

private theorem radius_sq (u : OMA.S_mo_269734.Plane) : OMA.S_mo_269734.radius u ^ 2 = u.1^2 + u.2^2 := Real.sq_sqrt (by positivity)
private theorem radius_zero (u : OMA.S_mo_269734.Plane) : OMA.S_mo_269734.radius u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hs := radius_sq u
    rw [h] at hs
    apply Prod.ext <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  · rintro rfl
    simp [OMA.S_mo_269734.radius]
private theorem gap_eq (a b c : OMA.S_mo_269734.Plane → ℝ) (r : OMA.S_mo_269734.Plane) :
    OMA.S_mo_269734.upper a b c r - OMA.S_mo_269734.lower a b c r = OMA.S_mo_269734.radius (OMA.S_mo_269734.splitting a b c r) := by
  unfold OMA.S_mo_269734.upper OMA.S_mo_269734.lower
  ring

theorem OMA.solution : type_of% @OMA.S_mo_269734.main := by
  intro a b c
  constructor
  · intro r
    have hs := radius_sq (OMA.S_mo_269734.splitting a b c r)
    change _ = (a r - c r)^2 + (2 * b r)^2 at hs
    refine ⟨?_, ?_, ?_⟩
    · intro E
      rw [Matrix.charpoly_fin_two]
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
      rw [← sub_eq_zero (a := E) (b := OMA.S_mo_269734.upper a b c r), ← sub_eq_zero (a := E) (b := OMA.S_mo_269734.lower a b c r), ← mul_eq_zero]
      unfold OMA.S_mo_269734.upper OMA.S_mo_269734.lower
      constructor <;> intro h <;> nlinarith [hs]
    · rw [gap_eq]; nlinarith
    · rw [← sub_eq_zero, gap_eq, radius_zero]
      simp [OMA.S_mo_269734.splitting, Prod.ext_iff, sub_eq_zero]
  · intro p D hz hd v hv
    constructor
    · have hn : D v ≠ 0 := by simpa using hv
      exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (fun h => hn ((radius_zero _).mp h)))
    · let line := fun t : ℝ => p + t • v
      have hl : HasDerivAt line v 0 := by simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
      have hp : line 0 = p := by simp [line]
      have hd' := hd
      rw [← hp] at hd'
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (hd'.comp_hasDerivAt 0 hl)
      simp only [Function.comp_apply, zero_add, hp, hz, sub_zero, ContinuousLinearEquiv.coe_coe] at h
      have hc : Continuous OMA.S_mo_269734.radius := by
        unfold OMA.S_mo_269734.radius
        fun_prop
      apply (hc.continuousAt.tendsto.comp h).congr'
      filter_upwards with t
      rw [gap_eq]
      change Real.sqrt ((t⁻¹ * _)^2 + (t⁻¹ * _)^2) = Real.sqrt (_^2 + _^2) / |t|
      rw [← Real.sqrt_sq_eq_abs t, ← Real.sqrt_div (by positivity)]
      congr 1
      simp [line, div_eq_mul_inv, mul_pow]; ring

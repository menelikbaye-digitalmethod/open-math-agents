import OMAStatements.S_mo_357311
import Mathlib
open OMA.S_mo_357311 Set

theorem OMA.solution : type_of% @OMA.S_mo_357311.main := by
  intro n hn ⟨C,hC,est⟩ u hu ⟨M,hM⟩
  have bd (t : ℝ) (ht : t ≤ 0) (x : Space n) (T : ℝ) (hT : 0 < T) :
      ‖fderiv ℝ (u t) x‖ ≤ C*M / Real.sqrt T := by
    let a := t-T
    have maps : MapsTo (fun r => a+r) (Icc 0 T) (Iic 0) := by
      intro r hr
      change t-T+r ≤ 0
      linarith [hr.2]
    let v := fun r => u (a+r)
    have hv : Heat (Icc 0 T) v := by
      intro r hr
      refine ⟨(hu _ (maps hr)).1, ?_⟩
      intro y
      have hd : HasDerivAt (fun s : ℝ => a+s) 1 r := by simpa using (hasDerivAt_id r).const_add a
      simpa [v, Function.comp_def] using ((hu _ (maps hr)).2 y).comp r hd.hasDerivWithinAt maps
    have hm (r) (hr : r ∈ Icc 0 T) (y) : |v r y| ≤ M := hM _ (maps hr) y
    simpa [v,a] using est T hT v hv ⟨M,hm⟩ M (hm 0 ⟨le_rfl,hT.le⟩) x
  have hz (t : ℝ) (ht : t ≤ 0) (x : Space n) : fderiv ℝ (u t) x = 0 := by
    apply norm_le_zero_iff.mp
    by_contra! hp
    let d := ‖fderiv ℝ (u t) x‖
    change 0 < d at hp
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ht x)
    let R := C*M/d+1
    have hR : 0 < R := by dsimp [R]; positivity
    have h := bd t ht x (R^2) (sq_pos_of_pos hR)
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hR, le_div_iff₀ hR] at h
    change d * (C*M/d+1) ≤ C*M at h
    field_simp at h
    nlinarith
  have spatial (t : ℝ) (ht : t ≤ 0) (x : Space n) : u t x = u t 0 :=
    is_const_of_fderiv_eq_zero ((hu t ht).1.differentiable (by norm_num)) (hz t ht) x 0
  have hd (t : ℝ) (ht : t ∈ Iic (0 : ℝ)) : HasDerivWithinAt (fun r => u r 0) 0 (Iic 0) t := by
    have he : fderiv ℝ (u t) = fun _ => 0 := funext (hz t ht)
    simpa [lap, he] using (hu t ht).2 0
  refine ⟨u 0 0, fun t ht x => (spatial t ht x).trans ?_⟩
  apply (convex_Iic (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun r => u r 0) (fun r hr => (hd r hr).differentiableWithinAt) _ ht (show (0 : ℝ) ∈ Iic 0 by simp)
  intro r hr
  simpa using (hd r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 r hr)

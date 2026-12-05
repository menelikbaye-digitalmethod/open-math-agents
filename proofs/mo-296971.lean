import OMAStatements.S_mo_296971
import Mathlib
open OMA.S_mo_296971
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296971.main) := by
  intro h
  have ht (z : ℝ) : HasDerivAt (fun s => tube s z) (0, 1+z) 0 := by
    simpa [tube] using ((Real.hasDerivAt_cos 0).const_mul (1+z)).prodMk ((Real.hasDerivAt_sin 0).const_mul (1+z))
  have hz (z : ℝ) : HasDerivAt (tube 0) (1, 0) z := by
    change HasDerivAt (fun x : ℝ => ((1+x)*Real.cos 0, (1+x)*Real.sin 0)) (1, 0) z
    simpa using (((hasDerivAt_id z).const_add 1).mul_const (Real.cos 0)).prodMk (((hasDerivAt_id z).const_add 1).mul_const (Real.sin 0))
  have hk (z : ℝ) : density 0 z = |1+z| := by
    rw [density, (ht z).deriv, (hz z).deriv]
    change |0 * 0 - (1+z)*1| = |1+z|
    rw [zero_mul, mul_one, zero_sub, abs_neg]
  have he : density 0 =ᶠ[nhds (0 : ℝ)] (fun z => 1+z) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with z hz
    rw [hk, abs_of_pos (by change -1 < z at hz; linarith)]
  have hd : deriv (density 0) 0 = 1 := by
    rw [he.deriv_eq]
    exact ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv
  have hv : HasDerivAt tangent (-1, 0) 0 := by
    change HasDerivAt (fun t : ℝ => (-Real.sin t, Real.cos t)) (-1, 0) 0
    simpa using (Real.hasDerivAt_sin 0).neg.prodMk (Real.hasDerivAt_cos 0)
  have hh := h 0
  rw [hd, hv.deriv] at hh
  norm_num [dot, normal] at hh

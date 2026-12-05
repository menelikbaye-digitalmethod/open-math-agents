import OMAStatements.S_mo_485493
import Mathlib
open OMA.S_mo_485493
private lemma gauss_bound (a : GaussianInt) (ha : a ≠ 0) : 1 ≤ ‖GaussianInt.toComplex a‖ := by
  have h : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra! h
    exact ha (Zsqrtd.ext h.1 h.2)
  rcases h with h | h
  · have h' : (1 : ℤ) ≤ |a.re| := by
      have := abs_pos.mpr h
      omega
    calc (1:ℝ) ≤ |(a.re : ℝ)| := by exact_mod_cast h'
         _ ≤ ‖GaussianInt.toComplex a‖ := by
           rw [← show (GaussianInt.toComplex a).re = (a.re : ℝ) by
             change (((a.re : ℂ) + (a.im : ℂ) * Complex.I).re) = _
             simp]
           exact Complex.abs_re_le_norm _
  · have h' : (1 : ℤ) ≤ |a.im| := by
      have := abs_pos.mpr h
      omega
    calc (1:ℝ) ≤ |(a.im : ℝ)| := by exact_mod_cast h'
         _ ≤ ‖GaussianInt.toComplex a‖ := by
           rw [← show (GaussianInt.toComplex a).im = (a.im : ℝ) by
             change (((a.re : ℂ) + (a.im : ℂ) * Complex.I).im) = _
             simp]
           exact Complex.abs_im_le_norm _
theorem OMA.solution : type_of% @OMA.S_mo_485493.main := by
  intro H
  rintro ⟨C,hC,hcover⟩
  let f : S × V → ℝ := fun p => ‖p.1.val 0 0‖ + ‖p.1.val 1 0‖
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨B,hB⟩ := (hC.image hf).bddAbove
  let t : ℝ := |B| + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let x : S := ⟨!![(t:ℂ),0;0,(t:ℂ)⁻¹], by simp [Matrix.det_fin_two,ht']⟩
  obtain ⟨y,hy,d,u,he,-⟩ := hcover (x,0)
  have hb : f y ≤ B := hB ⟨y,hy,rfl⟩
  have entry (i : Fin 2) : y.1.val i 0 = GaussianInt.toComplex (d.val.val i 0) * t := by rw [he]; simp [x,Matrix.mul_apply,Fin.sum_univ_two,mat]
  have hd : d.val.val 0 0 ≠ 0 ∨ d.val.val 1 0 ≠ 0 := by
    by_contra! hh
    have hdet := Matrix.SpecialLinearGroup.det_coe d.val
    rw [Matrix.det_fin_two, hh.1, hh.2] at hdet
    simp at hdet
  dsimp [f] at hb
  rw [entry,entry,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hb
  have h0 := norm_nonneg (GaussianInt.toComplex (d.val.val 0 0))
  have h1 := norm_nonneg (GaussianInt.toComplex (d.val.val 1 0))
  have hBt : B < t := lt_of_le_of_lt (le_abs_self B) (by dsimp [t]; linarith)
  rcases hd with hd | hd
  · nlinarith [mul_le_mul_of_nonneg_right (gauss_bound _ hd) ht.le, mul_nonneg h1 ht.le]
  · nlinarith [mul_le_mul_of_nonneg_right (gauss_bound _ hd) ht.le, mul_nonneg h0 ht.le]

import OMAStatements.S_mo_496235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496235.main := by
  intro E V _ _ _ _ _ ι _ b A μ hμ he H C h hH hC hinv J σ hJ hσ hpos
  classical
  let B := fun v : E => ∑ i, (μ i)⁻¹ • (inner ℝ (b i) v • b i)
  have expand (v : E) : ∑ i, inner ℝ (b i) v • b i = v := by
    simpa only [b.repr_apply_apply] using b.sum_repr v
  have spec (v : E) : A v = ∑ i, (inner ℝ (b i) v * μ i) • b i := by
    conv_lhs => rw [← expand v]
    simp [map_sum, he, smul_smul]
  have coeff (v : E) (i : ι) : inner ℝ (b i) (A v) = inner ℝ (b i) v * μ i := by
    rw [spec, inner_sum]
    simp [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite]
  have right (v : E) : A (B v) = v := by
    unfold B
    simp only [map_sum, map_smul, he, smul_smul]
    apply Eq.trans _ (expand v)
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    field_simp [hμ i]
  have left (v : E) : B (A v) = v := by
    unfold B
    simp only [coeff, smul_smul]
    apply Eq.trans _ (expand v)
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    field_simp [hμ i]
  refine ⟨fun v => ⟨right v, left v⟩, ?_⟩
  have hc := (hH.comp h hC.hasFDerivAt).congr_of_eventuallyEq hinv.symm
  have eq := hc.fderiv
  have dC (v : E) : fderiv ℝ C h v = B v := by
    have hv := congrArg (fun L : E →L[ℝ] E => L v) eq
    simp at hv
    exact (left _).symm.trans (congrArg B hv.symm)
  refine ⟨dC, fun v => ?_⟩
  have hp := (hJ.hasFDerivAt.smul hσ.hasFDerivAt).comp h hC.hasFDerivAt
  change (J (C h))⁻¹ • fderiv ℝ ((J • σ) ∘ C) h v = fderiv ℝ σ (C h) (B v) + (fderiv ℝ J (C h) (B v) / J (C h)) • σ (C h)
  rw [hp.fderiv]
  simp [dC, smul_add, smul_smul, ne_of_gt hpos, div_eq_inv_mul]

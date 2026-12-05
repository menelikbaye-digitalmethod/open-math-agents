import OMAStatements.S_mo_63316

open scoped BigOperators ENNReal
open MeasureTheory Matrix
open OMA.S_mo_63316

namespace Wish63316

variable {p : ℕ}

theorem from_diag (x : Diag p) (z : Off p → ℝ) (i : Fin p) : fromCoords x z i i=x i := by
  simp [fromCoords]

theorem coord_cont : Continuous (fun z : Diag p × (Off p → ℝ) ↦ fromCoords z.1 z.2) := by
  apply continuous_matrix
  intro i j
  unfold fromCoords
  split
  · exact (continuous_apply _).comp continuous_snd
  · split
    · exact (continuous_apply _).comp continuous_snd
    · exact (continuous_apply _).comp continuous_fst

theorem congruence (x : Diag p) (r : Off p → ℝ) (hx : ∀ i, 0<x i) :
    fromCoords x (fun a ↦ weight x a*r a) = sd x*correlation r*sd x := by
  ext i j
  by_cases h : i < j
  · simp only [sd,mul_diagonal,diagonal_mul,weight,correlation,fromCoords,dif_pos h]
    ring
  · by_cases h' : j < i
    · simp only [sd,mul_diagonal,diagonal_mul,weight,correlation,fromCoords,dif_neg h,dif_pos h']
      ring
    · have hEq : j=i := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
      subst j
      simp [sd,correlation,fromCoords,mul_diagonal,diagonal_mul,Real.mul_self_sqrt (hx i).le]

theorem diag_unit (x : Diag p) (hx : ∀ i, 0<x i) : IsUnit (sd x) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [sd,det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (Real.sqrt_pos.2 (hx i)).ne')

theorem scaled_pd (x : Diag p) (r : Off p → ℝ) (hx : ∀ i, 0<x i) :
    (fromCoords x (fun a ↦ weight x a*r a)).PosDef ↔ (correlation r).PosDef := by
  rw [congruence _ _ hx]
  have hstar : star (sd x)=sd x := by simp [sd,star_eq_conjTranspose]
  simpa only [hstar] using (diag_unit x hx).posDef_star_right_conjugate_iff (x := correlation r)

theorem transformed (S : Cov p) (x : Diag p) (r : Off p → ℝ) (hx : ∀ i, 0<x i) :
    let X := fromCoords x (fun a ↦ weight x a*r a)
    X.det = (∏ i, x i)*(correlation r).det ∧
    (S*X⁻¹).trace = ((sd x)⁻¹*S*(sd x)⁻¹*(correlation r)⁻¹).trace := by
  dsimp only
  rw [congruence _ _ hx]
  constructor
  · simp only [det_mul,sd,det_diagonal]
    rw [mul_right_comm,← Finset.prod_mul_distrib]
    simp [Real.mul_self_sqrt,fun i ↦ (hx i).le]
  · simp only [Matrix.mul_inv_rev]
    calc
      _ = ((S*(sd x)⁻¹*(correlation r)⁻¹)*(sd x)⁻¹).trace := by rw [← mul_assoc,← mul_assoc]
      _ = ((sd x)⁻¹*(S*(sd x)⁻¹*(correlation r)⁻¹)).trace := trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]

theorem pd_measurable {A : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (T : A → Cov p) (hT : Continuous T) : MeasurableSet {a | (T a).PosDef} := by
  have P : IsClosed {X : Cov p | X.PosSemidef} := by
    have H : {X : Cov p | X.PosSemidef} =
        {X | Xᴴ=X} ∩ ⋂ y : Diag p, {X | 0 ≤ star y ⬝ᵥ (X *ᵥ y)} := by
      ext X
      simp [posSemidef_iff_dotProduct_mulVec,IsHermitian]
    rw [H]
    apply IsClosed.inter
    · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    · apply isClosed_iInter
      intro y
      apply isClosed_le continuous_const
      simp only [dotProduct,mulVec]
      fun_prop
  have H : {X : Cov p | X.PosDef} = {X | X.PosSemidef} ∩ {X | X.det ≠ 0} := by
    ext X
    exact ⟨fun h ↦ ⟨h.posSemidef,h.det_pos.ne'⟩,fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
  change MeasurableSet (T ⁻¹' {X : Cov p | X.PosDef})
  rw [H,Set.preimage_inter]
  exact (P.preimage hT).measurableSet.inter
    ((isClosed_eq hT.matrix_det continuous_const).measurableSet.compl)

theorem pdf_comp_measurable {A : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) (T : A → Cov p) (hT : Continuous T) :
    Measurable (fun x ↦ wishartDensity S ν c (T x)) := by
  classical
  have hd : Measurable (fun x ↦ Real.exp (Real.log (T x).det * (-(ν+p+1)/2))) :=
    (hT.matrix_det.measurable.log.mul measurable_const).exp
  have ht : Measurable (fun x ↦ (S*(T x)⁻¹).trace) := by
    have H (X : Cov p) : (S*X⁻¹).trace = X.det⁻¹*(S*X.adjugate).trace := by
      rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    simp_rw [H]
    exact hT.matrix_det.measurable.inv.mul
      ((continuous_const.matrix_mul hT.matrix_adjugate).matrix_trace.measurable)
  have he : Measurable (fun x ↦ Real.exp (-(S*(T x)⁻¹).trace/2)) :=
    ((ht.neg.div_const 2).exp)
  have H1 : Measurable (fun x ↦ c * ENNReal.ofReal (Real.exp (Real.log (T x).det * (-(ν+p+1)/2)) *
        Real.exp (-(S*(T x)⁻¹).trace/2))) :=
    measurable_const.mul (hd.mul he).ennreal_ofReal
  have H : Measurable (fun x ↦ if (T x).PosDef then
      c * ENNReal.ofReal (Real.exp (Real.log (T x).det * (-(ν+p+1)/2)) *
        Real.exp (-(S*(T x)⁻¹).trace/2)) else 0) :=
    Measurable.ite (pd_measurable T hT) H1 measurable_const
  convert H using 1
  funext x
  by_cases h : (T x).PosDef
  · simp [wishartDensity,h,Real.rpow_def_of_pos h.det_pos]
  · simp [wishartDensity,h]

theorem scale_volume {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0<w i)
    (f : (I → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z) = ENNReal.ofReal (∏ i,w i) * ∫⁻ r : I → ℝ, f (fun i ↦ w i*r i) := by
  classical
  let D := diagonal w
  have hpos : 0 < D.det := by
    rw [det_diagonal]
    exact Finset.prod_pos (fun i _ ↦ hw i)
  have he : ENNReal.ofReal (∏ i,w i) • Measure.map (toLin' D) volume = volume := by
    simpa [D,det_diagonal,abs_of_pos (Finset.prod_pos (fun i _ ↦ hw i))] using
      Real.smul_map_diagonal_volume_pi hpos.ne'
  calc
    _ = ∫⁻ z, f z ∂(ENNReal.ofReal (∏ i,w i) • Measure.map (toLin' D) volume) := by rw [he]
    _ = ENNReal.ofReal (∏ i,w i) * ∫⁻ z, f z ∂Measure.map (toLin' D) volume  := by rw [lintegral_smul_measure,smul_eq_mul]
    _ = _ := by
      rw [lintegral_map hf (LinearMap.continuous_on_pi _).measurable]
      congr 1
      apply lintegral_congr
      intro r
      congr 1
      funext i
      simp [D,toLin'_apply,mulVec_diagonal]

theorem pdf_scaled (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) (x : Diag p) (r : Off p → ℝ)
    (hx : ∀ i, 0<x i) :
    wishartDensity S ν c (fromCoords x (fun a ↦ weight x a*r a)) =
      ENNReal.ofReal ((∏ i,x i)^(-(ν+p+1)/2)) *
        wishartDensity ((sd x)⁻¹*S*(sd x)⁻¹) ν c (correlation r) := by
  classical
  by_cases h : (correlation r).PosDef
  · have hh := (scaled_pd x r hx).mpr h
    obtain ⟨hd,ht⟩ := transformed S x r hx
    simp only [wishartDensity,if_pos h,if_pos hh,hd,ht]
    rw [Real.mul_rpow (Finset.prod_nonneg (fun i _ ↦ (hx i).le)) h.det_pos.le, mul_assoc,
      ENNReal.ofReal_mul (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ ↦ (hx i).le)) _)]
    ac_rfl
  · simp [wishartDensity,h,(not_congr (scaled_pd x r hx)).mpr h]

theorem coord_pdf_measurable (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) :
    Measurable (fun z : Diag p × (Off p → ℝ) ↦ wishartDensity S ν c (fromCoords z.1 z.2)) :=
  pdf_comp_measurable S ν c _ coord_cont

theorem density_eq (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) (x : Diag p) :
    diagonalDensity S ν c x = ∫⁻ z : Off p → ℝ, wishartDensity S ν c (fromCoords x z) := by
  classical
  by_cases hx : ∀ i, 0<x i
  · have hw (a : Off p) : 0 < weight x a := mul_pos (Real.sqrt_pos.2 (hx _)) (Real.sqrt_pos.2 (hx _))
    have hm : Measurable (fun z : Off p → ℝ ↦ wishartDensity S ν c (fromCoords x z)) :=
      (coord_pdf_measurable S ν c).comp (measurable_const.prodMk measurable_id)
    rw [scale_volume (weight x) hw _ hm, diagonalDensity,if_pos hx]
    simp_rw [pdf_scaled S ν c x _ hx]
    rw [lintegral_const_mul]
    · ac_rfl
    · exact (coord_pdf_measurable _ ν c).comp (measurable_const.prodMk measurable_id)
  · rw [diagonalDensity,if_neg hx]
    have H (z : Off p → ℝ) : ¬(fromCoords x z).PosDef := by
      intro h
      exact hx (fun i ↦ by simpa only [from_diag] using (h.diag_pos (i := i)))
    simp [wishartDensity,H]

theorem diagonal_law (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) :
    Measurable (diagonalDensity S ν c) ∧
    Measure.map Prod.fst (inverseWishartLaw S ν c) = volume.withDensity (diagonalDensity S ν c) := by
  let f (z : Diag p × (Off p → ℝ)) := wishartDensity S ν c (fromCoords z.1 z.2)
  have hf : Measurable f := coord_pdf_measurable S ν c
  have E : diagonalDensity S ν c = (fun x ↦ ∫⁻ z, f (x,z)) := funext (density_eq S ν c)
  constructor
  · rw [E]
    exact hf.lintegral_prod_right'
  · ext s hs
    rw [inverseWishartLaw,Measure.map_apply measurable_fst hs,withDensity_apply _
      (measurable_fst hs),← lintegral_indicator (measurable_fst hs),withDensity_apply _ hs,
      ← lintegral_indicator hs]
    rw [lintegral_prod _ (hf.indicator (measurable_fst hs)).aemeasurable]
    apply lintegral_congr
    intro x
    rw [E]
    by_cases h : x ∈ s <;> simp [h]

end Wish63316

open Wish63316

theorem OMA.solution : type_of% @OMA.S_mo_63316.main := by
  intro p S ν c
  exact ⟨(diagonal_law S ν c).1,(diagonal_law S ν c).2,scaled_pd,transformed S⟩

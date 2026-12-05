import OMAStatements.S_mo_321885

namespace OMA.MeasurableFolds
open OMA.S_mo_321885 Set MeasureTheory Topology Filter
open scoped ENNReal

private instance interval_open_pos : Measure.IsOpenPosMeasure (volume : Measure unitInterval) where
  open_pos U hU hne := by
    obtain ⟨a,b,hab,hsub⟩ := hU.exists_Ioo_subset hne
    apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [unitInterval.volume_Ioo,ENNReal.ofReal_pos]
    exact sub_pos.mpr hab

private theorem pre_dense {T : Square → Square} {B C V : Set Square}
    (emb : IsEmbedding T) (hB : range T = B) (closedC : IsClosed C)
    (cover : B ∪ C = univ) (nul : volume (T ⁻¹' C) = 0) (dv : Dense V) :
    Dense (T ⁻¹' V) := by
  rw [dense_iff_inter_open]
  intro W hw hn
  obtain ⟨P,hp,himg⟩ := emb.isInducing.image_eq_isOpen_inter_range hw
  rw [hB] at himg
  obtain ⟨x,hx,hout⟩ : ∃ x ∈ W, T x ∉ C := by
    by_contra! bad
    exact (hw.measure_pos volume hn).ne' (measure_mono_null bad nul)
  have hxP : T x ∈ P := (himg ▸ (mem_image_of_mem T hx) : T x ∈ P ∩ B).1
  obtain ⟨y,hy⟩ := (dense_iff_inter_open.mp dv) (P \ C) (hp.sdiff closedC) ⟨T x,hxP,hout⟩
  have inB : y ∈ B := by
    have both : y ∈ B ∪ C := cover.symm ▸ mem_univ y
    exact both.resolve_right hy.1.2
  obtain ⟨z,hz,rfl⟩ : y ∈ T '' W := himg.symm ▸ ⟨hy.1.1,inB⟩
  exact ⟨z,hz,hy.2⟩

private theorem pulls {A : Set Square} {L R : Square → Square} (h : Split A L R)
    {G : Set Square} (d : Dense G) :
    Dense (L ⁻¹' G) ∧ Dense (R ⁻¹' G) := by
  have closedR : IsClosed Aᶜ := h.rightRange ▸ (isCompact_range h.rightEmbedding.continuous).isClosed
  have cover : closure A ∪ Aᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ A
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  have half := h.rightArea
  rw [closedR.closure_eq] at half
  have eqn := measure_union_add_inter (μ := volume) (closure A) closedR.measurableSet
  rw [cover,measure_univ,h.leftArea,half,ENNReal.add_halves] at eqn
  have cross : volume (closure A ∩ Aᶜ) = 0 := by
    apply (ENNReal.add_right_inj (show (1:ℝ≥0∞) ≠ ∞ by simp)).mp
    simpa using eqn
  constructor
  · apply pre_dense h.leftEmbedding h.leftRange closedR cover _ d
    rw [← Measure.map_apply h.leftEmbedding.continuous.measurable closedR.measurableSet,
      h.leftScale,Measure.smul_apply,Measure.restrict_apply closedR.measurableSet,inter_comm,cross]
    simp
  · apply pre_dense h.rightEmbedding h.rightRange isClosed_closure (union_comm _ _ ▸ cover) _ d
    rw [← Measure.map_apply h.rightEmbedding.continuous.measurable isClosed_closure.measurableSet,
      h.rightScale,Measure.smul_apply,Measure.restrict_apply isClosed_closure.measurableSet,cross]
    simp

private theorem plateau {A : ℕ → Set Square} {L R : ℕ → Square → Square}
    (spl : ∀ n, Split (A n) (L n) (R n)) {f : Square → ℝ} {c : ℝ} {U : Set Square}
    (hu : IsOpen U) (du : Dense U) (onU : ∀ x ∈ U, f x = c) (n : ℕ) :
    ∃ V : Set Square, IsOpen V ∧ Dense V ∧ ∀ x ∈ V, iter L R f n x = c := by
  induction n with
  | zero => exact ⟨U,hu,du,onU⟩
  | succ n ih =>
    obtain ⟨V,hv,dv,h⟩ := ih
    obtain ⟨dl,dr⟩ := pulls (spl n) dv
    have ol := hv.preimage (spl n).leftEmbedding.continuous
    have oright := hv.preimage (spl n).rightEmbedding.continuous
    refine ⟨_,ol.inter oright,dl.inter_of_isOpen_left dr ol,?_⟩
    intro x hx
    change (iter L R f n (L n x) + iter L R f n (R n x))/2 = c
    rw [h _ hx.1,h _ hx.2]
    ring

private instance square_no_atoms : NullSingletonClass (volume : Measure Square) where
  measure_singleton x := by
    rcases x with ⟨a,b⟩
    rw [← singleton_prod_singleton,Measure.volume_eq_prod,Measure.prod_prod]
    simp

private theorem small_open : ∃ U : Set Square, IsOpen U ∧ Dense U ∧
    0 < volume.real U ∧ volume.real U < 1 := by
  obtain ⟨D,countD,denseD⟩ := TopologicalSpace.exists_countable_dense Square
  have nullD : volume D = 0 := countD.measure_zero _
  obtain ⟨U,sub,op,small⟩ := D.exists_isOpen_lt_of_lt (μ := volume) 1 (by simp [nullD])
  have denseU := denseD.mono sub
  refine ⟨U,op,denseU,ENNReal.toReal_pos (op.measure_ne_zero volume denseU.nonempty)
    (measure_ne_top _ _),?_⟩
  simpa only [Measure.real,ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal (measure_ne_top volume U) ENNReal.one_ne_top).2 small

end OMA.MeasurableFolds

open OMA.S_mo_321885 OMA.MeasurableFolds Set MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321885.main) := by
  classical
  intro claim
  obtain ⟨U,ou,du,hpos,hsmall⟩ := small_open
  let c := (volume.real U)⁻¹
  have hc : 1 < c := (one_lt_inv₀ hpos).2 hsmall
  let f := U.indicator (fun _ : Square => c)
  have hval : ∀ x ∈ U, f x = c := fun _ hx => indicator_of_mem hx _
  have hn : ∀ x, 0 ≤ f x := fun x => indicator_nonneg (fun _ _ => (zero_lt_one.trans hc).le) x
  have hb : ∀ x, f x ≤ c := by
    intro x
    by_cases hx : x ∈ U
    · exact (hval x hx).le
    · simpa [f,hx] using (zero_lt_one.trans hc).le
  have hi : (∫ x, f x) = 1 := by
    change (∫ x, U.indicator (fun _ : Square => c) x) = 1
    rw [integral_indicator ou.measurableSet,setIntegral_const,smul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  obtain ⟨A,L,R,hs,hconv⟩ := claim f
    (measurable_const.indicator ou.measurableSet).aemeasurable hn ⟨c,hb⟩ hi
  obtain ⟨N,hN⟩ := hconv (c-1) (sub_pos.mpr hc)
  obtain ⟨V,ov,dv,hV⟩ := plateau hs ou du hval N
  have good := hN N le_rfl
  rw [ae_iff] at good
  apply ov.measure_ne_zero volume dv.nonempty
  apply measure_mono_null _ good
  intro x hx
  change ¬ |iter L R f N x - 1| < c-1
  rw [hV x hx,abs_of_pos (sub_pos.mpr hc)]
  exact lt_irrefl _


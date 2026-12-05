import OMAStatements.S_mo_203553

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_203553.main := by
  classical
  intro X Y m₀ mX mY μ ν hμ hν hm K hK hprob hreg f hf
  let F := if h : StronglyMeasurable f then f else hf.aestronglyMeasurable.mk f
  have hF : StronglyMeasurable F := by
    unfold F
    split
    · assumption
    · exact hf.aestronglyMeasurable.stronglyMeasurable_mk
  have he : f =ᵐ[μ.prod ν] F := by
    unfold F
    split
    · rfl
    · exact hf.aestronglyMeasurable.ae_eq_mk
  have hFi := hf.congr he
  let g := fun p : X × Y => ∫ z, F (z, p.2) ∂K p.1
  let κ : @Kernel X X m₀ mX := @Kernel.mk X X m₀ mX K hK
  letI : @IsMarkovKernel X X m₀ mX κ := @IsMarkovKernel.mk X X m₀ mX κ hprob
  have hg : StronglyMeasurable[m₀.prod mY] g :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := @Kernel.prodMkRight X X m₀ mX Y mY κ)
      (hF.comp_measurable (measurable_snd.prodMk measurable_fst.snd))
  have hm' : m₀.prod mY ≤ mX.prod mY :=
    sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hsec : ∀ᵐ y ∂ν, (fun x => g (x, y)) =ᵐ[μ] μ[fun z => F (z, y) | m₀] :=
    hFi.prod_left_ae.mono fun y hy => hreg _ hy
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro h p
    simp [g, F, h]
  · have hs : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = F (x, y) :=
      ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae he)
    filter_upwards [hs, hsec, hf.prod_left_ae] with y hy hce hi
    change (fun x => f (x, y)) =ᵐ[μ] (fun x => F (x, y)) at hy
    exact (hce.trans (condExp_congr_ae hy.symm)).trans (hreg _ hi).symm
  · have hG := hg.mono hm'
    have hInt : Integrable g (μ.prod ν) := by
      apply (integrable_prod_iff' hG.aestronglyMeasurable).2
      refine ⟨hsec.mono (fun y hy => integrable_condExp.congr hy.symm), ?_⟩
      apply ((integrable_prod_iff' hFi.aestronglyMeasurable).1 hFi).2.mono'
        hG.norm.integral_prod_left'.aestronglyMeasurable
      filter_upwards [hsec] with y hy
      change ‖∫ x, ‖g (x, y)‖ ∂μ‖ ≤ ∫ x, ‖F (x, y)‖ ∂μ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
        integral_congr_ae (Filter.Eventually.mono hy (fun x hx => congrArg norm hx))]
      exact integral_norm_condExp_le _
    apply Filter.EventuallyEq.trans _ (condExp_congr_ae he.symm)
    apply ae_eq_condExp_of_forall_setIntegral_eq hm' hFi
      (fun _ _ _ => hInt.integrableOn) _ hg.aestronglyMeasurable
    intro s hs _
    have hs' := hm' s hs
    rw [← integral_indicator hs', ← integral_indicator hs',
      integral_prod_symm _ (hInt.indicator hs'), integral_prod_symm _ (hFi.indicator hs')]
    apply integral_congr_ae
    filter_upwards [hsec, hFi.prod_left_ae] with y hy hi
    let t := (fun x : X => (x, y)) ⁻¹' s
    have ht : MeasurableSet[m₀] t := measurable_prodMk_right hs
    change ∫ x, t.indicator (fun x => g (x, y)) x ∂μ =
      ∫ x, t.indicator (fun x => F (x, y)) x ∂μ
    rw [integral_indicator (hm _ ht), integral_indicator (hm _ ht)]
    exact (integral_congr_ae (ae_restrict_of_ae hy)).trans (setIntegral_condExp hm hi ht)

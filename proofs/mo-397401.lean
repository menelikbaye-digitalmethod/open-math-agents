import OMAStatements.S_mo_397401

open MeasureTheory ProbabilityTheory

noncomputable local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_397401.main := by
  intro n S _ _ _ _ _ _ μ _ ζ hc _ h k
  dsimp only
  have hm : OMA.S_mo_397401.given ζ ≤ ‹MeasurableSpace S› := hc.measurable.comap_le
  have hh := (Lp.stronglyMeasurable h).measurable
  have hk := (Lp.stronglyMeasurable k).measurable
  constructor
  · exact condIndepFun_iff_condExp_inter_preimage_eq_mul hh hk
  intro hi hprod
  have hj := (condIndepFun_iff_map_prod_eq_prod_map_map hh hk).mp hi
  filter_upwards [ae_of_ae_trim hm hj, condExp_ae_eq_integral_condExpKernel hm hprod,
    condExp_ae_eq_integral_condExpKernel hm (memLp_one_iff_integrable.mp (Lp.memLp h)),
    condExp_ae_eq_integral_condExpKernel hm (memLp_one_iff_integrable.mp (Lp.memLp k))]
    with ω hω hp hh' hk'
  rw [hp, hh', hk']
  have hiω : IndepFun (h : S → ℂ) (k : S → ℂ) (condExpKernel μ (OMA.S_mo_397401.given ζ) ω) := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hh.aemeasurable hk.aemeasurable).mpr
    simpa only [Kernel.prod_apply, Kernel.map_apply _ (hh.prodMk hk),
      Kernel.map_apply _ hh, Kernel.map_apply _ hk] using hω
  exact hiω.integral_fun_mul_eq_mul_integral (Lp.stronglyMeasurable h).aestronglyMeasurable
    (Lp.stronglyMeasurable k).aestronglyMeasurable

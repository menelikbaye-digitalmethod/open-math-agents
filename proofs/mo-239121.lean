import OMAStatements.S_mo_239121

open MeasureTheory Set Filter Topology OMA.S_mo_239121

namespace OMA.S_mo_239121.Proof

abbrev X := ℤ → ZMod 2
abbrev H := Multiplicative ℤ

def shift (h : ℤ) (x : X) (k : ℤ) := x (k+h)
theorem shiftC (h : ℤ) : Continuous (shift h) := continuous_pi fun k ↦ continuous_apply (k+h)

abbrev action : MulAction H X where
  smul h := shift h.toAdd
  one_smul x := by funext k; change x (k+0) = x k; simp
  mul_smul a b x := by funext k; change x (k+(a.toAdd+b.toAdd)) = x ((k+a.toAdd)+b.toAdd); rw [add_assoc]

def shiftEquiv (h : ℤ) : X ≃ₜ+ X where
  toFun := shift h
  invFun := shift (-h)
  left_inv x := by funext i; simp [shift]
  right_inv x := by funext i; simp [shift]
  map_add' _ _ := rfl
  continuous_toFun := shiftC _
  continuous_invFun := shiftC _

theorem invariant (φ : LocallyConstant X ℂ) (h : ∀ h x, φ (shift h x) = φ x) (x : X) :
    φ x = φ 0 := by
  let y (n : ℕ) (i : ℤ) : ZMod 2 := if i < (n:ℤ) then x i else 0
  have hy : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i.toNat] with n hn
    exact (if_pos (by omega : i < (n:ℤ))).symm
  have h0 : Tendsto (fun n : ℕ ↦ shift (2*(n:ℤ)) (y n)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (-i).toNat] with n hn
    exact (if_neg (by omega : ¬ i+2*(n:ℤ)<n)).symm
  apply tendsto_nhds_unique (φ.continuous.continuousAt.tendsto.comp hy)
  exact (φ.continuous.continuousAt.tendsto.comp h0).congr fun n ↦ h _ _

theorem preserve (μ : Measure X) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (h : ℤ)
    (g : X → ℂ) : ∫ x, g (shift h x) ∂μ = ∫ x, g x ∂μ := by
  let e := shiftEquiv h
  let : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let : IsProbabilityMeasure (μ.map e) := Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have hp : MeasurePreserving e μ μ :=
    ⟨e.continuous.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  exact hp.integral_comp e.toHomeomorph.measurableEmbedding g

theorem integrableC (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℂ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace f)

theorem pairing (μ : Measure X) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (φ : LocallyConstant X ℂ)
    (h : ∀ g : LocallyConstant X ℂ, HasCompactSupport (fun x ↦ g x) → ∫ x, g x * φ x ∂μ = 0) :
    φ = 0 := by
  ext x
  let U := {y : X | φ y = φ x}
  have cl : IsClopen U := φ.isLocallyConstant.isClopen_fiber _
  let g := LocallyConstant.charFn ℂ cl
  have hz := h g (.of_compactSpace _)
  have point (y : X) : g y * φ y = U.indicator (fun _ ↦ φ x) y := by
    by_cases hy : y ∈ U
    · simpa [g,LocallyConstant.coe_charFn,hy] using (show φ y=φ x from hy)
    · simp [g,LocallyConstant.coe_charFn,hy]
  simp_rw [point] at hz
  rw [integral_indicator_const _ cl.2.measurableSet] at hz
  have hu : μ.real U ≠ 0 := (ENNReal.toReal_pos (cl.2.measure_ne_zero μ ⟨x,rfl⟩)
    (measure_ne_top _ _)).ne'
  exact (smul_eq_zero.mp hz).resolve_left hu

theorem spanFacts (μ : Measure X) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    letI := action
    ∀ v ∈ twistedSpan (X := X) (1 : H →* ℂˣ), Continuous v ∧ (∫ x, v x ∂μ) = 0 ∧ v 0 = 0 := by
  let := action
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨h,g,_,rfl⟩ := hv
    let k := (h⁻¹).toAdd
    change Continuous (fun x ↦ g (shift k x)-1*g x) ∧
      (∫ x, g (shift k x)-1*g x ∂μ)=0 ∧ g (shift k 0)-1*g 0=0
    simp only [one_mul]
    have c : Continuous (fun x ↦ g (shift k x)) := g.continuous.comp (shiftC k)
    exact ⟨c.sub g.continuous,by rw [integral_sub (integrableC μ c) (integrableC μ g.continuous),
      preserve,sub_self],sub_self _⟩
  | zero => exact ⟨continuous_const,by simp,rfl⟩
  | add v w _ _ hv hw =>
    refine ⟨hv.1.add hw.1,?_,?_⟩
    · simp [Pi.add_apply,integral_add (integrableC μ hv.1) (integrableC μ hw.1),hv.2.1,hw.2.1]
    · simp [hv.2.2,hw.2.2]
  | smul a v _ hv =>
    refine ⟨continuous_const.smul hv.1,?_,?_⟩
    · simp [Pi.smul_apply,integral_const_mul,hv.2.1]
    · simp [hv.2.2]

theorem annihilate (μ : Measure X) (v : X → ℂ) (hz : ∫ x, v x ∂μ = 0) :
    letI := action
    annihilates μ (1 : H →* ℂˣ) v := by
  let := action
  intro φ h
  have eq : ∀ y, φ y = φ 0 := invariant φ (fun k x ↦ by
    have eq := h (Multiplicative.ofAdd k) x
    change φ (shift k x) = (1:ℂ) * φ x at eq
    simpa only [one_mul] using eq)
  calc
    _ = ∫ x, v x * φ 0 ∂μ := integral_congr_ae (Eventually.of_forall fun x ↦ congrArg (v x * ·) (eq x))
    _ = _ := by rw [integral_mul_const,hz,zero_mul]

end OMA.S_mo_239121.Proof

open OMA.S_mo_239121.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239121.main) := by
  intro universal
  let := action
  let : ContinuousSMul H X := ⟨continuous_prod_of_discrete_left.mpr (fun h ↦ shiftC h.toAdd)⟩
  let μ : Measure X := Measure.addHaarMeasure ⊤
  let : μ.IsAddHaarMeasure := inferInstanceAs (Measure.addHaarMeasure _).IsAddHaarMeasure
  let : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let χ : H →* ℂˣ := 1
  have claim := universal X H μ χ continuous_const (fun g φ _ ↦ integrableC μ (g.continuous.mul φ.continuous))
    (pairing μ) (fun v hv ↦ annihilate μ v (spanFacts μ v hv).2.1)
  let b : X := fun _ ↦ 1
  let cylinder : LocallyConstant X ℂ := LocallyConstant.comap ⟨fun x ↦ x 0,continuous_apply _⟩
    ⟨(fun a : ZMod 2 ↦ if a=0 then 1 else 0),IsLocallyConstant.of_discrete _⟩
  let f := cylinder - LocallyConstant.comap ⟨(fun x : X ↦ b+x),continuous_const_add b⟩ cylinder
  have hzero : ∫ x, f x ∂μ = 0 := by
    change (∫ x, cylinder x - cylinder (b+x) ∂μ) = 0
    have hb : Continuous (fun x : X ↦ cylinder (b+x)) := cylinder.continuous.comp (continuous_const_add b)
    rw [integral_sub (integrableC μ cylinder.continuous) (integrableC μ hb),integral_add_left_eq_self,sub_self]
  have h := (spanFacts μ _ (claim f (.of_compactSpace _) (annihilate μ _ hzero))).2.2
  change (if (0 : ZMod 2)=0 then (1:ℂ) else 0)-(if (1:ZMod 2)+0=0 then (1:ℂ) else 0)=0 at h
  norm_num at h

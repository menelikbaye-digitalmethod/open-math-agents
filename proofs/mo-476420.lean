import OMAStatements.S_mo_476420

/-!
# Equicontinuous convolution families and uniformly continuous set masses

Source: user124759, https://mathoverflow.net/questions/476420 (CC BY-SA 4.0).
The author clarifies that a bounded function denotes a representative.
The theorem tests all bounded Borel representatives and considers positive
finite measures with uniformly bounded total mass, as in the source example.
Equicontinuity has its ordinary pointwise meaning. The test at the origin uses
each Borel set separately and is uniform in the index of the measure.
The necessity of absolute continuity for one measure is classical, e.g.
R. E. Edwards, Translates of L∞ functions and of bounded measures, Theorem 2(a),
and Kusuoka and Marinelli, On smoothing properties of transition semigroups
associated to a class of SDEs with jumps, Proposition 3.22.
Formalization: @thomasharvey94.
-/

section

namespace ConvolutionTests
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {G ι:Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]

noncomputable def conv (μ:Measure G) (f:G→ℝ) (x:G) := ∫ z, f (x-z) ∂μ
noncomputable def mass (μ:Measure G) (A:Set G) (x:G) := μ.real ((fun z=>x-z) ⁻¹' A)

theorem conv_indicator (μ:Measure G) {A:Set G} (hA:MeasurableSet A) (c:ℝ) (x:G) :
    conv μ (A.indicator (fun _=>c)) x = mass μ A x*c := by
  have hpre : MeasurableSet ((fun z:G=>x-z) ⁻¹' A) := hA.preimage (continuous_const.sub continuous_id).measurable
  rw [conv,mass,←smul_eq_mul,←integral_indicator_const (μ:=μ) c hpre]
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>by by_cases h:x-z∈A <;> simp [h])

omit [MeasurableSpace G] [BorelSpace G] in
theorem equi_add {F H:ι→G→ℝ} {x:G} (hF:EquicontinuousAt F x) (hH:EquicontinuousAt H x) :
    EquicontinuousAt (fun i y=>F i y+H i y) x := by
  rw [Metric.equicontinuousAt_iff_right] at *
  intro ε hε
  filter_upwards [hF (ε/2) (by positivity),hH (ε/2) (by positivity)] with y h1 h2
  intro i
  exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [h1 i,h2 i])

omit [MeasurableSpace G] [BorelSpace G] in
theorem equi_mul_const {F:ι→G→ℝ} {x:G} (hF:EquicontinuousAt F x) (c:ℝ) :
    EquicontinuousAt (fun i y=>F i y*c) x := by
  rw [Metric.equicontinuousAt_iff_right] at *
  intro ε hε
  by_cases hc:c=0
  · simp [hc,hε]
  have hc' := abs_pos.mpr hc
  filter_upwards [hF (ε/|c|) (div_pos hε hc')] with y hy
  intro i
  rw [Real.dist_eq,←sub_mul,abs_mul]
  exact (lt_div_iff₀ hc').mp (hy i)

theorem bounded_integrable (μ:Measure G) [IsFiniteMeasure μ] {f:G→ℝ} (hf:Measurable f)
    {B:ℝ} (hB:∀ t,|f t| ≤ B) (x:G) : Integrable (fun z=>f (x-z)) μ :=
  Integrable.of_bound (hf.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    B (ae_of_all _ (fun z=>hB (x-z)))

theorem simple_integrable (μ:Measure G) [IsFiniteMeasure μ] (q:SimpleFunc G ℝ) (x:G) :
    Integrable (fun z=>q (x-z)) μ := by
  obtain ⟨B,hB⟩:=q.finite_range.isBounded.exists_norm_le
  exact bounded_integrable μ q.measurable (fun t=>hB (q t) ⟨t,rfl⟩) x

theorem simple_equi (μ:ι→Measure G) [∀ i,IsFiniteMeasure (μ i)] {x:G}
    (hs:∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) x)
    (q:SimpleFunc G ℝ) : EquicontinuousAt (fun i=>conv (μ i) q) x := by
  induction q using SimpleFunc.induction with
  | const c hA =>
    rename_i A
    have he : ⇑(SimpleFunc.piecewise A hA (SimpleFunc.const G c) (SimpleFunc.const G 0)) =
        A.indicator (fun _=>c) := by
      classical
      funext t
      by_cases h:t∈A <;> simp [SimpleFunc.piecewise_apply,h]
    simp_rw [he,funext (conv_indicator _ hA c)]
    exact equi_mul_const (hs A hA) c
  | @add f g hd hf hg =>
    have he (i:ι) (y:G) : conv (μ i) (f+g) y=conv (μ i) f y+conv (μ i) g y :=
      integral_add (simple_integrable _ f y) (simple_integrable _ g y)
    convert equi_add hf hg using 1
    exact funext (fun i=>funext (he i))

omit [NormedAddCommGroup G] [BorelSpace G] in
theorem simple_approx {f:G→ℝ} (hf:Measurable f) {B:ℝ} (hB:∀ x,|f x| ≤ B)
    {η:ℝ} (hη:0 < η) : ∃ q:SimpleFunc G ℝ,∀ x,|f x-q x| ≤ η := by
  let k (x:G) := ⌊f x/η⌋
  have hk : Measurable k := (hf.div_const η).floor
  let j:SimpleFunc G ℤ := {
    toFun := k
    measurableSet_fiber' := fun c=>hk (measurableSet_singleton c)
    finite_range' := (Set.finite_Icc ⌊-B/η⌋ ⌊B/η⌋).subset (by
      rintro _ ⟨x,rfl⟩
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hB x)).1 hη.le),
        Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hB x)).2 hη.le)⟩) }
  refine ⟨j.map (fun a:ℤ=>(a:ℝ)*η),?_⟩
  intro x
  change |f x-(⌊f x/η⌋:ℝ)*η| ≤ η
  have h1:=(le_div_iff₀ hη).mp (Int.floor_le (f x/η))
  have h2:=(div_lt_iff₀ hη).mp (Int.lt_floor_add_one (f x/η))
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  nlinarith

theorem conv_approx (μ:Measure G) [IsFiniteMeasure μ] {f:G→ℝ} (hf:Measurable f)
    {B:ℝ} (hB:∀ x,|f x| ≤ B) (q:SimpleFunc G ℝ) {η:ℝ} (hq:∀ x,|f x-q x| ≤ η) (x:G) :
    dist (conv μ f x) (conv μ q x) ≤ η * μ.real univ := by
  rw [Real.dist_eq,conv,conv,←integral_sub (bounded_integrable _ hf hB x) (simple_integrable _ q x)]
  exact norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun z=>f (x-z)-q (x-z)) (C:=η) (ae_of_all _ (fun z=>hq (x-z)))

theorem bounded_equi (μ:ι→Measure G) [∀ i,IsFiniteMeasure (μ i)] {M:ℝ} (hM:0 ≤ M)
    (hm:∀ i,(μ i).real univ ≤ M) {x:G}
    (hs:∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) x)
    {f:G→ℝ} (hf:Measurable f) {B:ℝ} (hB:∀ y,|f y| ≤ B) :
    EquicontinuousAt (fun i=>conv (μ i) f) x := by
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let η:=ε/(4*(M+1))
  have hη:0 < η := div_pos hε (by positivity)
  obtain ⟨q,hq⟩:=simple_approx hf hB hη
  have hsmall : η*M < ε/4 := by
    have h:= (div_mul_cancel₀ ε (by positivity : 4*(M+1)≠0))
    change η*(4*(M+1))=ε at h
    nlinarith
  have ha (i:ι) (y:G) : dist (conv (μ i) f y) (conv (μ i) q y) < ε/4 :=
    (conv_approx _ hf hB q hq y).trans_lt ((mul_le_mul_of_nonneg_left (hm i) hη.le).trans_lt hsmall)
  filter_upwards [(Metric.equicontinuousAt_iff_right.mp (simple_equi μ hs q)) (ε/2) (by positivity)] with y hy
  intro i
  apply (dist_triangle4 _ (conv (μ i) q x) (conv (μ i) q y) _).trans_lt
  rw [dist_comm (conv (μ i) q y)]
  linarith [ha i x,ha i y,hy i]

end ConvolutionTests
end

section

namespace ConvolutionTests
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {G ι:Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]

theorem mass_equi_all (μ:ι→Measure G)
    (hs:∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) 0)
    (A:Set G) (hA:MeasurableSet A) (x:G) : EquicontinuousAt (fun i=>mass (μ i) A) x := by
  let U: Set G := (fun z=>x+z) ⁻¹' A
  have hU:MeasurableSet U:=hA.preimage (continuous_const.add continuous_id).measurable
  have he (i:ι) (y:G) : mass (μ i) U (y-x)=mass (μ i) A y := by
    unfold mass
    congr 1
    ext z
    simp only [U,mem_preimage]
    abel_nf
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩:=(Metric.equicontinuousAt_iff.mp (hs U hU)) ε hε
  refine ⟨δ,hδ,fun y hy i=>?_⟩
  rw [←he i x,←he i y,sub_self]
  exact hd (y-x) (by simpa [dist_eq_norm] using hy) i

theorem convolution_iff (μ:ι→Measure G) [∀ i,IsFiniteMeasure (μ i)] {M:ℝ} (hM:0 ≤ M)
    (hm:∀ i,(μ i).real univ ≤ M) :
    (∀ f:G→ℝ,Measurable f → (∃ B:ℝ,∀ x,|f x| ≤ B) → Equicontinuous (fun i=>conv (μ i) f)) ↔
    (∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) 0) := by
  constructor
  · intro h A hA
    have hb : ∀ x,|A.indicator (fun _ : G => (1:ℝ)) x| ≤ 1 := by
      intro x
      by_cases hx:x∈A <;> simp [hx]
    have he := h _ (measurable_const.indicator hA) ⟨1,hb⟩ (0:G)
    simpa only [funext (conv_indicator _ hA 1),mul_one] using he
  · rintro hs f hf ⟨B,hB⟩ x
    exact bounded_equi μ hM hm (fun A hA=>mass_equi_all μ hs A hA x) hf hB

abbrev Space (n:ℕ) := EuclideanSpace ℝ (Fin n)

theorem abs_cont {n:ℕ} (μ:Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (hs:∀ A:Set (EuclideanSpace ℝ (Fin n)),MeasurableSet A → Continuous (mass μ A)) :
    μ ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  let D:Set (Space n) := (fun z=>-z) ⁻¹' A
  have hD:MeasurableSet D:=hA.preimage measurable_neg
  have hn : volume D=0 :=
    ((Measure.measurePreserving_neg (volume : Measure (Space n))).measure_preimage hA.nullMeasurableSet).trans hzero
  have hae : ∀ᵐ x ∂(volume:Measure (Space n)),∀ᵐ z ∂μ,x-z∉D := by
    apply (Measure.ae_ae_comm (hD.preimage (measurable_fst.sub measurable_snd)).compl).mpr
    apply ae_of_all
    intro z
    rw [ae_iff]
    simp only [not_not]
    exact ((measurePreserving_sub_right (volume:Measure (Space n)) z).measure_preimage hD.nullMeasurableSet).trans hn
  have he : mass μ D =ᵐ[volume] fun _=>0 := by
    filter_upwards [hae] with x hx
    change ∀ᵐ z ∂μ,x-z∉D at hx
    rw [ae_iff] at hx
    simp only [not_not] at hx
    change (μ ((fun z=>x-z) ⁻¹' D)).toReal = 0
    rw [show μ ((fun z=>x-z) ⁻¹' D)=0 from hx]
    rfl
  have hall:=congrFun (Measure.eq_of_ae_eq he (hs D hD) continuous_const) (0:Space n)
  have heq : (fun z:Space n=>0-z) ⁻¹' D=A := by ext z;simp [D]
  change (μ ((fun z:Space n=>0-z) ⁻¹' D)).toReal=0 at hall
  rw [heq,ENNReal.toReal_eq_zero_iff] at hall
  exact hall.resolve_right (measure_ne_top μ _)

end ConvolutionTests
end

theorem OMA.solution : type_of% @OMA.S_mo_476420.main := by
  intro n ι μ hμ M hM hm
  refine ⟨ConvolutionTests.convolution_iff μ hM hm,?_⟩
  intro hs i
  apply ConvolutionTests.abs_cont (μ i)
  intro A hA
  have he : Equicontinuous (fun j=>ConvolutionTests.mass (μ j) A) :=
    ConvolutionTests.mass_equi_all μ hs A hA
  exact he.continuous i

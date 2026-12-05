import OMAStatements.S_mo_388805

/-!
# Subdifferentiability can be dense and null on a compact convex Banach-space domain

Source: e.lipnowski, https://mathoverflow.net/questions/388805 (CC BY-SA 4.0).
The density theorem mentioned in the question is due to A. Brøndsted and
R. T. Rockafellar, Proc. Amer. Math. Soc. 16 (1965), 605–611.
Formalization: @thomasharvey94.

In real ℓ¹ take a positive box of widths 2⁻ⁿ/(n+1). On the box the objective
is the sum of the coordinates weighted by n+1, and it is +∞ elsewhere.
The set of subdifferentiability points is exactly the finitely supported
part of the box. It is dense and has measure zero for the full-support
product of the uniform measures on the coordinate intervals.
-/

section
namespace SubgradientCube
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

abbrev E := lp (fun _:ℕ=>ℝ) 1
abbrev UnitI := Icc (0:ℝ) 1
abbrev Cube := ℕ→UnitI
noncomputable instance : MeasurableSpace E := borel E
instance : BorelSpace E := ⟨rfl⟩

noncomputable def weight (n:ℕ) : ℝ := (1/2:ℝ)^n
noncomputable def width (n:ℕ) : ℝ := weight n/(n+1)
noncomputable def coord (n:ℕ) : E→L[ℝ]ℝ := lp.evalCLM ℝ (fun _:ℕ=>ℝ) 1 n
noncomputable def axis (n:ℕ) : ℝ→L[ℝ]E := lp.singleContinuousLinearMap ℝ (fun _:ℕ=>ℝ) 1 n
noncomputable def point (u:Cube) : E := ∑' n, axis n (width n*(u n:ℝ))
noncomputable def cost (u:Cube) : ℝ := ∑' n,weight n*(u n:ℝ)
noncomputable def value (x:E) : ℝ := ∑' n:ℕ,((n:ℝ)+1)*x n
def box : Set E := range point

theorem weight_pos (n:ℕ) : 0<weight n := by unfold weight;positivity
theorem width_pos (n:ℕ) : 0<width n := by unfold width;exact div_pos (weight_pos _) (by positivity)
theorem width_le (n:ℕ) : width n≤weight n := by
  apply div_le_self (weight_pos _).le
  linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem summable_weight : Summable weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
@[simp] theorem coord_apply (n:ℕ) (z:E) : coord n z=z n := rfl
@[simp] theorem axis_norm (n:ℕ) (y:ℝ) : ‖axis n y‖=‖y‖ := by
  rw [axis,lp.singleContinuousLinearMap_apply,lp.norm_single (by norm_num : (0:ℝ≥0∞)<1)]
@[simp] theorem axis_coord (n j:ℕ) (y:ℝ) : axis n y j=if j=n then y else 0 := by
  simp [axis,lp.single_apply,Pi.single_apply]

theorem axis_bound (u:Cube) (n:ℕ) : ‖axis n (width n*(u n:ℝ))‖≤weight n := by
  rw [axis_norm,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (width_pos n).le (u n).2.1)]
  exact (mul_le_of_le_one_right (width_pos n).le (u n).2.2).trans (width_le _)
theorem cost_bound (u:Cube) (n:ℕ) : ‖weight n*(u n:ℝ)‖≤weight n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos n).le (u n).2.1)]
  exact mul_le_of_le_one_right (weight_pos n).le (u n).2.2
theorem sum_point (u:Cube) : Summable (fun n=>axis n (width n*(u n:ℝ))) :=
  Summable.of_norm_bounded summable_weight (axis_bound u)
theorem sum_cost (u:Cube) : Summable (fun n=>weight n*(u n:ℝ)) :=
  Summable.of_norm_bounded summable_weight (cost_bound u)
theorem continuous_point : Continuous point := continuous_tsum
  (fun n=>(axis n).continuous.comp (continuous_const.mul (continuous_subtype_val.comp (continuous_apply n))))
  summable_weight (fun n u=>axis_bound u n)
theorem continuous_cost : Continuous cost := continuous_tsum
  (fun n=>continuous_const.mul (continuous_subtype_val.comp (continuous_apply n))) summable_weight
  (fun n u=>cost_bound u n)
@[simp] theorem point_coord (u:Cube) (j:ℕ) : point u j=width j*(u j:ℝ) := by
  change coord j (∑' n,axis n (width n*(u n:ℝ)))=_
  rw [(coord j).map_tsum (sum_point u)]
  simp
theorem point_injective : Function.Injective point := by
  intro u v huv
  funext n
  apply Subtype.ext
  have h:=congrArg (fun z:E=>z n) huv
  simpa [(width_pos n).ne'] using h
@[simp] theorem value_point (u:Cube) : value (point u)=cost u := by
  unfold value cost
  apply tsum_congr
  intro n
  rw [point_coord,width]
  field_simp
theorem box_compact : IsCompact box := isCompact_range continuous_point
theorem closed_sublevel (r:ℝ) : IsClosed {x:E | x∈box ∧ value x≤r} := by
  have he : {x:E | x∈box ∧ value x≤r}=point '' (cost ⁻¹' Iic r) := by
    ext x
    constructor
    · rintro ⟨⟨u,rfl⟩,h⟩
      exact ⟨u,show cost u≤r by simpa using h,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,rfl⟩,by simpa using hu⟩
  rw [he]
  exact (((isClosed_Iic.preimage continuous_cost).isCompact).image continuous_point).isClosed

end SubgradientCube
end

section
namespace SubgradientCube
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

def HasSupport (x:E) : Prop := ∃ L:E→L[ℝ]ℝ, ∀ y∈box,value x+L (y-x)≤value y
def EventuallyZero (x:E) : Prop := ∃ N:ℕ,∀ n≥N, x n=0
def erase (u:Cube) (n:ℕ) : Cube := Function.update u n 0

theorem erase_cost (u:Cube) (n:ℕ) : cost (erase u n)-cost u= -weight n*(u n:ℝ) := by
  rw [cost,cost,←(sum_cost (erase u n)).tsum_sub (sum_cost u),tsum_eq_single n]
  · simp [erase]
  · intro j hj;simp [erase,hj]
theorem erase_point (u:Cube) (n:ℕ) : point (erase u n)-point u=axis n (-point u n) := by
  ext j
  by_cases hj:j=n
  · subst j;simp [erase]
  · simp [erase,hj]

theorem coordinate_bound (u:Cube) (L:E→L[ℝ]ℝ) (hL:∀ y∈box,value (point u)+L (y-point u)≤value y)
    (n:ℕ) (hn:point u n≠0) : (n:ℝ)+1≤‖L‖ := by
  have h := hL (point (erase u n)) ⟨_,rfl⟩
  rw [value_point,value_point,erase_point] at h
  have hsc (t:ℝ) : L (axis n t)=t*L (axis n 1) := by
    simpa [smul_eq_mul] using (L.comp (axis n)).map_smul t (1:ℝ)
  rw [hsc] at h
  have he : ((n:ℝ)+1)*point u n=weight n*(u n:ℝ) := by rw [point_coord,width];field_simp
  have hp : 0<point u n := lt_of_le_of_ne (by rw [point_coord];exact mul_nonneg (width_pos _).le (u n).2.1) hn.symm
  have hall : (n:ℝ)+1 ≤ L (axis n 1) := by
    apply le_of_mul_le_mul_right (a:=point u n) _ hp
    linarith [erase_cost u n,he]
  apply hall.trans
  apply (le_abs_self _).trans
  simpa using L.le_opNorm (axis n 1)

theorem support_iff_eventuallyZero (u:Cube) : HasSupport (point u) ↔ EventuallyZero (point u) := by
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨N,hN⟩:=exists_nat_gt ‖L‖
    refine ⟨N,fun n hn=>?_⟩
    by_contra h
    have := coordinate_bound u L hL n h
    have hh : (N:ℝ)≤n := by exact_mod_cast hn
    linarith
  · rintro ⟨N,hN⟩
    let L:E→L[ℝ]ℝ := ∑ n∈Finset.range N, ((n:ℝ)+1) • coord n
    have action (z:E) : L z=∑ n∈Finset.range N,((n:ℝ)+1)*z n := by simp [L,smul_eq_mul]
    have summ (v:Cube) : Summable (fun n:ℕ => ((n:ℝ)+1)*point v n) := by
      apply (sum_cost v).congr
      intro n;rw [point_coord,width];field_simp
    have htr : value (point u)=L (point u) := by
      rw [value,action]
      apply tsum_eq_sum
      intro n hn
      rw [hN n (by simpa using hn),mul_zero]
    refine ⟨L,?_⟩
    rintro _ ⟨v,rfl⟩
    rw [map_sub,htr,add_sub_cancel]
    rw [action,value]
    exact (summ v).sum_le_tsum _ (fun n _=>mul_nonneg (by positivity) (by rw [point_coord];exact mul_nonneg (width_pos n).le (v n).2.1))

end SubgradientCube
end

section
namespace SubgradientCube
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

noncomputable def energy (x:E) : WithTop ℝ := by
  classical
  exact if x∈box then (value x:WithTop ℝ) else ⊤

theorem energy_sublevel (x:E) (r:ℝ) : energy x≤(r:WithTop ℝ) ↔ x∈box ∧ value x≤r := by
  classical
  by_cases hx:x∈box <;> simp [energy,hx]
theorem energy_domain (x:E) : energy x≠⊤ ↔ x∈box := by
  classical
  by_cases hx:x∈box <;> simp [energy,hx]

def SubdifferentiableAt (x:E) : Prop :=
  ∃ r:ℝ, energy x=(r:WithTop ℝ) ∧ ∃ L:E→L[ℝ]ℝ,
    ∀ y, ((r+L (y-x):ℝ):WithTop ℝ)≤energy y

theorem subdifferentiable_iff (x:E) : SubdifferentiableAt x ↔ x∈box ∧ HasSupport x := by
  classical
  constructor
  · rintro ⟨r,hr,L,hL⟩
    have hx : x∈box := (energy_domain _).mp (hr ▸ WithTop.coe_ne_top)
    have hv : value x=r := by simpa [energy,hx] using hr
    refine ⟨hx,L,fun y hy=>?_⟩
    simpa only [energy,if_pos hy,WithTop.coe_le_coe,hv] using hL y
  · rintro ⟨hx,L,hL⟩
    refine ⟨value x,by simp [energy,hx],L,fun y=>?_⟩
    by_cases hy:y∈box
    · simpa only [energy,if_pos hy,WithTop.coe_le_coe] using hL y hy
    · simp [energy,hy]
theorem lower_semicontinuous : LowerSemicontinuous energy := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro t
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    have he : energy ⁻¹' Iic (r:WithTop ℝ)={x:E|x∈box ∧ value x≤r} := by ext x;exact energy_sublevel x r
    rw [he]
    exact closed_sublevel r

def mix (u v:Cube) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b=1) : Cube := fun n =>
  ⟨a*(u n:ℝ)+b*(v n:ℝ),add_nonneg (mul_nonneg ha (u n).2.1) (mul_nonneg hb (v n).2.1),
    by linarith [mul_le_of_le_one_right ha (u n).2.2,mul_le_of_le_one_right hb (v n).2.2]⟩

theorem point_mix (u v:Cube) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b=1) :
    point (mix u v ha hb hab)=a • point u+b • point v := by
  ext n
  change point (mix u v ha hb hab) n=a*point u n+b*point v n
  simp [mix]
  ring
theorem cost_mix (u v:Cube) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b=1) :
    cost (mix u v ha hb hab)=a*cost u+b*cost v := by
  unfold cost
  rw [←tsum_mul_left,←tsum_mul_left,←((sum_cost u).mul_left a).tsum_add ((sum_cost v).mul_left b)]
  apply tsum_congr
  intro n
  dsimp [mix]
  ring

theorem epigraph_convex : Convex ℝ {p:E×ℝ|energy p.1≤(p.2:WithTop ℝ)} := by
  rintro ⟨x,r⟩ hx ⟨y,s⟩ hy a b ha hb hab
  obtain ⟨⟨u,rfl⟩,hu⟩ := (energy_sublevel x r).mp hx
  obtain ⟨⟨v,rfl⟩,hv⟩ := (energy_sublevel y s).mp hy
  change energy (a • point u+b • point v) ≤ ((a*r+b*s:ℝ):WithTop ℝ)
  rw [←point_mix u v ha hb hab,energy_sublevel]
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [value_point,cost_mix]
  rw [value_point] at hu hv
  exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

def trunc (N:ℕ) (u:Cube) : Cube := fun n => if n<N then u n else 0
theorem support_dense : box ⊆ closure {z:E|z∈box ∧ HasSupport z} := by
  rintro z ⟨u,rfl⟩
  have ht : Tendsto (fun N=>trunc N u) atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro n
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop n] with N hN
    simp [trunc,hN]
  apply mem_closure_of_tendsto (continuous_point.continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro N
  refine ⟨⟨_,rfl⟩,(support_iff_eventuallyZero _).mpr ⟨N,fun n hn=>?_⟩⟩
  simp [trunc,not_lt.mpr hn]

end SubgradientCube
end

section
namespace SubgradientCube
open MeasureTheory Measure Set Filter
open scoped Topology NNReal ENNReal unitInterval

noncomputable def cubeLaw : Measure Cube := Measure.infinitePi (fun _:ℕ=>(volume:Measure UnitI))
noncomputable def boxLaw : Measure E := cubeLaw.map point
instance : IsProbabilityMeasure cubeLaw := by unfold cubeLaw;infer_instance
instance : IsProbabilityMeasure boxLaw := isProbabilityMeasure_map continuous_point.measurable.aemeasurable

theorem unit_open_pos {U:Set UnitI} (ho:IsOpen U) (hn:U.Nonempty) : 0 < volume U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨x,hx⟩:=hn
  have hc : (x:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)];exact x.2
  have hmeet := mem_closure_iff.mp hc V hV hx
  rw [unitInterval.volume_apply]
  apply lt_of_lt_of_le ((hV.inter isOpen_Ioo).measure_pos volume hmeet) (measure_mono ?_)
  rintro y ⟨hy,hI⟩
  exact ⟨⟨y,Ioo_subset_Icc_self hI⟩,hy,rfl⟩

theorem cube_open_pos {U:Set Cube} (ho:IsOpen U) (hn:U.Nonempty) : 0<cubeLaw U := by
  obtain ⟨u,hu⟩:=hn
  obtain ⟨s,V,hV,hsub⟩:=isOpen_pi_iff.mp ho u hu
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [cubeLaw,Measure.infinitePi_pi _ (fun i hi=>(hV i hi).1.measurableSet)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i hi=>(unit_open_pos (hV i hi).1 ⟨_,(hV i hi).2⟩).ne'))

theorem box_open_pos {U:Set E} (ho:IsOpen U) (hn:(U∩box).Nonempty) : 0<boxLaw U := by
  obtain ⟨_,hx,⟨u,rfl⟩⟩:=hn
  rw [boxLaw,Measure.map_apply continuous_point.measurable ho.measurableSet]
  exact cube_open_pos (ho.preimage continuous_point) ⟨u,hx⟩
theorem box_full : boxLaw box=1 := by
  rw [boxLaw,Measure.map_apply continuous_point.measurable box_compact.isClosed.measurableSet]
  simp [box]

theorem meas_eventuallyZero : MeasurableSet {z:E|EventuallyZero z} := by
  have he : {z:E|EventuallyZero z}=⋃ N:ℕ,⋂ n:ℕ,⋂ (_:N≤n),{z:E|coord n z=0} := by ext;simp [EventuallyZero]
  rw [he]
  exact MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=>(isClosed_eq (coord n).continuous continuous_const).measurableSet

theorem ae_positive_coordinates : ∀ᵐ u ∂cubeLaw,∀ n:ℕ,u n≠0 := by
  apply ae_all_iff.mpr
  intro n
  have he := (measurePreserving_eval_infinitePi (fun _:ℕ=>(volume:Measure UnitI)) n).quasiMeasurePreserving
  have hz : ∀ᵐ y ∂(volume:Measure UnitI),y≠0 := by simp [ae_iff]
  exact he.ae hz

theorem null_subgradients : boxLaw {z:E|z∈box ∧ HasSupport z}=0 := by
  have he : {z:E|z∈box ∧ HasSupport z}=box ∩ {z:E|EventuallyZero z} := by
    ext x
    by_cases hx:x∈box
    · obtain ⟨u,rfl⟩:=hx
      simp [show point u∈box from ⟨_,rfl⟩,support_iff_eventuallyZero]
    · simp [hx]
  rw [he,boxLaw,Measure.map_apply continuous_point.measurable (box_compact.isClosed.measurableSet.inter meas_eventuallyZero)]
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_positive_coordinates] with u hu
  rintro ⟨_,N,hN⟩
  have h := hN N le_rfl
  rw [point_coord] at h
  exact hu N (Subtype.ext (by simpa [(width_pos N).ne'] using h))

end SubgradientCube
end

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_388805.main := by
  change SubgradientCube.box.Nonempty ∧ _
  have hs : {x:SubgradientCube.E | SubgradientCube.SubdifferentiableAt x} =
      {x:SubgradientCube.E | x∈SubgradientCube.box ∧ SubgradientCube.HasSupport x} :=
    Set.ext SubgradientCube.subdifferentiable_iff
  refine ⟨Set.range_nonempty _,SubgradientCube.box_compact,SubgradientCube.energy_domain,
    SubgradientCube.lower_semicontinuous,SubgradientCube.epigraph_convex,?_,?_,
    (inferInstance : IsProbabilityMeasure SubgradientCube.boxLaw),SubgradientCube.box_full,
    fun _ => SubgradientCube.box_open_pos,?_⟩
  · intro x
    change SubgradientCube.SubdifferentiableAt x ↔ _
    rw [SubgradientCube.subdifferentiable_iff]
    change (_ ∧ _) ↔ x∈SubgradientCube.box ∧ SubgradientCube.EventuallyZero x
    by_cases hx:x∈SubgradientCube.box
    · obtain ⟨u,rfl⟩:=hx
      rw [SubgradientCube.support_iff_eventuallyZero]
    · simp [hx]
  · change SubgradientCube.box ⊆ closure {x | SubgradientCube.SubdifferentiableAt x}
    rw [hs]
    exact SubgradientCube.support_dense
  · change SubgradientCube.boxLaw {x | SubgradientCube.SubdifferentiableAt x}=0
    rw [hs]
    exact SubgradientCube.null_subgradients

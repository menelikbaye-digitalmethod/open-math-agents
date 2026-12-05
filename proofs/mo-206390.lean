import OMAStatements.S_mo_206390

open OMA.S_mo_206390 MeasureTheory Set Filter Topology
open scoped ENNReal
namespace AtomlessMultiplier

variable {X:Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {μ:Measure X} [NullSingletonClass μ]
private theorem splits (s:Set X) (hs:MeasurableSet s) (hpos:0<μ s) :
    ∃ t⊆s,MeasurableSet t ∧ 0<μ t ∧ 0<μ (s\t) := by
  let ν := μ.restrict s
  have hn : 0<ν univ := by simpa [ν] using hpos
  obtain ⟨p,_,hp⟩ := ν.nonempty_inter_support_of_pos hn
  have hn' : 0<ν ({p}ᶜ) := by
    have H : ν (univ\{p})=ν univ := measure_diff_null (measure_singleton p)
    rw [show ({p}ᶜ:Set X)=univ\{p} by ext y; simp,H]
    exact hn
  obtain ⟨q,hq',hq⟩ := ν.nonempty_inter_support_of_pos hn'
  have hne : p≠q := fun h => hq' h.symm
  obtain ⟨U,W,hU,hW,hpU,hqW,hdis⟩ := t2_separation hne
  have hu := (Measure.mem_support_iff_forall p).mp hp U (hU.mem_nhds hpU)
  have hw := (Measure.mem_support_iff_forall q).mp hq W (hW.mem_nhds hqW)
  rw [show ν=μ.restrict s from rfl,Measure.restrict_apply hU.measurableSet] at hu
  rw [show ν=μ.restrict s from rfl,Measure.restrict_apply hW.measurableSet] at hw
  refine ⟨U∩s,inter_subset_right,hU.measurableSet.inter hs,hu,hw.trans_le (measure_mono ?_)⟩
  exact fun z hz => ⟨hz.2,fun hh => Set.disjoint_left.mp hdis hh.1 hz.1⟩

private theorem pieces (s:Set X) (hs:MeasurableSet s) (hpos:0<μ s) :
    ∃ t:ℕ→Set X,(∀ i,MeasurableSet (t i)) ∧ (∀ i,t i⊆s) ∧
      ∀ i j:ℕ,i<j → 0<μ (t i\t j) := by
  classical
  let P := {u:Set X // MeasurableSet u ∧ 0<μ u}
  have step (p:P) := splits p.val p.property.1 p.property.2
  let next (p:P) : P := ⟨(step p).choose,(step p).choose_spec.2.1,(step p).choose_spec.2.2.1⟩
  let a : ℕ→P := Nat.rec ⟨s,hs,hpos⟩ (fun _ p => next p)
  let t (i:ℕ) := (a i).val
  have dec : Antitone t := antitone_nat_of_succ_le (fun i => (step (a i)).choose_spec.1)
  exact ⟨t,fun i => (a i).property.1,fun i => dec (Nat.zero_le i),fun i j h =>
    (step (a i)).choose_spec.2.2.2.trans_le (measure_mono (Set.diff_subset_diff_right (dec h)))⟩

private theorem norm_upper (f:Linf μ) (r:ℝ) (hr:0≤r) (h:∀ᵐ x ∂μ,‖f x‖≤r) : ‖f‖≤r := by
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)).trans
    (by rw [ENNReal.toReal_ofReal hr])
private theorem norm_ae (f:Linf μ) : ∀ᵐ x ∂μ,‖f x‖≤‖f‖ := by
  have h := ae_le_lpNorm_exponent_top (Lp.memLp f)
  rwa [← toReal_eLpNorm (Lp.aestronglyMeasurable f)] at h

private theorem point_mul (f g:Linf μ) : (mulOp μ f g : Linf μ) =ᵐ[μ] fun x => f x*g x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g

private noncomputable def ind (s:Set X) (h:MeasurableSet s) : Linf μ :=
  (memLp_top_of_bound ((stronglyMeasurable_const (b:=(1:ℝ))).indicator h).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by
      by_cases hx:x∈s <;> simp [hx]))).toLp _
private theorem ind_ae (s:Set X) (h:MeasurableSet s) :
    (ind (μ:=μ) s h : Linf μ) =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) := MemLp.coeFn_toLp _
private theorem upper_ind (s:Set X) (h:MeasurableSet s) : ‖ind (μ:=μ) s h‖≤1 := by
  apply norm_upper _ 1 zero_le_one
  filter_upwards [ind_ae (μ:=μ) s h] with x he
  rw [he]; by_cases hx:x∈s <;> simp [hx]

private theorem diff_ind (s t:Set X) (hs:MeasurableSet s) (ht:MeasurableSet t) :
    ‖ind (μ:=μ) s hs-ind t ht‖≤1 := by
  apply norm_upper _ 1 zero_le_one
  filter_upwards [Lp.coeFn_sub (ind (μ:=μ) s hs) (ind t ht),ind_ae (μ:=μ) s hs,ind_ae (μ:=μ) t ht] with x h a b
  rw [h]; change ‖ind s hs x-ind t ht x‖≤1
  rw [a,b]; by_cases hx:x∈s <;> by_cases hy:x∈t <;> simp [hx,hy]

private theorem separated (f:Linf μ) {r:ℝ} {s t:Set X} (hs:MeasurableSet s) (ht:MeasurableSet t)
    (hp:0<μ (s\t)) (hl:∀ x∈s,r<‖f x‖) :
    r≤‖mulOp μ f (ind s hs-ind t ht)‖ := by
  let z := ind (μ:=μ) s hs-ind t ht
  have h : ∀ᵐ x ∂μ,x∈s\t → r≤‖mulOp μ f z‖ := by
    filter_upwards [norm_ae (mulOp μ f z),point_mul f z,Lp.coeFn_sub (ind (μ:=μ) s hs) (ind t ht),
      ind_ae (μ:=μ) s hs,ind_ae (μ:=μ) t ht] with x H M S a b
    intro hx
    apply (hl x hx.1).le.trans
    have e : z x=1 := by simpa [z,Pi.sub_apply,a,b,hx.1,hx.2] using S
    simpa only [M,e,mul_one] using H
  by_contra hn
  have hnull : ∀ᵐ x ∂μ,x∉s\t := h.mono (fun _ h hx => hn (h hx))
  exact hp.ne' (by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hnull)
private theorem essential (f:Linf μ) (K:Linf μ→L[ℝ]Linf μ) (hK:IsCompactOperator K) :
    ‖f‖≤‖mulOp μ f-K‖ := by
  classical
  by_contra! h
  obtain ⟨r,h1,h2⟩ := exists_between h
  let s := {x:X | r<‖f x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm
  have hp : 0<μ s := by
    by_contra! hn
    have H : ∀ᵐ x ∂μ,‖f x‖≤r := by
      rw [ae_iff]
      simpa only [not_le,s] using (nonpos_iff_eq_zero.mp hn)
    exact h2.not_ge (norm_upper _ _ ((norm_nonneg _).trans h1.le) H)
  obtain ⟨t,mt,sub,gap⟩ := pieces s hs hp
  let e (i:ℕ) : Linf μ := ind (t i) (mt i)
  obtain ⟨C,hC,inc⟩ := (isCompactOperator_iff_image_closedBall_subset_compact K.toLinearMap zero_lt_one).mp hK
  obtain ⟨v,_,φ,hφ,hv⟩ := hC.tendsto_subseq (x:=fun i => K (e i))
    (fun i => inc ⟨e i,by simpa [e] using upper_ind (μ:=μ) (t i) (mt i),rfl⟩)
  have hc := Metric.cauchySeq_iff.mp hv.cauchySeq (r-‖mulOp μ f-K‖) (sub_pos.mpr h1)
  obtain ⟨N,hN⟩ := hc
  let i := φ N; let j := φ (N+1)
  have hd : ‖K (e i)-K (e j)‖<r-‖mulOp μ f-K‖ := by
    simpa only [dist_eq_norm,Function.comp_apply] using hN N le_rfl (N+1) (Nat.le_succ N)
  have hsep := separated f (mt i) (mt j) (gap i j (hφ (Nat.lt_succ_self N)))
    (fun x hx => sub i hx)
  let z := e i-e j
  have hsep' : r≤‖mulOp μ f z‖ := hsep
  have hz : ‖z‖≤1 := diff_ind _ _ _ _
  have E : mulOp μ f z=(mulOp μ f-K) z+K z := by simp
  have W := (mulOp μ f-K).le_opNorm z
  have V := mul_le_mul_of_nonneg_left hz (norm_nonneg (mulOp μ f-K))
  have Z := norm_add_le ((mulOp μ f-K) z) (K z)
  rw [← E] at Z
  change ‖K (e i)-K (e j)‖<r-‖mulOp μ f-K‖ at hd
  have R : K z=K (e i)-K (e j) := map_sub K _ _
  rw [R] at Z
  linarith

private theorem nuclear_compact {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {L:Y→L[ℝ]Y} (h:nuclear L) : IsCompactOperator L := by
  obtain ⟨a,v,_,hs⟩ := h
  have H (i:ℕ) : IsCompactOperator ((a i).smulRight (v i)) :=
    (isCompactOperator_of_locallyCompactSpace_dom (a i)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (v i))
  apply isClosed_setOfPred_isCompactOperator.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero (M₁:=Y) (M₂:=Y))
  | insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact (H j).add ih

private theorem nzero {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    nuclear (0:Y→L[ℝ]Y) := by
  refine ⟨0,0,?_,?_⟩ <;> simp
end AtomlessMultiplier
open AtomlessMultiplier

theorem OMA.solution : type_of% @OMA.S_mo_206390.main := by
  intro X _ _ _ _ μ _
  constructor
  · intro f
    have H := essential f
    have hc : IsCompactOperator (mulOp μ f) ↔ f=0 := by
      constructor
      · intro h
        have h0 := H _ h
        simpa using h0
      · rintro rfl; simpa using (isCompactOperator_zero (M₁:=Linf μ) (M₂:=Linf μ))
    refine ⟨H,hc,fun h => hc.mp (nuclear_compact h),?_⟩
    rintro rfl; rw [map_zero]; exact nzero
  · intro _
    let B := ContinuousLinearMap.mul ℝ ℝ
    let u := Lp.const (1:ℝ≥0∞) μ (1:ℝ)
    let τ := B.lpPairing μ 1 ∞ u
    have H (f:Linf μ) : τ f=∫ x,f x ∂μ := by
      rw [show τ f=∫ x,B (u x) (f x) ∂μ from B.lpPairing_eq_integral u f]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p:=1) (μ:=μ) (c:=(1:ℝ))] with x hx
      change u x*f x=f x
      change u x=1 at hx
      rw [hx,one_mul]
    refine ⟨τ,H,fun f hp => H f ▸ integral_nonneg_of_ae hp,?_⟩
    intro f g
    rw [H,H]
    apply integral_congr_ae
    filter_upwards [point_mul f g,point_mul g f] with x h j
    rw [h,j,mul_comm]

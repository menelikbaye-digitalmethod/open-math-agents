import OMAStatements.S_mo_417656
import Mathlib

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace OMA.P_mo_417656

open OMA.S_mo_417656

private theorem eventually_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε :=
  self_mem_nhdsWithin

private theorem joint_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (ν : Measure ℝ) :
    AEMeasurable (fun p : Ω × ℝ => W p.2.toNNReal p.1) (P.prod ν) := by
  classical
  let hId : StronglyMeasurable (id : ℝ → ℝ) := stronglyMeasurable_id
  let a := hId.approx
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n (p : Ω × ℝ) => W (a n p.2).toNNReal p.1) ?_ ?_
  · intro n
    let h (s : (a n).range) := hW.aemeasurable (s.val.toNNReal)
    let F (p : Ω × (a n).range) := (h p.2).mk (W p.2.val.toNNReal) p.1
    have hF : Measurable F :=
      measurable_from_prod_countable_left (fun s => (h s).measurable_mk)
    let lift (p : Ω × ℝ) : Ω × (a n).range :=
      (p.1, ⟨a n p.2, SimpleFunc.mem_range_self _ _⟩)
    have hlift : Measurable lift :=
      measurable_fst.prodMk (((a n).measurable.comp measurable_snd).subtype_mk)
    have hagree : ∀ᵐ ω ∂P, ∀ s : (a n).range,
        W s.val.toNNReal ω = (h s).mk (W s.val.toNNReal) ω :=
      ae_all_iff.2 (fun s => (h s).ae_eq_mk)
    refine (hF.comp hlift).aemeasurable.congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hagree]
      with p hp
    exact (hp (lift p).2).symm
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hW.cont]
      with p hp
    exact ((hp.comp continuous_real_toNNReal).tendsto p.2).comp (hId.tendsto_approx p.2)

private theorem occupation_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {X₀ : Ω → ℝ}
    (hX₀ : Measurable X₀) {g : ℝ≥0 → ℝ} (hg : Measurable g) (t : ℝ) :
    AEMeasurable (occupation X₀ W g t) P := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 t)
  have hbase : AEMeasurable (fun p : Ω × ℝ => X₀ p.1 + W p.2.toNNReal p.1 - 1)
      (P.prod ν) :=
    ((hX₀.comp measurable_fst).aemeasurable.add (joint_aemeasurable hW ν)).sub
      aemeasurable_const
  have hsecond : Measurable (fun p : Ω × ℝ => g p.2.toNNReal) :=
    hg.comp (continuous_real_toNNReal.measurable.comp measurable_snd)
  have hterm : AEMeasurable
      (fun p : Ω × ℝ => max (-(X₀ p.1 + W p.2.toNNReal p.1 - 1 + g p.2.toNNReal)) 0)
      (P.prod ν) :=
    (hbase.add hsecond.aemeasurable).neg.max aemeasurable_const
  exact hterm.aestronglyMeasurable.integral_prod_right'.aemeasurable

private theorem occupation_nonneg {Ω : Type*} (X₀ : Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (g : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ occupation X₀ W g t ω :=
  integral_nonneg (fun _ => le_max_right _ _)

private theorem occupation_limit {Ω : Type*} (X₀ : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (fε : ℝ → ℝ≥0 → ℝ) (f : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω)
    (hpath : Continuous (fun s => W s ω))
    (hfe : ∀ ε > 0, Measurable (fε ε)) (hf : Measurable f)
    (hne : ∀ ε > 0, ∀ s, 0 ≤ fε ε s) (hn : ∀ s, 0 ≤ f s)
    (hl : ∀ s, Tendsto (fun ε => fε ε s) (𝓝[>] 0) (𝓝 (f s))) :
    Tendsto (fun ε => occupation X₀ W (fε ε) t ω) (𝓝[>] 0)
        (𝓝 (occupation X₀ W f t ω)) ∧
      (occupation X₀ W f t ω = 0 → ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
        0 ≤ X₀ ω + W s.toNNReal ω - 1 + f s.toNNReal) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 t)
  let b (s : ℝ) := X₀ ω + W s.toNNReal ω - 1
  let G (g : ℝ≥0 → ℝ) (s : ℝ) := max (-(b s + g s.toNNReal)) 0
  have hb : Continuous b := (continuous_const.add (hpath.comp continuous_real_toNNReal)).sub
    continuous_const
  have hdom : Integrable (G (fun _ => 0)) ν := by
    apply ContinuousOn.integrableOn_Icc
    simpa [G] using (hb.neg.max continuous_const).continuousOn
  have hG_nonneg (g : ℝ≥0 → ℝ) (s : ℝ) : 0 ≤ G g s := le_max_right _ _
  have hG_meas (g : ℝ≥0 → ℝ) (hg : Measurable g) : Measurable (G g) :=
    (hb.measurable.add (hg.comp continuous_real_toNNReal.measurable)).neg.max measurable_const
  have hG_mono {g g' : ℝ≥0 → ℝ} (h : ∀ s, g s ≤ g' s) (s : ℝ) : G g' s ≤ G g s :=
    max_le_max (neg_le_neg (add_le_add_right (h _) _)) le_rfl
  have hnorm {g : ℝ≥0 → ℝ} (hg : ∀ s, 0 ≤ g s) (s : ℝ) :
      ‖G g s‖ ≤ G (fun _ => 0) s := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg g s)]
    exact hG_mono hg s
  have hG_int {g : ℝ≥0 → ℝ} (hgm : Measurable g) (hgn : ∀ s, 0 ≤ g s) :
      Integrable (G g) ν :=
    hdom.mono' (hG_meas g hgm).aestronglyMeasurable (Eventually.of_forall (hnorm hgn))
  constructor
  · refine tendsto_integral_filter_of_dominated_convergence (μ := ν) (G (fun _ => 0))
      (eventually_pos.mono (fun ε hε => (hG_meas _ (hfe ε hε)).aestronglyMeasurable))
      (eventually_pos.mono (fun ε hε => Eventually.of_forall (hnorm (hne ε hε))))
      hdom ?_
    exact Eventually.of_forall fun s =>
      ((tendsto_const_nhds.add (hl s.toNNReal)).neg.max tendsto_const_nhds)
  · intro hzero
    have heq := (integral_eq_zero_iff_of_nonneg (hG_nonneg f) (hG_int hf hn)).mp hzero
    filter_upwards [heq] with s hs
    exact neg_nonpos.mp ((le_max_left _ (0 : ℝ)).trans_eq hs)

private theorem exponential_limit {A : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hzero : a = 0 → A =ᶠ[𝓝[>] 0] fun _ => 0)
    (hl : Tendsto A (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun ε => Real.exp (-(A ε) / ε)) (𝓝[>] 0)
      (𝓝 (if a = 0 then 1 else 0)) := by
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hzero h] with ε hε
    change A ε = 0 at hε
    simp [hε]
  · have hhalf : 0 < a / 2 := div_pos (lt_of_le_of_ne ha (Ne.symm h)) (by norm_num)
    have hlim : Tendsto (fun ε : ℝ => Real.exp (-(a / 2) / ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atBot.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hhalf))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall (fun ε => (Real.exp_pos _).le)) ?_
    filter_upwards [eventually_pos, hl.eventually (Ioi_mem_nhds (by linarith : a / 2 < a))]
      with ε hε hc
    have hc' : a / 2 < A ε := hc
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hc'.le) hε.le)

private theorem eventual_pos_on_compact {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsCompact K) {g : ℝ → T → ℝ} {l : T → ℝ}
    (hc : ∀ ε > 0, Continuous (g ε))
    (hm : ∀ s, AntitoneOn (fun ε => g ε s) (Ioi 0))
    (hl : ∀ s, Tendsto (fun ε => g ε s) (𝓝[>] 0) (𝓝 (l s)))
    (hp : ∀ s ∈ K, 0 < l s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ K, 0 < g ε s := by
  classical
  let U (v : Ioi (0 : ℝ)) := {s | 0 < g v s}
  have hU : ∀ v, IsOpen (U v) := fun v => (hc v v.2).isOpen_preimage _ isOpen_Ioi
  have hcover : K ⊆ ⋃ v, U v := by
    intro s hs
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < g ε s :=
      (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
        ((hl s).eventually (Ioi_mem_nhds (hp s hs)))
    obtain ⟨ε, hε, hg⟩ := he.exists
    exact mem_iUnion.2 ⟨⟨ε, hε⟩, hg⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U hU hcover
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ I, ε ∈ Ioo 0 (i : ℝ) :=
    (eventually_all_finset I).2 fun i _ => Ioo_mem_nhdsGT i.2
  filter_upwards [hsmall] with ε hε
  intro s hs
  obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hI hs)
  exact lt_of_lt_of_le hsi (hm s (hε i hi).1 i.2 (hε i hi).2.le)

private theorem null_singleton_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hI : IndepFun U V P) [NullSingletonClass (P.map V)] :
    NullSingletonClass (P.map fun ω => U ω + V ω) := by
  constructor
  intro c
  let D : Set (ℝ × ℝ) := {p | p.1 + p.2 = c}
  have hD : MeasurableSet D := measurableSet_eq_fun (by fun_prop) measurable_const
  change (P.map (U + V)) {c} = 0
  rw [Measure.map_apply_of_aemeasurable (hU.add hV) (measurableSet_singleton c)]
  change P ((fun ω => (U ω, V ω)) ⁻¹' D) = 0
  rw [← Measure.map_apply_of_aemeasurable (hU.prodMk hV) hD,
    hI.map_prod_eq_prod_map_map hU hV]
  apply (Measure.measure_prod_null hD).2
  apply Eventually.of_forall
  intro u
  have hsection : Prod.mk u ⁻¹' D = {c - u} := by
    ext v
    change u + v = c ↔ v = c - u
    constructor <;> intro he <;> linarith
  change (P.map V) (Prod.mk u ⁻¹' D) = 0
  rw [hsection, measure_singleton]

private theorem brownian_shift_no_tie {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hI : IndepFun X₀ (fun ω s => W s ω) P) (δ : ℝ≥0) (hδ : δ ≠ 0)
    {Y : (ℝ≥0 → ℝ) → ℝ} (hY : Measurable Y)
    (hYae : AEMeasurable (fun ω => Y (fun s => W (δ + s) ω - W δ ω)) P) :
    ∀ᵐ ω ∂P, X₀ ω + (Y (fun s => W (δ + s) ω - W δ ω) + W δ ω) ≠ 0 := by
  let Shift (b : ℝ≥0 → ℝ) (s : ℝ≥0) := b (δ + s) - b δ
  let Path (ω : Ω) (s : ℝ≥0) := W s ω
  have hshift : Measurable Shift := by
    apply measurable_pi_lambda
    intro s
    exact (measurable_pi_apply (δ + s)).sub (measurable_pi_apply δ)
  let Z := Y ∘ Shift ∘ Path
  have hZ : AEMeasurable Z P := hYae
  have hZW : IndepFun Z (W δ) P :=
    (hW.indepFun_shift δ).comp hY (measurable_pi_apply (⟨δ, by simp⟩ : Iic δ))
  have hWN : NullSingletonClass (P.map (W δ)) := by
    rw [(hW.hasLaw_eval δ).map_eq]
    exact nullSingletonClass_gaussianReal hδ
  let _ : NullSingletonClass (P.map (W δ)) := hWN
  let _ : NullSingletonClass (P.map (fun ω => Z ω + W δ ω)) :=
    null_singleton_add hZ (hW.aemeasurable δ) hZW
  have hXZ : IndepFun X₀ (fun ω => Z ω + W δ ω) P :=
    hI.comp measurable_id ((hY.comp hshift).add (measurable_pi_apply δ))
  let _ : NullSingletonClass (P.map (fun ω => X₀ ω + (Z ω + W δ ω))) :=
    null_singleton_add hX₀.aemeasurable (hZ.add (hW.aemeasurable δ)) hXZ
  let Q (ω : Ω) := X₀ ω + (Z ω + W δ ω)
  have hQ : AEMeasurable Q P := hX₀.aemeasurable.add (hZ.add (hW.aemeasurable δ))
  have hzero : (P.map Q) {0} = 0 := measure_singleton 0
  rw [Measure.map_apply_of_aemeasurable hQ (measurableSet_singleton _)] at hzero
  rw [ae_iff]
  simpa only [Q, Z, Shift, Path, Function.comp_apply, preimage, mem_singleton_iff, not_not]
    using hzero

private theorem nonneg_of_zero_occupation {b g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : Continuous b) (hg : Antitone g) (hgt : ContinuousAt g t)
    (hae : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), 0 ≤ b s + g s) :
    ∀ s ∈ Icc 0 t, 0 ≤ b s + g s := by
  have interior_nonneg (s : ℝ) (hs₁ : 0 ≤ s) (hs₂ : s < t) : 0 ≤ b s + g s := by
    by_contra! hneg
    obtain ⟨r, hr, hcont⟩ := (Metric.continuousAt_iff.1 (hb.continuousAt (x := s)))
      (-(b s + g s)) (by linarith)
    let u := min t (s + r)
    have hsu : s < u := lt_min hs₂ (by linarith)
    have hzero : (volume : Measure ℝ) {x | ¬ (x ∈ Icc 0 t → 0 ≤ b x + g x)} = 0 :=
      ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hae)
    have hnull : (volume : Measure ℝ) (Ioo s u) = 0 := by
      apply le_antisymm _ bot_le
      change (volume : Measure ℝ) (Ioo s u) ≤ 0
      rw [← hzero]
      apply measure_mono
      intro x hx
      have hxs : s < x := hx.1
      have hxt : x < t := hx.2.trans_le (min_le_left _ _)
      have hxr : x < s + r := hx.2.trans_le (min_le_right _ _)
      have hd : dist x s < r := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxs)]; linarith
      have hh := hcont hd
      rw [Real.dist_eq, abs_lt] at hh
      exact fun hn => (not_lt_of_ge (hn ⟨hs₁.trans hxs.le, hxt.le⟩))
        (by linarith [hg hxs.le])
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  intro s hs
  rcases hs.2.lt_or_eq with hst | hst
  · exact interior_nonneg s hs.1 hst
  · subst s
    have hc := ((hb.continuousAt (x := t)).add hgt).continuousWithinAt (s := Iio t)
    apply ge_of_tendsto (hc : Tendsto (fun s => b s + g s) (𝓝[<] t) (𝓝 (b t + g t)))
    have hmem : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
    exact hmem.mono fun s hs => interior_nonneg s hs.1.le hs.2

private theorem brownian_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hx : ∀ᵐ ω ∂P, 0 < X₀ ω)
    (hI : IndepFun X₀ (fun ω s => W s ω) P)
    (f : ℝ≥0 → ℝ) (hf : Antitone f) (hf0 : f 0 = 1) (t : ℝ) :
    ∀ᵐ ω ∂P, (∀ s ∈ Icc 0 t, 0 ≤ X₀ ω + W s.toNNReal ω - 1 + f s.toNNReal) →
      ∀ s ∈ Icc 0 t, 0 < X₀ ω + W s.toNNReal ω - 1 + f s.toNNReal := by
  let R := Ioi (0 : ℚ)
  let δ (q : R) : ℝ≥0 := (q.val : ℝ).toNNReal
  have hδ (q : R) : (δ q : ℝ) = (q.val : ℝ) :=
    Real.coe_toNNReal _ (by exact_mod_cast q.2.le)
  let D (q : R) := ((range ((↑) : ℚ → ℝ)) ∪ {t}) ∩ Icc (δ q : ℝ) t
  let _ (q : R) : Countable (D q) :=
    (((countable_range _).union (countable_singleton t)).mono inter_subset_left).to_subtype
  let Y (q : R) (a : ℝ≥0 → ℝ) :=
    ⨅ s : D q, a (s.val.toNNReal - δ q) - 1 + f s.val.toNNReal
  have hY (q : R) : Measurable (Y q) :=
    Measurable.iInf fun s =>
      ((measurable_pi_apply (s.val.toNNReal - δ q)).sub measurable_const).add measurable_const
  have hYae (q : R) :
      AEMeasurable (fun ω => Y q (fun s => W (δ q + s) ω - W (δ q) ω)) P :=
    AEMeasurable.iInf fun s =>
      (((hW.aemeasurable _).sub (hW.aemeasurable _)).sub aemeasurable_const).add aemeasurable_const
  have hne (q : R) : δ q ≠ 0 := by
    have h : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.2
    exact ne_of_gt (by exact_mod_cast ((hδ q).symm ▸ h))
  have htied : ∀ᵐ ω ∂P, ∀ q : R,
      X₀ ω + (Y q (fun s => W (δ q + s) ω - W (δ q) ω) + W (δ q) ω) ≠ 0 :=
    ae_all_iff.2 fun q => brownian_shift_no_tie hW hX₀ hI (δ q) (hne q) (hY q) (hYae q)
  filter_upwards [htied, hx, hW.cont, hW.eval_zero_ae_eq_zero] with ω hties hpos hcont hw0
  intro hbound s hs
  obtain hs0 | hs0 := hs.1.eq_or_lt
  · rw [← hs0, Real.toNNReal_zero, hw0, hf0]
    linarith
  obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn hs0
  let q' : R := ⟨q, by exact_mod_cast hq0⟩
  have hδs : (δ q' : ℝ) < s := (hδ q').trans_lt hqs
  let Z (x : D q') :=
    W (δ q' + (x.val.toNNReal - δ q')) ω - W (δ q') ω - 1 + f x.val.toNNReal
  let c := X₀ ω + W (δ q') ω
  have htmem : t ∈ D q' := ⟨Or.inr rfl, ⟨hδs.le.trans hs.2, le_rfl⟩⟩
  let _ : Nonempty (D q') := ⟨⟨t, htmem⟩⟩
  have hZ (x : D q') : c + Z x = X₀ ω + W x.val.toNNReal ω - 1 + f x.val.toNNReal := by
    have hz : δ q' ≤ x.val.toNNReal := by
      simpa using Real.toNNReal_mono x.2.2.1
    dsimp [c, Z]
    rw [show δ q' + (x.val.toNNReal - δ q') = x.val.toNNReal by
      rw [add_comm, tsub_add_cancel_of_le hz]]
    ring
  have hlow (x : D q') : -c ≤ Z x := by
    have hxn : 0 ≤ x.val := (NNReal.coe_nonneg _).trans x.2.2.1
    linarith [hZ x, hbound x.val ⟨hxn, x.2.2.2⟩]
  have hbd : BddBelow (range Z) := ⟨-c, forall_mem_range.2 hlow⟩
  have hnonneg : 0 ≤ c + (⨅ x, Z x) := by linarith [le_ciInf hlow]
  have hneq : c + (⨅ x, Z x) ≠ 0 := by
    have htie := hties q'
    change X₀ ω + ((⨅ x, Z x) + W (δ q') ω) ≠ 0 at htie
    simpa only [c, add_assoc, add_comm (W (δ q') ω)] using htie
  have hm : 0 < c + (⨅ x, Z x) := lt_of_le_of_ne hnonneg (Ne.symm hneq)
  have hmargin (x : D q') : c + (⨅ x, Z x) ≤ X₀ ω + W x.val.toNNReal ω - 1 + f x.val.toNNReal := by
    rw [← hZ x]
    exact add_le_add_right (ciInf_le hbd x) _
  rcases hs.2.lt_or_eq with hst | hst
  · by_contra! hneg
    have hCont : Continuous (fun x : ℝ => W x.toNNReal ω) :=
      hcont.comp continuous_real_toNNReal
    obtain ⟨r, hr, hcl⟩ := (Metric.continuousAt_iff.1 (hCont.continuousAt (x := s))) _ hm
    obtain ⟨r', hsr, hrt⟩ := exists_rat_btwn (show s < min t (s + r) from lt_min hst (by linarith))
    have hrt' : (r' : ℝ) < t := hrt.trans_le (min_le_left _ _)
    have hrD : (r' : ℝ) ∈ D q' :=
      ⟨Or.inl ⟨r', rfl⟩, ⟨hδs.le.trans hsr.le, hrt'.le⟩⟩
    have hd : dist (r' : ℝ) s < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsr)]
      linarith [hrt.trans_le (min_le_right _ _)]
    have hw := hcl hd
    rw [Real.dist_eq, abs_lt] at hw
    have hrf := hf (Real.toNNReal_mono hsr.le)
    linarith [hmargin ⟨r', hrD⟩]
  · rw [hst]
    exact hm.trans_le (hmargin ⟨t, htmem⟩)

end OMA.P_mo_417656

open OMA.S_mo_417656 OMA.P_mo_417656

theorem OMA.solution : type_of% @OMA.S_mo_417656.main := by
  classical
  intro Ω m P hP X₀ W fε f hX₀ hpos hW hI hcont hanti hfε0 hinfty hparam hrange hl
  have hfa : Antitone f := by
    intro s t hst
    exact le_of_tendsto_of_tendsto (hl t) (hl s)
      (eventually_pos.mono fun ε hε => hanti ε hε hst)
  have hf : Measurable f := hfa.measurable
  have hf0 : f 0 = 1 :=
    tendsto_nhds_unique (hl 0)
      (tendsto_const_nhds.congr' (eventually_pos.mono fun ε hε => (hfε0 ε hε).symm))
  have hn (ε : ℝ) (hε : 0 < ε) (s : ℝ≥0) : 0 ≤ fε ε s :=
    le_of_tendsto (hinfty ε hε)
      ((eventually_ge_atTop s).mono fun t hst => hanti ε hε hst)
  have hfaReal : Antitone (fun s : ℝ => f s.toNNReal) :=
    fun _ _ hab => hfa (Real.toNNReal_mono hab)
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ), ContinuousAt (fun s : ℝ => f s.toNNReal) t :=
    ae_iff.2 (hfaReal.countable_not_continuousAt.measure_zero _)
  filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hgood] with t ht hft
  have ht0 : 0 ≤ t := ht
  obtain htz | htpos := ht0.eq_or_lt
  · subst t
    simp [occupation]
  let A (g : ℝ≥0 → ℝ) := occupation X₀ W g t
  let F (g : ℝ≥0 → ℝ) (ε : ℝ) (ω : Ω) := Real.exp (-(A g ω) / ε)
  let L (ω : Ω) : ℝ := if A f ω = 0 then 1 else 0
  have hFmeas {g : ℝ≥0 → ℝ} (hg : Measurable g) (ε : ℝ) :
      AEStronglyMeasurable (F g ε) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((occupation_aemeasurable hW hX₀ hg t).neg.div aemeasurable_const)).aestronglyMeasurable
  have hFbound (g : ℝ≥0 → ℝ) (ε : ℝ) (hε : 0 < ε) (ω : Ω) : ‖F g ε ω‖ ≤ 1 := by
    change ‖Real.exp (-(A g ω) / ε)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (occupation_nonneg X₀ W g t ω)) hε.le
  have h1 : Tendsto (fun ε => ∫ ω, F (fε ε) ε ω ∂P) (𝓝[>] 0) (𝓝 (∫ ω, L ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (eventually_pos.mono fun ε hε => hFmeas (hcont ε hε).measurable ε)
      (eventually_pos.mono fun ε hε => Eventually.of_forall (hFbound _ ε hε))
      (integrable_const _) ?_
    filter_upwards [hW.cont, brownian_positive hW hX₀ hpos hI f hfa hf0 t] with ω hω hstrict
    obtain ⟨hlim, hnonneg⟩ :=
      occupation_limit X₀ W fε f t ω hω (fun ε hε => (hcont ε hε).measurable) hf
        hn (fun s => (hrange s).1) hl
    refine exponential_limit (occupation_nonneg X₀ W f t ω) ?_ hlim
    intro hzero
    let b (s : ℝ) := X₀ ω + W s.toNNReal ω - 1
    have hb : Continuous b :=
      (continuous_const.add (hω.comp continuous_real_toNNReal)).sub continuous_const
    have hpath : ∀ s ∈ Icc 0 t, 0 < b s + f s.toNNReal :=
      hstrict (nonneg_of_zero_occupation htpos hb hfaReal hft (hnonneg hzero))
    have hcover : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc 0 t, 0 < b s + fε ε s.toNNReal :=
      eventual_pos_on_compact isCompact_Icc
        (fun ε hε => hb.add ((hcont ε hε).comp continuous_real_toNNReal))
        (fun s a ha a' ha' h => add_le_add_right (hparam s.toNNReal ha ha' h) _)
        (fun s => tendsto_const_nhds.add (hl s.toNNReal)) hpath
    filter_upwards [hcover] with ε hε
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact max_eq_right (neg_nonpos.mpr (hε x hx).le)
  have h2 : Tendsto (fun ε => ∫ ω, F f ε ω ∂P) (𝓝[>] 0) (𝓝 (∫ ω, L ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall (hFmeas hf))
      (eventually_pos.mono fun ε hε => Eventually.of_forall (hFbound f ε hε))
      (integrable_const _) ?_
    exact Eventually.of_forall fun ω => exponential_limit (occupation_nonneg X₀ W f t ω)
      (fun h => Eventually.of_forall fun _ => h) tendsto_const_nhds
  simpa only [F, A, sub_self] using h1.sub h2

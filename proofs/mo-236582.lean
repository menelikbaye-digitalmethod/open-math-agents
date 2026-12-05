import OMAStatements.S_mo_236582
import Mathlib

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace OMA.P_mo_236582

open OMA.S_mo_236582

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem le_measure_add_variation (μ ν : Measure X) {A : Set X}
    (hA : MeasurableSet A) : μ A ≤ ν A + totalVariation μ ν := by
  apply tsub_le_iff_left.mp
  exact le_iSup (fun s : {s : Set X // MeasurableSet s} => μ s.val - ν s.val) ⟨A, hA⟩

private theorem prokhorov_le_variation (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    levyProkhorovEDist μ ν ≤ totalVariation μ ν := by
  apply levyProkhorovEDist_le_of_forall_le
  intro ε A hε hfin hA
  have he : 0 < ε.toReal := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hε).ne' hfin.ne
  exact (le_measure_add_variation μ ν hA).trans
    (add_le_add (measure_mono (self_subset_thickening he A)) hε.le)

private theorem prokhorov_tendsto_iff [Countable X] {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} :
    Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) ↔
      Tendsto μ atTop (𝓝 ν) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have he : Tendsto (fun n => e (μ n)) atTop (𝓝 (e ν)) ↔ Tendsto μ atTop (𝓝 ν) := by
    constructor
    · intro h
      simpa only [Function.comp_def, e.symm_apply_apply] using (e.symm.continuous.tendsto (e ν)).comp h
    · exact fun h => (e.continuous.tendsto ν).comp h
  rw [tendsto_iff_edist_tendsto_0] at he
  exact he

private theorem exists_small_complement [Countable X] [Nonempty X] (ν : Measure X)
    [IsProbabilityMeasure ν] {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : Finset X, ν (F : Set X)ᶜ < δ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let F (n : ℕ) := (Finset.range n).image e
  have hanti : Antitone (fun n => ((F n : Finset X) : Set X)ᶜ) := by
    intro a b hab
    exact compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.image_subset_image
      (Finset.range_subset_range.mpr hab)))
  have hinter : (⋂ n, ((F n : Finset X) : Set X)ᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨k, rfl⟩ := he x
    exact (Set.mem_iInter.mp hx (k + 1)) (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
  have h := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (Finset.measurableSet (F n)).compl.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at h
  obtain ⟨n, hn⟩ := ((tendsto_order.mp h).2 δ hδ).exists
  exact ⟨F n, hn⟩

private theorem tendsto_variation_of_prokhorov [Countable X] [Nonempty X]
    [DiscreteTopology X] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => totalVariation (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) := by
  have hw := prokhorov_tendsto_iff.mp h
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases ht : ε = ∞
  · simp [ht]
  let δ := ENNReal.ofReal (ε.toReal / 3)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (div_pos (ENNReal.toReal_pos hε.ne' ht) (by norm_num))
  have hbudget : δ + δ + δ = ε := by
    have hnon : 0 ≤ ε.toReal / 3 := by positivity
    dsimp [δ]
    rw [← ENNReal.ofReal_add hnon hnon, ← ENNReal.ofReal_add (add_nonneg hnon hnon) hnon]
    rw [show ε.toReal / 3 + ε.toReal / 3 + ε.toReal / 3 = ε.toReal by ring,
      ENNReal.ofReal_toReal ht]
  obtain ⟨F, hF⟩ := exists_small_complement ν.toMeasure hδ
  let A : Set X := F
  have hclopen (s : Set X) : IsClopen s := ⟨isClosed_discrete _, isOpen_discrete _⟩
  have tendsto_eval (s : Set X) :
      Tendsto (fun n => (μ n).toMeasure s) atTop (𝓝 (ν.toMeasure s)) := by
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw (by simp [hclopen s])
  have htail : ∀ᶠ n in atTop, (μ n).toMeasure Aᶜ < δ :=
    (tendsto_order.mp (tendsto_eval Aᶜ)).2 δ hF
  have hs : ∀ᶠ n in atTop, ∀ s ∈ {s : Set X | s ⊆ A},
      (μ n).toMeasure s < ν.toMeasure s + δ := by
    apply (Filter.eventually_all_finite F.finite_toSet.finite_subsets).mpr
    intro s _
    exact (tendsto_order.mp (tendsto_eval s)).2 _ (ENNReal.lt_add_right (measure_ne_top _ _) hδ.ne')
  filter_upwards [htail, hs] with n hn hs
  apply iSup_le
  rintro ⟨s, _⟩
  apply tsub_le_iff_left.mpr
  have hcover : s ⊆ (s ∩ A) ∪ Aᶜ := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact Or.inl ⟨hx, hxa⟩
    · exact Or.inr hxa
  calc
    (μ n).toMeasure s ≤ (μ n).toMeasure (s ∩ A) + (μ n).toMeasure Aᶜ :=
      (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ (ν.toMeasure (s ∩ A) + δ) + δ := add_le_add (hs _ inter_subset_right).le hn.le
    _ ≤ ν.toMeasure s + ε := by
      rw [add_assoc]
      apply add_le_add (measure_mono inter_subset_left)
      rw [← hbudget]
      exact le_add_right le_rfl

private theorem cost_le_variation [Countable X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [Nonempty X] {p M : ℝ} (hp : 0 < p)
    (hM : ∀ x y : X, dist x y ≤ M) :
    wassersteinCost p μ ν ≤ (ENNReal.ofReal M) ^ p * totalVariation μ ν := by
  classical
  let C : ℝ≥0∞ := (ENNReal.ofReal M) ^ p
  have hC : C < ∞ := ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hbound (x y : X) : edist x y ^ p ≤ C := by
    apply ENNReal.rpow_le_rpow (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hM x y)) hp.le
  have moment (η : Measure X) [IsProbabilityMeasure η] : HasMoment p η := by
    let x : X := Classical.choice ‹Nonempty X›
    refine ⟨x, lt_of_le_of_lt (lintegral_mono fun y => hbound y x) ?_⟩
    simpa only [lintegral_const, measure_univ, mul_one] using hC
  by_cases hsame : μ = ν
  · simp [wassersteinCost, hsame]
  rw [wassersteinCost, if_neg hsame, if_pos ⟨moment μ, moment ν⟩]
  let κ := μ ⊓ ν
  have hκμ : κ ≤ μ := inf_le_left
  have hκν : κ ≤ ν := inf_le_right
  letI : IsFiniteMeasure κ := isFiniteMeasure_of_le _ hκμ
  let α := μ - κ
  let β := ν - κ
  let t := 1 - κ univ
  have hα : α univ = t := by rw [Measure.sub_apply MeasurableSet.univ hκμ, measure_univ]
  have hβ : β univ = t := by rw [Measure.sub_apply MeasurableSet.univ hκν, measure_univ]
  have htfin : t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have ht : t ≠ 0 := by
    intro hz
    have ha : α = 0 := Measure.measure_univ_eq_zero.mp (hα.trans hz)
    have hb : β = 0 := Measure.measure_univ_eq_zero.mp (hβ.trans hz)
    have ea := Measure.sub_add_cancel_of_le hκμ
    have eb := Measure.sub_add_cancel_of_le hκν
    change α + κ = μ at ea
    change β + κ = ν at eb
    rw [ha, zero_add] at ea
    rw [hb, zero_add] at eb
    exact hsame (ea.symm.trans eb)
  letI : IsFiniteMeasure α := ⟨by rw [hα]; exact htfin.lt_top⟩
  letI : IsFiniteMeasure β := ⟨by rw [hβ]; exact htfin.lt_top⟩
  have hδ : t ≤ totalVariation μ ν := by
    apply tsub_le_iff_left.mpr
    have htv : ∀ s : Set X, μ s ≤ ν s + totalVariation μ ν :=
      fun s => le_measure_add_variation μ ν s.to_countable.measurableSet
    have hinf : 1 - totalVariation μ ν ≤ κ univ := by
      rw [Measure.inf_apply MeasurableSet.univ]
      apply le_sInf
      rintro _ ⟨s, rfl⟩
      simp only [inter_univ]
      apply tsub_le_iff_right.mpr
      calc
        1 = μ s + μ sᶜ := by
          rw [measure_add_measure_compl s.to_countable.measurableSet, measure_univ]
        _ ≤ μ s + (ν sᶜ + totalVariation μ ν) := add_le_add_right (htv sᶜ) _
        _ = _ := by ac_rfl
    exact tsub_le_iff_right.mp hinf
  let diag : X → X × X := fun x => (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let ρ := t⁻¹ • α.prod β
  let γ := κ.map diag + ρ
  have hfst : ρ.map Prod.fst = α := by
    dsimp [ρ]
    rw [Measure.map_smul, Measure.map_fst_prod, hβ, smul_smul,
      ENNReal.inv_mul_cancel ht htfin, one_smul]
  have hsnd : ρ.map Prod.snd = β := by
    dsimp [ρ]
    rw [Measure.map_smul, Measure.map_snd_prod, hα, smul_smul,
      ENNReal.inv_mul_cancel ht htfin, one_smul]
  have hγ : IsCoupling μ ν γ := by
    constructor
    · dsimp [γ]
      rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag, hfst]
      change κ.map id + α = μ
      rw [Measure.map_id, add_comm]
      exact Measure.sub_add_cancel_of_le hκμ
    · dsimp [γ]
      rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag, hsnd]
      change κ.map id + β = ν
      rw [Measure.map_id, add_comm]
      exact Measure.sub_add_cancel_of_le hκν
  have hρ : ρ univ = t := by
    dsimp [ρ]
    rw [← Set.univ_prod_univ, Measure.prod_prod, hα, hβ]
    change t⁻¹ * (t * t) = t
    rw [ENNReal.inv_mul_cancel_left ht htfin]
  have hm : Measurable (fun z : X × X => edist z.1 z.2 ^ p) := measurable_edist.pow_const p
  refine (iInf_le _ ⟨γ, hγ⟩).trans ?_
  change (∫⁻ z, edist z.1 z.2 ^ p ∂(κ.map diag + ρ)) ≤ C * totalVariation μ ν
  rw [lintegral_add_measure, lintegral_map hm hdiag]
  simp only [diag, edist_self, ENNReal.zero_rpow_of_pos hp, lintegral_zero, zero_add]
  calc
    (∫⁻ z, edist z.1 z.2 ^ p ∂ρ) ≤ ∫⁻ _ : X × X, C ∂ρ :=
      lintegral_mono fun z => hbound z.1 z.2
    _ = C * t := by rw [lintegral_const, hρ]
    _ ≤ C * totalVariation μ ν := mul_le_mul_right hδ _

private theorem prokhorov_le_of_cost_lt [Countable X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 < p) {ε : ℝ≥0∞}
    (he : 0 < ε) (hfin : ε < ∞) (hc : wassersteinCost p μ ν < ε * ε ^ p) :
    levyProkhorovEDist μ ν ≤ ε := by
  classical
  by_cases hsame : μ = ν
  · simp [hsame]
  rw [wassersteinCost, if_neg hsame] at hc
  split_ifs at hc with hm
  · obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hc
    have hfst := γ.property.1
    have hsnd := γ.property.2
    let B := {z : X × X | ε ≤ edist z.1 z.2}
    have hmeas : Measurable (fun z : X × X => edist z.1 z.2 ^ p) := measurable_edist.pow_const p
    have hmarkov : γ.val B ≤ ε := by
      have hb : B ⊆ {z | ε ^ p ≤ edist z.1 z.2 ^ p} :=
        fun z hz => ENNReal.rpow_le_rpow hz hp.le
      have hh : γ.val B * ε ^ p < ε * ε ^ p :=
        lt_of_le_of_lt (by
          rw [mul_comm]
          exact (mul_le_mul_right (measure_mono hb) _).trans (mul_meas_ge_le_lintegral hmeas _)) hγ
      exact ((ENNReal.mul_lt_mul_iff_left (ENNReal.rpow_pos he hfin.ne).ne'
        (ENNReal.rpow_lt_top_of_nonneg hp.le hfin.ne).ne).mp hh).le
    apply levyProkhorovEDist_le_of_forall_le
    intro δ A hδ hδfin hA
    have hsub : Prod.fst ⁻¹' A ⊆ Prod.snd ⁻¹' thickening δ.toReal A ∪ B := by
      intro z hz
      by_cases hzB : z ∈ B
      · exact Or.inr hzB
      · refine Or.inl ((mem_thickening_iff_exists_edist_lt A z.2).mpr ⟨z.1, hz, ?_⟩)
        rw [edist_comm, ENNReal.ofReal_toReal hδfin.ne]
        exact (lt_of_not_ge hzB).trans hδ
    have hleft : μ A = γ.val (Prod.fst ⁻¹' A) :=
      (congrArg (fun η : Measure X => η A) hfst.symm).trans
        (Measure.map_apply measurable_fst hA)
    have hright : γ.val (Prod.snd ⁻¹' thickening δ.toReal A) = ν (thickening δ.toReal A) :=
      (Measure.map_apply measurable_snd isOpen_thickening.measurableSet).symm.trans
        (congrArg (fun η : Measure X => η (thickening δ.toReal A)) hsnd)
    calc
      μ A = γ.val (Prod.fst ⁻¹' A) := hleft
      _ ≤ γ.val (Prod.snd ⁻¹' thickening δ.toReal A) + γ.val B :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ν (thickening δ.toReal A) + δ :=
        add_le_add hright.le (hmarkov.trans hδ.le)
  · exact (not_lt_of_ge le_top hc).elim

private theorem discrete_of_variation_implication [Countable X]
    (h : ∀ (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
      Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) →
      Tendsto (fun n => totalVariation (μ n).toMeasure ν.toMeasure) atTop (𝓝 0)) :
    DiscreteTopology X := by
  apply discreteTopology_iff_singleton_mem_nhds.mpr
  intro a
  by_contra ha
  have hc : a ∈ closure ({a} : Set X)ᶜ := by
    rwa [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds]
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  have hw := (continuous_diracProba.continuousAt (x := a)).tendsto.comp hlim
  have ht := h (fun n => diracProba (s n)) (diracProba a) (prokhorov_tendsto_iff.mpr hw)
  have hl (n : ℕ) : 1 ≤ totalVariation (Measure.dirac (s n)) (Measure.dirac a) := by
    have hne : a ≠ s n := fun he => hs n (by simp [he])
    calc
      1 = Measure.dirac (s n) ({s n} : Set X) - Measure.dirac a ({s n} : Set X) := by
        simp [hne]
      _ ≤ totalVariation (Measure.dirac (s n)) (Measure.dirac a) :=
        le_iSup (fun t : {t : Set X // MeasurableSet t} =>
          Measure.dirac (s n) t.val - Measure.dirac a t.val) ⟨{s n}, measurableSet_singleton _⟩
  have hsmall := (tendsto_order.mp ht).2 1 zero_lt_one
  obtain ⟨n, hn⟩ := hsmall.exists
  exact (not_lt_of_ge (hl n)) hn

private noncomputable def mixDirac (a b : X) (w : ℝ≥0∞) (hw : w ≤ 1) :
    ProbabilityMeasure X :=
  ⟨(1 - w) • Measure.dirac a + w • Measure.dirac b, ⟨by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ]
    simpa [smul_eq_mul] using tsub_add_cancel_of_le hw⟩⟩

private theorem variation_mix_le (a b : X) (w : ℝ≥0∞) (hw : w ≤ 1) :
    totalVariation (mixDirac a b w hw).toMeasure (Measure.dirac a) ≤ w := by
  apply iSup_le
  rintro ⟨A, hA⟩
  apply tsub_le_iff_left.mpr
  change ((1 - w) • Measure.dirac a + w • Measure.dirac b) A ≤ Measure.dirac a A + w
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  exact add_le_add
    (by simpa using mul_le_mul_left (tsub_le_self : 1 - w ≤ (1 : ℝ≥0∞)) (Measure.dirac a A))
    (by simpa using mul_le_mul_right (prob_le_one (μ := Measure.dirac b) (s := A)) w)

private theorem cost_mix_lower (a b : X) (w : ℝ≥0∞) (hw : w ≤ 1)
    (hwpos : w ≠ 0) (hab : a ≠ b) {p : ℝ} (hp : 0 < p) :
    w * edist b a ^ p ≤ wassersteinCost p (mixDirac a b w hw).toMeasure (Measure.dirac a) := by
  classical
  let μ := (mixDirac a b w hw).toMeasure
  have hμb : μ {b} = w := by
    change ((1 - w) • Measure.dirac a + w • Measure.dirac b) {b} = w
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp [hab, smul_eq_mul]
  have hab0 : Measure.dirac a ({b} : Set X) = 0 := by
    simp [hab]
  have hne : μ ≠ Measure.dirac a := by
    intro he
    rw [he, hab0] at hμb
    exact hwpos hμb.symm
  change _ ≤ wassersteinCost p μ (Measure.dirac a)
  rw [wassersteinCost, if_neg hne]
  split_ifs with hm
  · apply le_iInf
    intro γ
    have hfst := γ.property.1
    have hsnd := γ.property.2
    have hae : ∀ᵐ z ∂γ.val, z.2 = a := by
      rw [ae_iff]
      change γ.val (Prod.snd ⁻¹' ({a} : Set X)ᶜ) = 0
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton a).compl, hsnd]
      simp
    apply le_of_eq
    calc
      w * edist b a ^ p = ∫⁻ z, edist z a ^ p ∂μ := by
        change _ = ∫⁻ z, edist z a ^ p ∂((1 - w) • Measure.dirac a + w • Measure.dirac b)
        simp [lintegral_add_measure, lintegral_dirac, ENNReal.zero_rpow_of_pos hp, smul_eq_mul]
      _ = ∫⁻ z, edist z.1 a ^ p ∂γ.val := by
        exact (congrArg (fun η : Measure X => ∫⁻ z, edist z a ^ p ∂η) hfst.symm).trans
          (lintegral_map (measurable_edist_left.pow_const p) measurable_fst)
      _ = ∫⁻ z, edist z.1 z.2 ^ p ∂γ.val := by
        apply lintegral_congr_ae
        filter_upwards [hae] with z hz
        rw [hz]
  · exact le_top

private theorem bounded_of_cost_implication [Nonempty X] {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
      Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) →
      Tendsto (fun n => wassersteinCost p (μ n).toMeasure ν.toMeasure) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ x y : X, dist x y ≤ M := by
  classical
  by_contra! hu
  let a : X := Classical.choice ‹Nonempty X›
  have hfar (n : ℕ) : ∃ x : X, (n + 1 : ℝ) < dist x a := by
    by_contra! hnear
    obtain ⟨x, y, hxy⟩ := hu (2 * (n + 1))
    have ht := dist_triangle x a y
    rw [dist_comm a y] at ht
    linarith [hnear x, hnear y]
  choose b hb using hfar
  let w (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hw (n : ℕ) : w n ≤ 1 := by
    dsimp [w]
    exact ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hwpos (n : ℕ) : w n ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  let μ (n : ℕ) := mixDirac a (b n) (w n) (hw n)
  have hν (n : ℕ) : levyProkhorovEDist (μ n).toMeasure (Measure.dirac a) ≤ w n :=
    (prokhorov_le_variation _ _).trans (variation_mix_le _ _ _ _)
  have hwlim : Tendsto w atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hpok : Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure (Measure.dirac a))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwlim (fun _ => bot_le) hν
  have ht := h μ (diracProba a) hpok
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 1 zero_lt_one).exists
  have hab : a ≠ b n := by
    intro he
    have hh := hb n
    rw [← he, dist_self] at hh
    exact (not_lt_of_ge (by positivity : (0 : ℝ) ≤ n + 1)) hh
  have hncast : (↑(n + 1 : ℕ) : ℝ≥0∞) ≤ edist (b n) a := by
    rw [edist_dist, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    exact (hb n).le
  have hcast_one : (1 : ℝ≥0∞) ≤ (↑(n + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hone : (1 : ℝ≥0∞) ≤ edist (b n) a := hcast_one.trans hncast
  have hpow : edist (b n) a ≤ edist (b n) a ^ p := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le hone hp
  have hlo := cost_mix_lower a (b n) (w n) (hw n) (hwpos n) hab (zero_lt_one.trans_le hp)
  have hmul : w n * (↑(n + 1 : ℕ) : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)
  have hfinal : 1 ≤ wassersteinCost p (μ n).toMeasure (Measure.dirac a) :=
    hmul.ge.trans ((mul_le_mul_right (hncast.trans hpow) (w n)).trans hlo)
  exact (not_lt_of_ge hfinal) hn

end OMA.P_mo_236582

open OMA.S_mo_236582 OMA.P_mo_236582

theorem OMA.solution : type_of% @OMA.S_mo_236582.main := by
  intro X _ _ _ _ _ p hp
  letI : Nonempty X := Infinite.nonempty X
  have hp' : 0 < p := zero_lt_one.trans_le hp
  constructor
  · rintro ⟨⟨M, hM⟩, hdisc⟩ μ ν
    letI := hdisc
    have hTV : Tendsto (fun n => totalVariation (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) ↔
        Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) :=
      ⟨fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => bot_le) (fun n => prokhorov_le_variation _ _), tendsto_variation_of_prokhorov⟩
    refine ⟨hTV, ⟨?_, ?_⟩⟩
    · intro h
      apply ENNReal.tendsto_nhds_zero.mpr
      intro ε he
      by_cases ht : ε = ∞
      · simp [ht]
      have hpw : 0 < ε ^ p := ENNReal.rpow_pos he ht
      have hpos : 0 < ε * ε ^ p := ENNReal.mul_pos he.ne' hpw.ne'
      filter_upwards [(tendsto_order.mp h).2 _ hpos] with n hn
      exact prokhorov_le_of_cost_lt _ _ hp' he (lt_top_iff_ne_top.mpr ht) hn
    · intro h
      have ht := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal M) ^ p) (hTV.mpr h)
        (Or.inr (ENNReal.rpow_lt_top_of_nonneg hp'.le ENNReal.ofReal_ne_top).ne)
      rw [mul_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => bot_le) (fun n => cost_le_variation _ _ hp' hM)
  · intro h
    exact ⟨bounded_of_cost_implication hp (fun μ ν => (h μ ν).2.mpr),
      discrete_of_variation_implication (fun μ ν => (h μ ν).1.mpr)⟩

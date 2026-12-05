import OMAStatements.S_mo_107177
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Nat

/-! Probability infrastructure simplified using Mathlib; the original
counterexample and strong-law argument are due to @Git-Tim1 (PR #11318). -/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

namespace N0

abbrev V : Type := ℕ × ℝ

/-- The class of subsets of `ℕ × ℝ` with finite horizontal slices. -/
def C : Set (Set V) :=
  {A | ∀ k : ℕ, {r : ℝ | (k, r) ∈ A}.Finite}

lemma Q29 {A : Set V} (hA : A ∈ C) : A.Countable := by
  have hEq : A = ⋃ k : ℕ, (Prod.mk k) '' {r : ℝ | (k, r) ∈ A} := by
    ext ⟨k, r⟩
    simp
  rw [hEq]
  exact Set.countable_iUnion fun k => ((hA k).countable).image (Prod.mk k)

lemma Q8 {A : Set V} (hA : A ∈ C) : MeasurableSet A :=
  (Q29 hA).measurableSet

lemma Q0 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    (hEc : P Eᶜ = 0) : P E = 1 := by
  exact (prob_compl_eq_zero_iff hE).mp hEc

lemma Q5 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    (hE1 : P E = 1) : P Eᶜ = 0 := by
  exact (prob_compl_eq_zero_iff hE).mpr hE1

lemma Q18 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E F : Set Ω}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hE1 : P E = 1) (hF1 : P F = 1) :
    P (E ∩ F) = 1 := by
  exact (mem_ae_iff_prob_eq_one (hE.inter hF)).mp
    (Filter.inter_mem ((mem_ae_iff_prob_eq_one hE).mpr hE1)
      ((mem_ae_iff_prob_eq_one hF).mpr hF1))

lemma Q13 {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : Finset α) :
    μ.real (F : Set α) = ∑ a ∈ F, μ.real {a} := by
  exact (sum_measureReal_singleton (μ := μ) F).symm

lemma Q15 (μ : Measure V) [IsProbabilityMeasure μ] :
    {v : V | μ {v} ≠ 0}.Countable := by
  simpa only [pos_iff_ne_zero] using
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
      (fun v : V => measurableSet_singleton v)
      (fun _ _ h => Set.disjoint_singleton.mpr h))

lemma Q1 {α : Type*} (x : ℕ → α) (A : Set α) (n : ℕ) :
    OMA.S_mo_107177.empirical x A n =
      (∑ k ∈ Finset.range n, A.indicator (fun _ => (1 : ℝ)) (x k)) / (n : ℝ) := by
  classical
  unfold OMA.S_mo_107177.empirical
  congr 1
  simp only [Set.indicator_apply, Finset.sum_boole]

lemma Q27 {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) (n : ℕ) :
    Measurable (fun x : ℕ → α => OMA.S_mo_107177.empirical x A n) := by
  have hEq : (fun x : ℕ → α => OMA.S_mo_107177.empirical x A n) =
      fun x => (∑ k ∈ Finset.range n, A.indicator (fun _ => (1 : ℝ)) (x k)) / (n : ℝ) := by
    ext x
    exact Q1 x A n
  rw [hEq]
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_const.indicator hA).comp (measurable_pi_apply k)

lemma Q23 {α : Type*} (x : ℕ → α) (A : Set α) (n : ℕ) :
    0 ≤ OMA.S_mo_107177.empirical x A n := by
  unfold OMA.S_mo_107177.empirical
  positivity

lemma Q33 {α : Type*} (x : ℕ → α) {A B : Set α} (hAB : A ⊆ B) (n : ℕ) :
    OMA.S_mo_107177.empirical x A n ≤ OMA.S_mo_107177.empirical x B n := by
  classical
  unfold OMA.S_mo_107177.empirical
  gcongr

lemma Q32 {α : Type*} (x : ℕ → α) (n : ℕ) :
    OMA.S_mo_107177.empirical x ∅ n = 0 := by
  unfold OMA.S_mo_107177.empirical
  simp

lemma Q7 {α : Type*} (x : ℕ → α) {A B : Set α}
    (hAB : Disjoint A B) (n : ℕ) :
    OMA.S_mo_107177.empirical x (A ∪ B) n =
      OMA.S_mo_107177.empirical x A n + OMA.S_mo_107177.empirical x B n := by
  rw [Q1, Q1, Q1,
    ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrFun (Set.indicator_union_of_disjoint hAB _) (x k)

lemma Q24 {α : Type*} (x : ℕ → α) (F : Finset α) (n : ℕ) :
    OMA.S_mo_107177.empirical x (F : Set α) n = ∑ a ∈ F, OMA.S_mo_107177.empirical x {a} n := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [Q32]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      Q7 x (Set.disjoint_singleton_left.mpr (by simpa using ha)),
      ih, Finset.sum_insert ha]

lemma Q16 {α : Type*} (x : ℕ → α) (F : Finset α)
    (hno : ∀ i j, i < j → x i = x j → x i ∉ (F : Set α)) (n : ℕ) :
    OMA.S_mo_107177.empirical x (F : Set α) n ≤ (F.card : ℝ) / (n : ℝ) := by
  classical
  unfold OMA.S_mo_107177.empirical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast show (((Finset.range n).filter (fun k => x k ∈ (F : Set α))).card) ≤ F.card by
    set s := (Finset.range n).filter (fun k => x k ∈ (F : Set α))
    have hinj : Set.InjOn x (s : Set ℕ) := by
      intro i hi j hj hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd (Finset.mem_filter.mp hi).2 (hno i j hlt hij)
      · rfl
      · exact absurd (Finset.mem_filter.mp hj).2 (hno j i hgt hij.symm)
    have hsub : s.image x ⊆ F := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      exact Finset.mem_coe.mp (Finset.mem_filter.mp hk).2
    calc
      s.card = (s.image x).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ F.card := Finset.card_le_card hsub

lemma Q19 {α : Type*} (x : ℕ → α) (A : Set α) {n : ℕ}
    (hn : 1 ≤ n) (hmem : ∀ k < n, x k ∈ A) :
    OMA.S_mo_107177.empirical x A n = 1 := by
  classical
  unfold OMA.S_mo_107177.empirical
  have hfilt : (Finset.range n).filter (fun k => x k ∈ A) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact hmem k
  rw [hfilt, Finset.card_range]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  exact div_self hn0

/-- The SLLN event for a single measurable set has full product measure. -/
def Q11 (μ : Measure V) (A : Set V) : Set (ℕ → V) :=
  {x : ℕ → V | Tendsto (OMA.S_mo_107177.empirical x A) atTop (𝓝 (μ.real A))}

lemma Q3 (μ : Measure V) {A : Set V} (hA : MeasurableSet A) :
    MeasurableSet (Q11 μ A) :=
  measurableSet_tendsto (𝓝 (μ.real A)) (Q27 hA)

lemma Q28 (μ : Measure V) [IsProbabilityMeasure μ] {A : Set V}
    (hA : MeasurableSet A) :
    (Measure.infinitePi (fun _ : ℕ => μ)) (Q11 μ A) = 1 := by
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => μ)
  let f : V → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  let X : ℕ → (ℕ → V) → ℝ := fun k x => f (x k)
  have hXmeas : ∀ k, Measurable (X k) := fun k => hf.comp (measurable_pi_apply k)
  have hint : Integrable (X 0) P := by
    refine Integrable.of_bound (hXmeas 0).aestronglyMeasurable 1 (ae_of_all P fun x => ?_)
    show ‖A.indicator (fun _ => (1 : ℝ)) (x 0)‖ ≤ 1
    by_cases hx : x 0 ∈ A <;> simp [hx]
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := by
    have hi : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (fun _ => hf)
    exact fun i j hij => hi.indepFun hij
  have hmap : ∀ k, P.map (X k) = μ.map f := fun k => by
    change P.map (f ∘ fun x : ℕ → V => x k) = μ.map f
    rw [← Measure.map_map hf (measurable_pi_apply k), Measure.infinitePi_map_eval]
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k =>
    { aemeasurable_fst := (hXmeas k).aemeasurable
      aemeasurable_snd := (hXmeas 0).aemeasurable
      map_eq := by rw [hmap k, hmap 0] }
  have hmean : ∫ x, X 0 x ∂P = μ.real A := by
    change ∫ x, f (x 0) ∂P = μ.real A
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    change ∫ v, A.indicator (fun _ => (1 : ℝ)) v ∂μ = μ.real A
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hae := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  rw [hmean] at hae
  have hcompl : P (Q11 μ A)ᶜ = 0 := by
    have hEq : (Q11 μ A)ᶜ =
        {x : ℕ → V | ¬ Tendsto (fun n => (∑ k ∈ Finset.range n, X k x) / (n : ℝ))
          atTop (𝓝 (μ.real A))} := by
      ext x
      simp only [Set.mem_compl_iff, Q11, Set.mem_ofPred_eq]
      refine not_congr (tendsto_congr fun n => ?_)
      exact Q1 x A n
    rw [hEq]
    exact ae_iff.mp hae
  exact Q0 P (Q3 μ hA) hcompl

/-- The event that no non-atom of `μ` appears twice in the sample sequence. -/
def Q14 (μ : Measure V) : Set (ℕ → V) :=
  ⋂ (i : ℕ) (j : ℕ) (_ : i < j), {x : ℕ → V | x i = x j → μ {x i} ≠ 0}

lemma Q12 (μ : Measure V) [IsProbabilityMeasure μ] :
    MeasurableSet (Q14 μ) := by
  let S : Set V := {v : V | μ {v} ≠ 0}
  have hS : MeasurableSet S := (Q15 μ).measurableSet
  let D : Set (V × V) := Set.diagonal V ∩ (Sᶜ ×ˢ Set.univ)
  have hD : MeasurableSet D := isClosed_diagonal.measurableSet.inter (hS.compl.prod .univ)
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  have hEq : {x : ℕ → V | x i = x j → μ {x i} ≠ 0} =
      ((fun x : ℕ → V => (x i, x j)) ⁻¹' D)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, D, Set.mem_inter_iff,
      Set.mem_diagonal_iff, Set.mem_prod, Set.mem_univ, and_true, S]
    tauto
  rw [hEq]
  exact (hD.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).compl

lemma Q30 (μ : Measure V) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ => μ)) (Q14 μ) = 1 := by
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => μ)
  let S : Set V := {v : V | μ {v} ≠ 0}
  have hS : MeasurableSet S := (Q15 μ).measurableSet
  let D : Set (V × V) := Set.diagonal V ∩ (Sᶜ ×ˢ Set.univ)
  have hD : MeasurableSet D := isClosed_diagonal.measurableSet.inter (hS.compl.prod .univ)
  have hprod0 : (μ.prod μ) D = 0 := by
    rw [Measure.prod_apply hD]
    have hslice : ∀ u : V, μ (Prod.mk u ⁻¹' D) = 0 := fun u => by
      by_cases hu : μ {u} = 0
      · have hsub : Prod.mk u ⁻¹' D ⊆ {u} := by
          intro v hv
          simp only [Set.mem_preimage, D, Set.mem_inter_iff, Set.mem_diagonal_iff] at hv
          exact hv.1.symm
        exact le_antisymm ((measure_mono hsub).trans_eq hu) zero_le
      · have hemp : Prod.mk u ⁻¹' D = ∅ := by
          ext v
          simp [D, S, hu]
        rw [hemp, measure_empty]
    simp [hslice]
  refine Q0 P (Q12 μ) ?_
  rw [Q14, Set.compl_iInter]
  refine measure_iUnion_null fun i => ?_
  rw [Set.compl_iInter]
  refine measure_iUnion_null fun j => ?_
  rw [Set.compl_iInter]
  refine measure_iUnion_null fun hij => ?_
  have hEq : ({x : ℕ → V | x i = x j → μ {x i} ≠ 0})ᶜ =
      (fun x : ℕ → V => (x i, x j)) ⁻¹' D := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, D, Set.mem_inter_iff,
      Set.mem_diagonal_iff, Set.mem_prod, Set.mem_univ, and_true, S]
    tauto
  rw [hEq, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hD,
    Measure.infinitePi_map_eval_prod (ne_of_lt hij)]
  exact hprod0

def Q6 (M : ℕ) : Set V :=
  {p : V | M ≤ p.1}

lemma Q4 (M : ℕ) : MeasurableSet (Q6 M) :=
  measurable_fst measurableSet_Ici

lemma Q20 (μ : Measure V) [IsProbabilityMeasure μ] :
    Tendsto (fun M : ℕ => μ.real (Q6 M)) atTop (𝓝 0) := by
  have hanti : Antitone Q6 := fun m n hmn p hp => le_trans hmn hp
  have hinter : ⋂ M : ℕ, Q6 M = ∅ := by
    ext ⟨k, r⟩
    simp only [Set.mem_iInter, Q6, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall]
    exact ⟨k + 1, by omega⟩
  have hμ : Tendsto (fun M : ℕ => μ (Q6 M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun M => (Q4 M).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at h
  simpa [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hμ

lemma Q21 (μ : Measure V) [IsProbabilityMeasure μ]
    {x : ℕ → V}
    (hatom : ∀ a : V, μ {a} ≠ 0 → x ∈ Q11 μ {a})
    (hno : x ∈ Q14 μ)
    (F : Finset V) :
    Tendsto (OMA.S_mo_107177.empirical x (F : Set V)) atTop (𝓝 (μ.real (F : Set V))) := by
  classical
  let Fatom : Finset V := F.filter (fun v => μ {v} ≠ 0)
  let Fnon : Finset V := F.filter (fun v => μ {v} = 0)
  have hdisj : Disjoint (Fatom : Set V) (Fnon : Set V) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_coe, Fatom, Fnon, Finset.mem_filter] at hv1 hv2
    exact hv1.2 hv2.2
  have hunion : (F : Set V) = (Fatom : Set V) ∪ (Fnon : Set V) := by
    ext v
    simp only [Finset.mem_coe, Set.mem_union, Fatom, Fnon, Finset.mem_filter]
    by_cases hv : μ {v} = 0 <;> tauto
  have hatom_lim :
      Tendsto (OMA.S_mo_107177.empirical x (Fatom : Set V)) atTop (𝓝 (μ.real (Fatom : Set V))) := by
    have h1 : OMA.S_mo_107177.empirical x (Fatom : Set V) =
        fun n => ∑ a ∈ Fatom, OMA.S_mo_107177.empirical x {a} n := by
      ext n
      exact Q24 x Fatom n
    rw [h1, Q13]
    refine tendsto_finsetSum Fatom fun a ha => ?_
    exact hatom a (Finset.mem_filter.mp ha).2
  have hnon_meas : μ.real (Fnon : Set V) = 0 := by
    rw [Q13]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha0 : μ {a} = 0 := (Finset.mem_filter.mp ha).2
    simp [Measure.real, ha0]
  have hnon_lim :
      Tendsto (OMA.S_mo_107177.empirical x (Fnon : Set V)) atTop (𝓝 (μ.real (Fnon : Set V))) := by
    rw [hnon_meas]
    have hupper : Tendsto (fun n : ℕ => (Fnon.card : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun n => Q23 x _ n) (fun n => ?_) hupper
    refine Q16 x Fnon (fun i j hij hEq hmem => ?_) n
    have hmem' := Finset.mem_filter.mp (Finset.mem_coe.mp hmem)
    have hne : μ {x i} ≠ 0 := by
      have h1 := Set.mem_iInter.mp hno i
      have h2 := Set.mem_iInter.mp h1 j
      have h3 := Set.mem_iInter.mp h2 hij
      exact h3 hEq
    exact hne hmem'.2
  have hEqFun : OMA.S_mo_107177.empirical x (F : Set V) =
      fun n => OMA.S_mo_107177.empirical x (Fatom : Set V) n +
        OMA.S_mo_107177.empirical x (Fnon : Set V) n := by
    ext n
    rw [hunion, Q7 x hdisj]
  rw [hEqFun, hunion, measureReal_union hdisj Fnon.finite_toSet.measurableSet]
  exact hatom_lim.add hnon_lim

lemma Q25 : OMA.S_mo_107177.simultaneousStrongLaw C := by
  intro μ hμ
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => μ)
  let S : Set V := {v : V | μ {v} ≠ 0}
  let E1 : Set (ℕ → V) := ⋂ a ∈ S, Q11 μ {a}
  let E2 : Set (ℕ → V) := Q14 μ
  let E3 : Set (ℕ → V) := ⋂ M : ℕ, Q11 μ (Q6 M)
  have hE1m : MeasurableSet E1 :=
    MeasurableSet.biInter (Q15 μ) fun a _ =>
      Q3 μ (measurableSet_singleton a)
  have hE2m : MeasurableSet E2 := Q12 μ
  have hE3m : MeasurableSet E3 :=
    MeasurableSet.iInter fun M => Q3 μ (Q4 M)
  have hE1p : P E1 = 1 := by
    refine Q0 P hE1m ?_
    have hc : E1ᶜ = ⋃ a ∈ S, (Q11 μ {a})ᶜ := by
      ext x
      simp [E1]
    rw [hc]
    exact (measure_biUnion_null_iff (Q15 μ)).mpr fun a _ =>
      Q5 P (Q3 μ (measurableSet_singleton a))
        (Q28 μ (measurableSet_singleton a))
  have hE2p : P E2 = 1 := Q30 μ
  have hE3p : P E3 = 1 := by
    refine Q0 P hE3m ?_
    rw [Set.compl_iInter]
    exact measure_iUnion_null fun M =>
      Q5 P (Q3 μ (Q4 M))
        (Q28 μ (Q4 M))
  refine ⟨E1 ∩ E2 ∩ E3, (hE1m.inter hE2m).inter hE3m,
    Q18 P (hE1m.inter hE2m) hE3m (Q18 P hE1m hE2m hE1p hE2p) hE3p, ?_⟩
  rintro x ⟨⟨hx1, hx2⟩, hx3⟩ A hA
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail0 := Metric.tendsto_atTop.mp (Q20 μ) (ε / 4) (by linarith)
  obtain ⟨M, hM⟩ := htail0
  have hμtail : μ.real (Q6 M) < ε / 4 := by
    have h0 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
    exact h0
  let Ahead : Set V := A \ Q6 M
  let Atail : Set V := A ∩ Q6 M
  have hAhead_fin : Ahead.Finite := by
    have hsub : Ahead ⊆ ⋃ k ∈ Finset.range M, (Prod.mk k) '' {r : ℝ | (k, r) ∈ A} := by
      intro ⟨k, r⟩ hkr
      simp only [Ahead, Set.mem_sdiff, Q6, Set.mem_ofPred_eq, not_le] at hkr
      exact Set.mem_biUnion (Finset.mem_range.mpr hkr.2) ⟨r, hkr.1, rfl⟩
    exact (Set.Finite.biUnion (Finset.finite_toSet (Finset.range M)) fun k _ =>
      (hA k).image (Prod.mk k)).subset hsub
  let F : Finset V := hAhead_fin.toFinset
  have hFcoe : (F : Set V) = Ahead := Set.Finite.coe_toFinset hAhead_fin
  have hhatom : ∀ a : V, μ {a} ≠ 0 → x ∈ Q11 μ {a} := fun a ha => by
    have h := Set.mem_iInter.mp hx1 a
    exact Set.mem_iInter.mp h ha
  have hhead_lim : Tendsto (OMA.S_mo_107177.empirical x Ahead) atTop (𝓝 (μ.real Ahead)) := by
    rw [← hFcoe]
    exact Q21 μ hhatom hx2 F
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 4) (by linarith)
  have htail_lim : Tendsto (OMA.S_mo_107177.empirical x (Q6 M)) atTop
      (𝓝 (μ.real (Q6 M))) := Set.mem_iInter.mp hx3 M
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by linarith)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hdisj : Disjoint Ahead Atail := Set.disjoint_left.mpr fun _ hp1 hp2 => hp1.2 hp2.2
  have hunion : A = Ahead ∪ Atail := (Set.sdiff_union_inter A (Q6 M)).symm
  have hAtail_meas : MeasurableSet Atail :=
    (Q8 hA).inter (Q4 M)
  have hemp_add : OMA.S_mo_107177.empirical x A n =
      OMA.S_mo_107177.empirical x Ahead n + OMA.S_mo_107177.empirical x Atail n := by
    conv_lhs => rw [hunion]
    exact Q7 x hdisj n
  have hμ_add : μ.real A = μ.real Ahead + μ.real Atail := by
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj hAtail_meas
  have h1 : |OMA.S_mo_107177.empirical x Ahead n - μ.real Ahead| < ε / 4 := by
    simpa [Real.dist_eq] using hN1 n (le_trans (le_max_left _ _) hn)
  have h2 : |OMA.S_mo_107177.empirical x (Q6 M) n - μ.real (Q6 M)| < ε / 4 := by
    simpa [Real.dist_eq] using hN2 n (le_trans (le_max_right _ _) hn)
  have h2' : OMA.S_mo_107177.empirical x (Q6 M) n < ε / 2 := by
    have := (abs_lt.mp h2).2
    linarith
  have h3 : OMA.S_mo_107177.empirical x Atail n ≤ OMA.S_mo_107177.empirical x (Q6 M) n :=
    Q33 x Set.inter_subset_right n
  have h3' : 0 ≤ OMA.S_mo_107177.empirical x Atail n := Q23 x Atail n
  have h4 : μ.real Atail ≤ μ.real (Q6 M) := measureReal_mono Set.inter_subset_right
  have h4' : 0 ≤ μ.real Atail := measureReal_nonneg
  rw [Real.dist_eq, hemp_add, hμ_add]
  have h1' := abs_lt.mp h1
  rw [abs_lt]
  constructor <;> linarith

/-- Atomless probability measure supported on slice `{j} × [0, 1]`. -/
noncomputable def Q2 (j : ℕ) : Measure V :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (Prod.mk j)

lemma Q9 :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

lemma Q17 (j : ℕ) :
    IsProbabilityMeasure (Q2 j) := by
  have := Q9
  exact Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable

lemma Q22 (j : ℕ) :
    Q2 j {p : V | p.1 = j} = 1 := by
  have := Q9
  have hmeas : MeasurableSet {p : V | p.1 = j} := measurable_fst (measurableSet_singleton j)
  rw [Q2, Measure.map_apply measurable_prodMk_left hmeas]
  have hpre : Prod.mk j ⁻¹' {p : V | p.1 = j} = Set.univ := by
    ext r
    simp
  rw [hpre, measure_univ]

lemma Q10 (j : ℕ) {A : Set V}
    (hA : MeasurableSet A) (hfin : {r : ℝ | (j, r) ∈ A}.Finite) :
    (Q2 j).real A = 0 := by
  have h0 : Q2 j A = 0 := by
    rw [Q2, Measure.map_apply measurable_prodMk_left hA]
    refine le_antisymm ?_ zero_le
    calc
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Prod.mk j ⁻¹' A)
          ≤ volume (Prod.mk j ⁻¹' A) := Measure.restrict_le_self _
      _ = 0 := hfin.countable.measure_zero volume
  simp [Measure.real, h0]

lemma Q31 (j : ℕ) {G : Set (Set V)}
    (hG : OMA.S_mo_107177.universallyGlivenkoCantelli G) :
    ∃ (x : ℕ → V) (n : ℕ), 1 ≤ n ∧ (∀ k : ℕ, (x k).1 = j) ∧
      ∀ A ∈ G, |OMA.S_mo_107177.empirical x A n - (Q2 j).real A| < 1 / 2 := by
  have : IsProbabilityMeasure (Q2 j) := Q17 j
  let P : Measure (ℕ → V) := Measure.infinitePi (fun _ : ℕ => Q2 j)
  obtain ⟨E, hEm, hEp, hEprop⟩ := hG (Q2 j) inferInstance
  let Slice : Set V := {p : V | p.1 = j}
  have hSlicem : MeasurableSet Slice := measurable_fst (measurableSet_singleton j)
  let Ωj : Set (ℕ → V) := ⋂ k : ℕ, (fun x : ℕ → V => x k) ⁻¹' Slice
  have hΩm : MeasurableSet Ωj :=
    MeasurableSet.iInter fun k => hSlicem.preimage (measurable_pi_apply k)
  have hΩp : P Ωj = 1 := by
    refine Q0 P hΩm ?_
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun k => ?_
    have hpre : ((fun x : ℕ → V => x k) ⁻¹' Slice)ᶜ = (fun x : ℕ → V => x k) ⁻¹' Sliceᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hSlicem.compl,
      Measure.infinitePi_map_eval]
    exact Q5 (Q2 j) hSlicem (Q22 j)
  have hInter : P (E ∩ Ωj) = 1 := Q18 P hEm hΩm hEp hΩp
  have hne : (E ∩ Ωj).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hInter
    exact zero_ne_one hInter
  obtain ⟨x, hxE, hxΩ⟩ := hne
  obtain ⟨N, hN⟩ := hEprop x hxE (1 / 2) (by norm_num)
  refine ⟨x, max N 1, le_max_right N 1, fun k => ?_, fun A hA => hN (max N 1) (le_max_left N 1) A hA⟩
  exact Set.mem_iInter.mp hxΩ k

lemma Q26 :
    ¬ ∃ G : ℕ → Set (Set V), C = (⋃ j, G j) ∧
      ∀ j, OMA.S_mo_107177.universallyGlivenkoCantelli (G j) := by
  rintro ⟨G, hC, hG⟩
  choose x n hn hx hbound using fun j => Q31 j (hG j)
  let F : ℕ → Finset ℝ := fun j => (Finset.range (n j)).image (fun k => (x j k).2)
  let Astar : Set V := {p : V | p.2 ∈ F p.1}
  have hAstar_mem : Astar ∈ C := by
    intro k
    have hEq : {r : ℝ | (k, r) ∈ Astar} = (F k : Set ℝ) := by
      ext r
      simp [Astar]
    rw [hEq]
    exact (F k).finite_toSet
  have hAstar_union : Astar ∈ ⋃ j, G j := by rwa [← hC]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hAstar_union
  have hμ0 : (Q2 j).real Astar = 0 :=
    Q10 j (Q8 hAstar_mem) (hAstar_mem j)
  have hemp1 : OMA.S_mo_107177.empirical (x j) Astar (n j) = 1 := by
    refine Q19 (x j) Astar (hn j) fun k hk => ?_
    show (x j k).2 ∈ F (x j k).1
    rw [hx j k]
    exact Finset.mem_image_of_mem (fun k => (x j k).2) (Finset.mem_range.mpr hk)
  have hlt := hbound j Astar hj
  rw [hemp1, hμ0] at hlt
  norm_num at hlt

end N0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107177.main) := by
  intro hmain
  have h := hmain N0.V N0.C
    (fun _ hA => N0.Q8 hA)
    N0.Q25
  exact N0.Q26 h

import OMAStatements.S_mo_101590

open scoped MeasureTheory NNReal

namespace FiltrationCounterexample

open MeasureTheory

abbrev Interval := Set.Ioo (1 : ℝ) 2

abbrev Sample := Interval × Bool

def time (ω : Sample) : ℝ≥0 := ⟨ω.1, by linarith [ω.1.property.1]⟩

noncomputable def process (t : ℝ≥0) (ω : Sample) : ℝ :=
  if t = 0 then ω.1
  else if ω.2 = true ∧ ((t : ℝ) = (ω.1 : ℝ) - 1 ∨ (ω.1 : ℝ) < t) then 1 else 0

abbrev countableDifferences : MeasurableSpace Sample where
  MeasurableSet' A := {r : Interval | ¬ ((r, false) ∈ A ↔ (r, true) ∈ A)}.Countable
  measurableSet_empty := by simp
  measurableSet_compl A hA := by
    apply hA.mono
    intro r hr h
    exact hr (by simpa only [Set.mem_compl_iff] using not_congr h)
  measurableSet_iUnion A hA := by
    apply (Set.countable_iUnion hA).mono
    intro r hr
    by_contra h
    apply hr
    simp only [Set.mem_iUnion] at h ⊢
    exact exists_congr fun n => by
      by_contra hn
      exact h ⟨n, hn⟩

lemma stopped_comap_le (t : ℝ≥0) :
    MeasurableSpace.comap (fun ω => process (min (time ω) t) ω) inferInstance ≤
      countableDifferences := by
  rintro A ⟨B, _, rfl⟩
  change {r : Interval | ¬
    (process (min (time (r, false)) t) (r, false) ∈ B ↔
     process (min (time (r, true)) t) (r, true) ∈ B)}.Countable
  apply ((Set.countable_singleton ((t : ℝ) + 1)).preimage
    (f := fun r : Interval => (r : ℝ)) Subtype.val_injective).mono
  intro r hr
  by_contra h
  have hne : (t : ℝ) ≠ (r : ℝ) - 1 := by
    intro he
    apply h
    change (r : ℝ) = (t : ℝ) + 1
    linarith
  have hval : (↑(min (time (r, false)) t) : ℝ) = min (r : ℝ) (t : ℝ) := rfl
  have hdiff : (↑(min (time (r, false)) t) : ℝ) ≠ (r : ℝ) - 1 := by
    rw [hval]
    intro he
    rcases min_choice (r : ℝ) (t : ℝ) with hmin | hmin
    · rw [hmin] at he
      linarith
    · exact hne (hmin.symm.trans he)
  have hle : (↑(min (time (r, false)) t) : ℝ) ≤ (r : ℝ) := by
    rw [hval]
    exact min_le_left _ _
  have heq : time (r, true) = time (r, false) := rfl
  apply hr
  rw [heq]
  simp only [process, hdiff, not_lt.mpr hle, false_or, and_false, if_false,
    Bool.false_eq_true]

lemma event_measurable {m : MeasurableSpace Sample} (hX : ∀ t, Measurable[m] (process t))
    (t : ℝ≥0) (s : ℝ≥0) (hs : s ≤ t) :
    MeasurableSet[(Filtration.natural process (fun t => (hX t).stronglyMeasurable)) t]
      ((process s) ⁻¹' ({1} : Set ℝ)) := by
  apply (le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (process j) inferInstance) s hs :
    MeasurableSpace.comap (process s) inferInstance ≤
      (Filtration.natural process (fun t => (hX t).stronglyMeasurable)) t)
  exact comap_measurable _ (measurableSet_singleton _)

lemma zero_measurable {m : MeasurableSpace Sample} (hX : ∀ t, Measurable[m] (process t))
    (t : ℝ≥0) :
    Measurable[(Filtration.natural process (fun t => (hX t).stronglyMeasurable)) t]
      (fun ω => (ω.1 : ℝ)) := by
  have h : MeasurableSpace.comap (process 0) inferInstance ≤
      (Filtration.natural process (fun t => (hX t).stronglyMeasurable)) t :=
    le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (process j) inferInstance) 0 zero_le
  have heq : process 0 = fun ω => (ω.1 : ℝ) := by
    funext ω
    simp [process]
  rw [← heq]
  exact Measurable.of_comap_le h

lemma event_before_stop {m : MeasurableSpace Sample}
    (hX : ∀ t, Measurable[m] (process t)) (t : ℝ≥0) :
    MeasurableSet[(Filtration.natural process (fun t => (hX t).stronglyMeasurable)) t]
      ({ω : Sample | ω.2 = true} ∩ {ω | time ω ≤ t}) := by
  let := (Filtration.natural process (fun t => (hX t).stronglyMeasurable)) t
  have hzero : Measurable (fun ω : Sample => (ω.1 : ℝ)) := zero_measurable hX t
  by_cases ht : 1 < (t : ℝ)
  · let s : ℝ≥0 := ⟨(t : ℝ) - 1, by linarith⟩
    have hs : s ≤ t := by change (t : ℝ) - 1 ≤ (t : ℝ); linarith
    have htm : t ≠ 0 := by intro h; norm_num [h] at ht
    have hsm : s ≠ 0 := by
      intro h
      have h' := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
      change (t : ℝ) - 1 = 0 at h'
      linarith
    have hsplit :
        {ω : Sample | ω.2 = true} ∩ {ω | time ω ≤ t} =
          ({ω : Sample | (ω.1 : ℝ) < t} ∩ (process t) ⁻¹' {1}) ∪
            ({ω : Sample | (ω.1 : ℝ) = t} ∩ (process s) ⁻¹' {1}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, process, htm, hsm, if_false]
      change (ω.2 = true ∧ (ω.1 : ℝ) ≤ t) ↔ _
      have hsval : (s : ℝ) = (t : ℝ) - 1 := rfl
      rcases lt_trichotomy (ω.1 : ℝ) (t : ℝ) with hlt | heq | hgt
      · simp [hlt, hlt.le, hlt.ne]
      · simp [heq, hsval]
      · simp [hgt.not_ge, hgt.ne', hgt.not_gt]
    rw [hsplit]
    exact ((measurableSet_lt hzero measurable_const).inter (event_measurable hX t t le_rfl)).union
      ((measurableSet_eq_fun hzero measurable_const).inter (event_measurable hX t s hs))
  · have hnone : {ω : Sample | time ω ≤ t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      change ¬ (ω.1 : ℝ) ≤ t
      exact not_le.mpr ((not_lt.mp ht).trans_lt ω.1.property.1)
    rw [hnone, Set.inter_empty]
    exact MeasurableSet.empty

end FiltrationCounterexample

open MeasureTheory FiltrationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101590.main) := by
  classical
  intro H
  have hr : Measurable (fun ω : Sample => (ω.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hb : Measurable (fun ω : Sample => ω.2) := measurable_snd
  have hX (t : ℝ≥0) : Measurable (process t) := by
    by_cases ht : t = 0
    · have heq : process t = fun ω => (ω.1 : ℝ) := by
        funext ω
        simp [process, ht]
      rw [heq]
      exact hr
    · have heq : process t = fun ω =>
          if ω.2 = true ∧ ((t : ℝ) = (ω.1 : ℝ) - 1 ∨ (ω.1 : ℝ) < t) then 1 else 0 := by
        funext ω
        simp only [process, ht, if_false]
      rw [heq]
      exact measurable_const.piecewise
        ((measurableSet_eq_fun hb measurable_const).inter
          ((measurableSet_eq_fun measurable_const (hr.sub measurable_const)).union
            (measurableSet_lt hr measurable_const))) measurable_const
  have hT : IsStoppingTime (Filtration.natural process (fun t => (hX t).stronglyMeasurable))
      (fun ω => (time ω : WithTop ℝ≥0)) := by
    intro t
    simp only [WithTop.coe_le_coe]
    change MeasurableSet[(Filtration.natural process (fun t => (hX t).stronglyMeasurable)) t]
      {ω : Sample | (ω.1 : ℝ) ≤ (t : ℝ)}
    exact measurableSet_le (zero_measurable hX t) measurable_const
  have hbound (ω : Sample) : time ω ≤ 2 := ω.1.property.2.le
  have heq := H Sample process hX time hT ⟨2, hbound⟩
  let A : Set Sample := {ω | ω.2 = true}
  have hA : MeasurableSet[hT.measurableSpace] A := by
    rw [hT.measurableSet]
    constructor
    · refine (le_iSup
        (Filtration.natural process (fun t => (hX t).stronglyMeasurable) : ℝ≥0 → MeasurableSpace Sample)
        (2 : ℝ≥0)) A ?_
      have h := event_before_stop hX 2
      have huniv : {ω : Sample | time ω ≤ 2} = Set.univ := Set.eq_univ_of_forall hbound
      rw [huniv, Set.inter_univ] at h
      exact h
    · intro t
      simpa only [WithTop.coe_le_coe] using event_before_stop hX t
  rw [heq] at hA
  have hm : MeasurableSet[countableDifferences] A := iSup_le stopped_comap_le _ hA
  change {r : Interval | ¬ ((r, false) ∈ A ↔ (r, true) ∈ A)}.Countable at hm
  have hc : (Set.univ : Set Interval).Countable := by
    simpa [countableDifferences, A] using hm
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_univ_iff.mp hc : (Set.Ioo (1 : ℝ) 2).Countable)
  rw [Cardinal.mk_Ioo_real (by norm_num : (1 : ℝ) < 2)] at hcard
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcard

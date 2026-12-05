import OMAStatements.S_mo_446314

open Set MeasureTheory
open OMA.S_mo_446314

private theorem push_ordered (lower upper : Rates) (h : Pair) (m : Mark)
    (ordered : h.1.Sublist h.2) :
    (push lower upper h m).1.Sublist (push lower upper h m).2 := by
  classical
  unfold push
  split
  · exact ordered.cons_cons _
  · exact ordered.cons _

private theorem ordered_folds (lower upper : Rates) (h : Pair) (marks : List Mark)
    (ordered : h.1.Sublist h.2) :
    ((marks.foldl (push lower upper) h).1).Sublist ((marks.foldl (push lower upper) h).2) := by
  induction marks generalizing h with
  | nil => exact ordered
  | cons mark marks ih => exact ih _ (push_ordered lower upper h mark ordered)

private theorem recover_upper (lower upper : Rates) (h : Pair) (marks : List Mark) :
    (marks.foldl (push lower upper) h).2 = (marks.map Prod.fst).reverse ++ h.2 := by
  induction marks generalizing h with
  | nil => simp
  | cons mark marks ih => simp [ih, push]

private theorem only_if_upper_point (lower upper : Rates) (h : Pair) (marks : List Mark)
    (ordered : h.1.Sublist h.2) (t : ℝ) (j : ℕ) :
    t ∈ ((marks.take j).foldl (push lower upper) h).1 →
      t ∈ ((marks.take j).map Prod.fst).reverse ++ h.2 := by
  intro ht
  rw [← recover_upper lower upper h (marks.take j)]
  exact (ordered_folds lower upper h (marks.take j) ordered).subset ht

private theorem acceptance_probability (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ a / b ∧ a / b ≤ 1 := by
  have hb : 0 ≤ b := ha.trans hab
  refine ⟨div_nonneg ha hb, ?_⟩
  rcases hb.eq_or_lt with hb | hb
  · simp [← hb]
  · exact (div_le_one hb).2 hab

private theorem integrated_rate (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in Ico (0 : ℝ) 1,
      (Ico 0 (a / b)).indicator (fun _ : ℝ => b * c) u) = a * c := by
  have hRatio := acceptance_probability a b ha hab
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr (Ico_subset_Ico_right hRatio.2)]
  rw [setIntegral_const, Measure.real_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hRatio.1]
  simp only [smul_eq_mul]
  by_cases hb : b = 0
  · have ha0 : a = 0 := le_antisymm (hb ▸ hab) ha
    simp [hb, ha0]
  · rw [← mul_assoc, div_mul_cancel₀ _ hb]

private theorem next_mark_rate (lower upper : Rates) (hRates : OrderedRates lower upper)
    (state : Pair) (hSub : state.1.Sublist state.2) (t c : ℝ) (hPast : Precedes t state.2) :
    (∫ u in Ico (0 : ℝ) 1,
      {u : ℝ | retained lower upper state (t, u)}.indicator (fun _ => upper t state.2 * c) u) =
      lower t state.1 * c := by
  have hr := hRates t state.1 state.2 hSub hPast
  exact integrated_rate (lower t state.1) (upper t state.2) c hr.1 hr.2

private theorem integrated_extra_rate (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in Ico (0 : ℝ) 1,
      (Ico (a / b) 1).indicator (fun _ : ℝ => b * c) u) = (b - a) * c := by
  have hRatio := acceptance_probability a b ha hab
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr (Ico_subset_Ico_left hRatio.1)]
  rw [setIntegral_const, Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hRatio.2)]
  simp only [smul_eq_mul]
  by_cases hb : b = 0
  · have ha0 : a = 0 := le_antisymm (hb ▸ hab) ha
    simp [hb, ha0]
  · have hCancel : a / b * b = a := div_mul_cancel₀ a hb
    rw [← mul_assoc, sub_mul, one_mul, hCancel]

private theorem rejection_interval (lower upper : Rates) (state : Pair) (t u : ℝ)
    (hU : u ∈ Ico (0 : ℝ) 1) :
    ¬ retained lower upper state (t, u) ↔
      u ∈ Ico (lower t state.1 / upper t state.2) 1 := by
  simp [retained, hU.1, hU.2]

private theorem next_extra_rate (lower upper : Rates) (hRates : OrderedRates lower upper)
    (state : Pair) (hSub : state.1.Sublist state.2) (t c : ℝ) (hPast : Precedes t state.2) :
    (∫ u in Ico (0 : ℝ) 1,
      {u : ℝ | ¬ retained lower upper state (t, u)}.indicator (fun _ => upper t state.2 * c) u) =
      (upper t state.2 - lower t state.1) * c := by
  have hr := hRates t state.1 state.2 hSub hPast
  rw [← integrated_extra_rate (lower t state.1) (upper t state.2) c hr.1 hr.2]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hU
  have h := rejection_interval lower upper state t u hU
  simp [Set.indicator, h]

private theorem chronological_prefix (lower upper : Rates) (hRates : OrderedRates lower upper)
    (state : Pair) (hOrder : state.1.Sublist state.2) (marks : List Mark)
    (hTime : Consecutive state.2 marks) :
    ∀ j m, marks[j]? = some m →
      let before := (marks.take j).foldl (push lower upper) state
      before.1.Sublist before.2 ∧ Precedes m.1 before.2 ∧
      0 ≤ lower m.1 before.1 / upper m.1 before.2 ∧ lower m.1 before.1 / upper m.1 before.2 ≤ 1 := by
  induction marks generalizing state with
  | nil => simp
  | cons mark marks ih =>
    intro j m hIndex
    cases j with
    | zero =>
      simp at hIndex
      subst m
      rw [Consecutive] at hTime
      have hr := hRates mark.1 state.1 state.2 hOrder hTime.1
      exact ⟨hOrder, hTime.1, acceptance_probability _ _ hr.1 hr.2⟩
    | succ j =>
      rw [Consecutive] at hTime
      exact ih (push lower upper state mark) (push_ordered lower upper state mark hOrder)
        hTime.2 j m hIndex

theorem OMA.solution : type_of% @OMA.S_mo_446314.main := by
  refine ⟨?_, chronological_prefix, ?_⟩
  · intro lower upper state marks hOrder j
    have hPrefix := ordered_folds lower upper state (marks.take j) hOrder
    exact ⟨hPrefix, recover_upper lower upper state (marks.take j),
      fun t ht => only_if_upper_point lower upper state marks hOrder t j ht, fun _ => hPrefix.countP_le⟩
  · intro lower upper hRates state hSub t c hPast
    exact ⟨next_mark_rate lower upper hRates state hSub t c hPast,
      next_extra_rate lower upper hRates state hSub t c hPast⟩

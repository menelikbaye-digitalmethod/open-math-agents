import OMAStatements.S_mo_225096
import Mathlib

namespace MO225096

open MeasureTheory

noncomputable def fL (L : ℝ) : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1 / 2) + (Set.Icc L (L + 1)).indicator (fun _ => 1 / 2)

noncomputable def g0 : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1)

lemma int_ind (a b c : ℝ) (hab : a ≤ b) :
    Integrable ((Set.Icc a b).indicator (fun _ => c)) ∧
      ∫ x, (Set.Icc a b).indicator (fun _ => c) x = (b - a) * c := by
  refine ⟨(continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator
    measurableSet_Icc, ?_⟩
  rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]

lemma f_pdf (L : ℝ) (hL : 2 ≤ L) : Measurable (fL L) ∧ (∀ x, 0 ≤ fL L x) ∧
    (∀ x, x < 0 → fL L x = 0) ∧ Integrable (fL L) ∧ ∫ x, fL L x = 1 := by
  refine ⟨(measurable_const.indicator measurableSet_Icc).add
    (measurable_const.indicator measurableSet_Icc), fun x => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold fL
    simp only [Pi.add_apply]
    apply add_nonneg <;> apply Set.indicator_nonneg <;> intros <;> norm_num
  · unfold fL
    simp only [Pi.add_apply]
    rw [Set.indicator_of_notMem (by simp; intro; linarith),
      Set.indicator_of_notMem (by simp; intro; linarith)]
    simp
  · exact (int_ind 0 1 _ (by norm_num)).1.add (int_ind L (L + 1) _ (by linarith)).1
  · unfold fL
    rw [integral_add' (int_ind 0 1 _ (by norm_num)).1 (int_ind L (L + 1) _ (by linarith)).1,
      (int_ind 0 1 _ (by norm_num)).2, (int_ind L (L + 1) _ (by linarith)).2]
    ring

lemma g_pdf : Measurable g0 ∧ (∀ x, 0 ≤ g0 x) ∧
    (∀ x, x < 0 → g0 x = 0) ∧ Integrable g0 ∧ ∫ x, g0 x = 1 := by
  refine ⟨measurable_const.indicator measurableSet_Icc, fun x => ?_, fun x hx => ?_,
    (int_ind 0 1 _ (by norm_num)).1, ?_⟩
  · unfold g0; apply Set.indicator_nonneg; intros; norm_num
  · unfold g0; rw [Set.indicator_of_notMem (by simp; intro; linarith)]
  · unfold g0; rw [(int_ind 0 1 _ (by norm_num)).2]; norm_num

lemma sqrt_eq (L : ℝ) (hL : 2 ≤ L) :
    (fun x => Real.sqrt (fL L x * g0 x)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => Real.sqrt (1 / 2)) := by
  funext x
  unfold fL g0
  simp only [Pi.add_apply]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have hx2 : x ∉ Set.Icc L (L + 1) := by
      simp only [Set.mem_Icc] at hx ⊢; intro h; linarith [h.1, hx.2]
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_notMem hx2,
      Set.indicator_of_mem hx]
    norm_num
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

lemma bc (L : ℝ) (hL : 2 ≤ L) : -Real.log (∫ x, Real.sqrt (fL L x * g0 x)) < 1 := by
  rw [sqrt_eq L hL, (int_ind 0 1 _ (by norm_num)).2]
  simp only [sub_zero, one_mul]
  rw [Real.log_sqrt (by norm_num), one_div, Real.log_inv]
  have := Real.log_two_lt_d9
  linarith

noncomputable def h1 (L : ℝ) : ℝ → ℝ :=
  (Set.Icc L (L + 1)).indicator (fun x => Real.log (1 + x) / 2)
noncomputable def h2 : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun x => Real.log (1 + x) / 2)

lemma integrand_eq (L : ℝ) (hL : 2 ≤ L) :
    (fun x => Real.log (1 + x) * (fL L x - g0 x)) = fun x => h1 L x - h2 x := by
  funext x
  unfold fL g0 h1 h2
  simp only [Pi.add_apply]
  by_cases ha : x ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hb : x ∈ Set.Icc L (L + 1)
  · exfalso; linarith [ha.2, hb.1]
  · simp [ha, hb] <;> ring
  · simp [ha, hb] <;> ring
  · simp [ha, hb]

lemma cont (a b : ℝ) (ha : 0 ≤ a) : ContinuousOn (fun x => Real.log (1 + x) / 2) (Set.Icc a b) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.log (by fun_prop)
  intro x hx
  have := hx.1
  linarith

lemma h1_int (L : ℝ) (hL : 0 ≤ L) : Integrable (h1 L) :=
  ((cont L (L + 1) hL).integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

lemma h2_int : Integrable h2 :=
  ((cont 0 1 le_rfl).integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

lemma A_ge (L : ℝ) (hL : 2 ≤ L) :
    Real.log (1 + L) / 2 ≤ ∫ x in Set.Ioi 0, h1 L x := by
  unfold h1
  rw [setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.2 (fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])]
  have := setIntegral_ge_of_const_le (μ := volume) (c := Real.log (1 + L) / 2)
    (f := fun x => Real.log (1 + x) / 2) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (fun x hx => by
      have := Real.log_le_log (by linarith) (show 1 + L ≤ 1 + x by linarith [hx.1])
      linarith)
    ((cont L (L + 1) (by linarith)).integrableOn_compact isCompact_Icc)
  rw [measureReal_def, Real.volume_Icc, show L + 1 - L = 1 by ring] at this
  simpa using this

lemma B_le : ∫ x in Set.Ioi 0, h2 x ≤ Real.log 2 / 2 := by
  unfold h2
  rw [setIntegral_indicator measurableSet_Icc]
  have hs : volume (Set.Ioi (0 : ℝ) ∩ Set.Icc 0 1) ≤ volume (Set.Icc (0 : ℝ) 1) :=
    measure_mono Set.inter_subset_right
  have hfin : volume (Set.Ioi (0 : ℝ) ∩ Set.Icc 0 1) < ⊤ :=
    lt_of_le_of_lt hs (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hb := norm_setIntegral_le_of_norm_le_const (C := Real.log 2 / 2)
    (f := fun x => Real.log (1 + x) / 2) hfin (fun x hx => by
      have h0 : 0 ≤ x := hx.2.1
      have h1 : x ≤ 1 := hx.2.2
      have l0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      have l1 : Real.log (1 + x) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith)
  have hr : volume.real (Set.Ioi (0 : ℝ) ∩ Set.Icc 0 1) ≤ 1 := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hs
    rw [Real.volume_Icc] at this
    simpa using this
  have hl : 0 ≤ Real.log 2 / 2 := by have := Real.log_pos one_lt_two; positivity
  have hr0 : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ Set.Icc 0 1) := measureReal_nonneg
  exact (Real.le_norm_self _).trans (hb.trans (by nlinarith))

theorem disproof : ¬ (type_of% @OMA.S_mo_225096.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos
  set L : ℝ := max 2 (Real.exp (2 * C + 2))
  have hL : 2 ≤ L := le_max_left _ _
  have hLe : Real.exp (2 * C + 2) ≤ L := le_max_right _ _
  have hint : IntegrableOn (fun x => Real.log (1 + x) * (fL L x - g0 x)) (Set.Ioi 0) := by
    rw [integrand_eq L hL]
    exact ((h1_int L (by linarith)).sub h2_int).integrableOn
  have hb := hC (fL L) g0 (f_pdf L hL) g_pdf hint (bc L hL)
  rw [integrand_eq L hL, integral_sub (h1_int L (by linarith)).integrableOn h2_int.integrableOn] at hb
  have hA := A_ge L hL
  have hB := B_le
  have hlog : 2 * C + 2 ≤ Real.log (1 + L) := by
    rw [← Real.log_exp (2 * C + 2)]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have := Real.log_two_lt_d9
  have := (le_abs_self _).trans hb
  linarith

end MO225096

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225096.main) := MO225096.disproof

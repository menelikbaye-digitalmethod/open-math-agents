import OMAStatements.S_mo_315664

open Set MeasureTheory Metric OMA.S_mo_315664
open scoped ENNReal

private theorem fails (F : Set ℝ → Prop)
    (two : ∀ x y : ℝ, ∀ r : ℝ, 0 < r → F (ball x r ∪ ball y r)) :
    ¬ Differentiates F := by
  classical
  intro H
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQ : volume Q = 0 := (Set.countable_range _).measure_zero _
  obtain ⟨U, hQU, hU, hμ⟩ := Q.exists_isOpen_lt_of_lt (μ := volume) 1 (by simp [hQ])
  have hUf : volume U < ∞ := hμ.trans_le le_top
  let f : ℝ → ℝ := U.indicator (fun _ => 1)
  have hf : Integrable f := (integrable_indicator_iff hU.measurableSet).2
    (integrableOn_const hUf.ne)
  have hall : ∀ᵐ x ∂volume, x ∈ U := by
    filter_upwards [H f hf] with x hx
    by_contra hxU
    obtain ⟨δ, hδ, hclose⟩ := hx (1/2) (by norm_num)
    obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (show x < x + δ/2 by linarith)
    have hq : (q : ℝ) ∈ U := hQU ⟨q, rfl⟩
    obtain ⟨t, ht, hball⟩ := Metric.isOpen_iff.mp hU q hq
    let r := min t (δ/2)
    have hr : 0 < r := lt_min ht (by linarith)
    have hrt : r ≤ t := min_le_left _ _
    have hrδ : r ≤ δ/2 := min_le_right _ _
    let A := ball x r
    let B := ball (q : ℝ) r
    have hBU : B ⊆ U := (ball_subset_ball hrt).trans hball
    have hsub : A ∪ B ⊆ ball x δ := by
      apply union_subset (ball_subset_ball (by linarith : r ≤ δ))
      apply ball_subset_ball'
      rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ (q : ℝ) - x)]
      linarith
    have hpos : 0 < volume (A ∪ B) := (Metric.measure_ball_pos volume x hr).trans_le
      (measure_mono subset_union_left)
    have hden : 0 < volume.real (A ∪ B) := by
      apply ENNReal.toReal_pos hpos.ne'
      exact ((isBounded_ball.union isBounded_ball : Bornology.IsBounded (A ∪ B)).measure_lt_top).ne
    have hlenA : volume.real A = 2*r := Real.volume_real_ball hr.le
    have hlenB : volume.real B = 2*r := Real.volume_real_ball hr.le
    have hup := measureReal_union_le (μ := volume) A B
    have hint : (∫ y in B, f y) = volume.real B := by
      calc
        _ = ∫ _ : ℝ in B, (1 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_ball
          exact fun y hy => Set.indicator_of_mem (hBU hy) _
        _ = _ := by simp
    have hlow : (∫ y in B, f y) ≤ ∫ y in A ∪ B, f y := by
      apply setIntegral_mono_set hf.integrableOn _ subset_union_right.eventuallyLE
      exact Filter.Eventually.of_forall (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hc := hclose (A ∪ B) (two x q r hr) (Or.inl (mem_ball_self hr)) hsub hpos
    rw [show f x = 0 from Set.indicator_of_notMem hxU _, sub_zero] at hc
    have hlt := (div_lt_iff₀ hden).mp (lt_of_le_of_lt (le_abs_self _) hc)
    linarith [hint, hlenA, hlenB, hup, hlow]
  have heq : U =ᵐ[volume] (Set.univ : Set ℝ) := by
    filter_upwards [hall] with x hx
    exact propext ⟨fun _ => Set.mem_univ x, fun _ => hx⟩
  have htotal := measure_congr heq
  simp at htotal
  exact hUf.ne htotal

theorem OMA.solution : type_of% @OMA.S_mo_315664.main := by
  classical
  refine ⟨fails _ ?_, fails _ ?_, fails _ ?_⟩
  · intro x y r _
    refine ⟨{(x-r,x+r), (y-r,y+r)}, ?_⟩
    simp [Real.ball_eq_Ioo]
  · intro x y r _
    exact ⟨isBounded_ball.union isBounded_ball, measurableSet_ball.union measurableSet_ball⟩
  · intro x y r _
    exact ⟨isBounded_ball.union isBounded_ball,
      (measurableSet_ball.union measurableSet_ball).nullMeasurableSet⟩

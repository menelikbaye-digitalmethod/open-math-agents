import OMAStatements.S_mo_262726
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_262726
open scoped Topology NNReal
noncomputable section
private def avg (x : Rows) (n : ℕ) := (∑ i : Fin (n+1), x n i endpoint) / (n+1 : ℝ)
private lemma avg_m (k n : ℕ) (h : k ≤ n) : Measurable[rowTail k] (fun x => avg x n) := by
  have hr : Measurable[rowTail k] (fun x : Rows => x n) := (Measurable.of_comap_le (le_iSup (fun j : {n : ℕ // k ≤ n} => MeasurableSpace.comap (fun x : Rows => x j.val) inferInstance) ⟨n,h⟩))
  unfold avg
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact (measurable_pi_apply endpoint).comp ((measurable_pi_apply i).comp hr)

theorem OMA.solution : type_of% @OMA.S_mo_262726.main := by
  intro Ω _ P _ B hb hi
  let X := fun i => B i 1
  have law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i => (hb i).toIsPreBrownianReal.hasLaw_eval 1
  have ind := hi.comp (fun _ f => f (1 : ℝ≥0)) (fun _ => measurable_pi_apply 1)
  have hint : Integrable (X 0) P := by
    have hid : Integrable id (gaussianReal 0 1) := by first | exact IsGaussian.integrable_id | exact integrable_id_gaussianReal | exact IsGaussian.integrable_id _ | solve_by_elim
    rw [← (law 0).map_eq] at hid
    exact hid.comp_aemeasurable (law 0).aemeasurable
  let m := ∫ w, X 0 w ∂P
  have sl := strong_law_ae_real X hint (fun i j h => ind.indepFun h) (fun i => (law i).identDistrib (law 0))
  let A : Set Rows := {x | ∀ᶠ n in atTop, m + 1/2 < avg x n}
  refine ⟨A, ?_, ?_, ?_⟩
  · intro k
    have he : A = ⋃ N : ℕ, ⋂ j : ℕ, {x | m+1/2 < avg x (k+N+j)} := by
      ext x
      simp only [A, mem_setOf_eq, eventually_atTop, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨N,h⟩
        exact ⟨N, fun j => h _ (by omega)⟩
      · rintro ⟨N,h⟩
        refine ⟨k+N, fun j hj => ?_⟩
        simpa [Nat.add_sub_of_le hj] using h (j-(k+N))
    rw [he]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => measurableSet_lt measurable_const (avg_m _ _ (by omega))
  all_goals
    have lim (d : ℝ) : ∀ᵐ w ∂P, Tendsto (avg (rows B d w)) atTop (𝓝 (m+d)) := by
      filter_upwards [sl] with w hw
      have hh := (hw.comp (tendsto_add_atTop_nat 1)).add (tendsto_const_nhds (x := d))
      apply hh.congr
      intro n
      simp [Function.comp_def, avg, rows, endpoint, X, Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_one]
      field_simp
    skip
  · change P {w | ∀ᶠ n in atTop, m + 1/2 < avg (rows B 0 w) n} = 0
    suffices hn : ∀ᵐ w ∂P, ¬ (∀ᶠ n in atTop, m + 1/2 < avg (rows B 0 w) n) by
      simpa only [not_not] using (ae_iff.mp hn) 
    filter_upwards [lim 0] with w hw
    intro ha
    have hl := hw.eventually_lt_const (show m+0 < m+1/2 by linarith)
    obtain ⟨n,hn,hn'⟩ := (Filter.Eventually.and ha hl).exists
    exact (not_lt_of_ge hn.le) hn'
  · rw [← measure_univ (μ := P)]
    apply measure_congr
    filter_upwards [lim 1] with w hw
    apply propext
    change (_ ↔ True)
    rw [iff_true]
    exact hw.eventually_const_lt (by linarith : m+1/2 < m+1)

import OMAStatements.S_mo_443415

namespace OMA.P_mo_443415

open OMA.S_mo_443415
open MeasureTheory Metric Filter Topology

private noncomputable def truncKernel (n : ℕ) (x y : Plane) : ℝ :=
  (max (Real.toEReal (-(n : ℝ))) (logKernel x y)).toReal

private lemma truncKernel_eq_of_eq (n : ℕ) {x y : Plane} (h : x = y) :
    truncKernel n x y = -(n : ℝ) := by
  simp only [truncKernel, logKernel, h, ↓reduceIte, max_bot_right]
  exact EReal.toReal_coe _

private lemma truncKernel_eq_of_ne (n : ℕ) {x y : Plane} (h : x ≠ y) :
    truncKernel n x y = max (-(n : ℝ)) (Real.log (dist x y) / (2 * Real.pi)) := by
  simp only [truncKernel, logKernel, h, ↓reduceIte]
  change (max (-(n : ℝ) : EReal) ((Real.log (dist x y) / (2 * Real.pi) : ℝ) : EReal)).toReal =
    max (-(n : ℝ)) (Real.log (dist x y) / (2 * Real.pi))
  rcases le_total (-(n : ℝ)) (Real.log (dist x y) / (2 * Real.pi)) with hle | hle
  · have hcoe : (-(n : ℝ) : EReal) ≤ ((Real.log (dist x y) / (2 * Real.pi) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr hle
    rw [max_eq_right hcoe, max_eq_right hle, EReal.toReal_coe]
  · have hcoe : ((Real.log (dist x y) / (2 * Real.pi) : ℝ) : EReal) ≤ (-(n : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr hle
    rw [max_eq_left hcoe, max_eq_left hle, ← EReal.coe_neg, EReal.toReal_coe]

private lemma continuous_truncKernel (n : ℕ) :
    Continuous (fun p : Plane × Plane => truncKernel n p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  by_cases hxy : x₀ = y₀
  · subst hxy
    let δ : ℝ := Real.exp (-(2 * Real.pi * (n : ℝ)))
    have hδ : 0 < δ := Real.exp_pos _
    have hcont_dist : ContinuousAt (fun p : Plane × Plane => dist p.1 p.2) (x₀, x₀) :=
      continuous_dist.continuousAt
    have hnhds : ∀ᶠ p : Plane × Plane in 𝓝 (x₀, x₀), dist p.1 p.2 < δ := by
      have h0 : dist x₀ x₀ < δ := by simpa using hδ
      exact hcont_dist.eventually (gt_mem_nhds h0)
    have heq : (fun p : Plane × Plane => truncKernel n p.1 p.2) =ᶠ[𝓝 (x₀, x₀)]
        fun _ => -(n : ℝ) := by
      refine hnhds.mono fun p hp => ?_
      dsimp only
      by_cases hp_eq : p.1 = p.2
      · exact truncKernel_eq_of_eq n hp_eq
      · rw [truncKernel_eq_of_ne n hp_eq]
        have hpos : 0 < dist p.1 p.2 := dist_pos.mpr hp_eq
        have hlog : Real.log (dist p.1 p.2) < -(2 * Real.pi * (n : ℝ)) := by
          rw [← Real.log_exp (-(2 * Real.pi * (n : ℝ)))]
          exact Real.log_lt_log hpos hp
        have hdiv : Real.log (dist p.1 p.2) / (2 * Real.pi) ≤ -(n : ℝ) := by
          have h2pi : 0 < 2 * Real.pi := by positivity
          rw [div_le_iff₀ h2pi]
          linarith
        exact max_eq_left hdiv
    exact (continuousAt_const (y := -(n : ℝ))).congr heq.symm
  · have hopen : IsOpen {p : Plane × Plane | p.1 ≠ p.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hnhds : {p : Plane × Plane | p.1 ≠ p.2} ∈ 𝓝 (x₀, y₀) := hopen.mem_nhds hxy
    have heq : (fun p : Plane × Plane => truncKernel n p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
        fun p => max (-(n : ℝ)) (Real.log (dist p.1 p.2) / (2 * Real.pi)) := by
      refine Filter.eventually_of_mem hnhds fun p hp => ?_
      exact truncKernel_eq_of_ne n hp
    have hdist_ne : dist x₀ y₀ ≠ 0 := dist_ne_zero.mpr hxy
    have hdist_cont : ContinuousAt (fun p : Plane × Plane => dist p.1 p.2) (x₀, y₀) :=
      continuous_dist.continuousAt
    have hcont : ContinuousAt
        (fun p : Plane × Plane => max (-(n : ℝ)) (Real.log (dist p.1 p.2) / (2 * Real.pi)))
        (x₀, y₀) := by
      refine continuousAt_const.max ?_
      exact (hdist_cont.log hdist_ne).div_const _
    exact hcont.congr heq.symm

private lemma continuous_truncPotential (μ : Measure Plane) [IsLocallyFiniteMeasure μ]
    (c : Plane) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Continuous (fun x : Plane => ∫ y in ball c r, truncKernel n x y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := 1 + dist x₀ c + r
  have hR : 0 < R := by
    have : 0 ≤ dist x₀ c := dist_nonneg
    linarith
  let C : ℝ := max (n : ℝ) |Real.log R / (2 * Real.pi)|
  have hmeas_lt : μ (ball c r) < ⊤ := isBounded_ball.measure_lt_top
  have : IsFiniteMeasure (μ.restrict (ball c r)) := ⟨by simpa using hmeas_lt⟩
  refine continuousAt_of_dominated (F := fun x y => truncKernel n x y)
    (bound := fun _ => C) (x₀ := x₀) (μ := μ.restrict (ball c r)) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    exact ((continuous_truncKernel n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.eventually_of_mem (ball_mem_nhds x₀ one_pos) fun x hx => ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    rw [Real.norm_eq_abs, abs_le]
    have hlow : -C ≤ truncKernel n x y := by
      have hCn : (n : ℝ) ≤ C := le_max_left _ _
      by_cases hxy : x = y
      · rw [truncKernel_eq_of_eq n hxy]; linarith
      · rw [truncKernel_eq_of_ne n hxy]
        linarith [le_max_left (-(n : ℝ)) (Real.log (dist x y) / (2 * Real.pi))]
    have hhigh : truncKernel n x y ≤ C := by
      have hCn : -(n : ℝ) ≤ C := by linarith [le_max_left (n : ℝ) |Real.log R / (2 * Real.pi)|]
      have hClog : Real.log R / (2 * Real.pi) ≤ C :=
        (le_abs_self _).trans (le_max_right _ _)
      by_cases hxy : x = y
      · rw [truncKernel_eq_of_eq n hxy]; exact hCn
      · rw [truncKernel_eq_of_ne n hxy]
        refine max_le hCn ?_
        have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
        have hdist_lt : dist x y < R := by
          have hx' : dist x x₀ < 1 := mem_ball.mp hx
          have hy' : dist y c < r := mem_ball.mp hy
          calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
            _ ≤ dist x x₀ + (dist x₀ c + dist c y) := by linarith [dist_triangle x₀ c y]
            _ = dist x x₀ + dist x₀ c + dist y c := by rw [dist_comm c y]; ring
            _ < 1 + dist x₀ c + r := by linarith
        have hlog_le : Real.log (dist x y) ≤ Real.log R := Real.log_le_log hdist_pos hdist_lt.le
        have hdiv : Real.log (dist x y) / (2 * Real.pi) ≤ Real.log R / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
        exact hdiv.trans hClog
    exact ⟨hlow, hhigh⟩
  · exact integrable_const C
  · refine Filter.Eventually.of_forall fun y => ?_
    exact (continuous_truncKernel n).comp (continuous_id.prodMk continuous_const) |>.continuousAt

theorem main_aux : type_of% @OMA.S_mo_443415.main := by
  intro _ μ _ _ c r hr
  refine upperSemicontinuous_iInf fun n => ?_
  have hcont : Continuous (fun x : Plane =>
      (↑(∫ y in ball c r, truncKernel n x y ∂μ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_truncPotential μ c r hr n)
  exact hcont.upperSemicontinuous

end OMA.P_mo_443415

theorem OMA.solution : type_of% @OMA.S_mo_443415.main :=
  OMA.P_mo_443415.main_aux

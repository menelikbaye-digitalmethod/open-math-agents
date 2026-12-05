import OMAStatements.S_mo_230456
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_230456

namespace OMA.P230456

/-- The open unit cube. -/
def ocube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

lemma ocube_subset (d : ℕ) : ocube d ⊆ cube d :=
  fun _ hx i => Set.Ioo_subset_Icc_self (hx i)

lemma ocube_eq (d : ℕ) : ocube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo 0 1 := by
  ext x; simp [ocube]

lemma cube_eq (d : ℕ) : cube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Icc 0 1 := by
  ext x; simp [cube]

lemma ocube_open (d : ℕ) : IsOpen (ocube d) := by
  rw [ocube_eq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

lemma cube_closed (d : ℕ) : IsClosed (cube d) := by
  rw [cube_eq]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

lemma cube_compact (d : ℕ) : IsCompact (cube d) := by
  refine Metric.isCompact_of_isClosed_isBounded (cube_closed d) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt d, fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hx i
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [h.1, h.2]
    _ = d := by simp

lemma near_ocube (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ cube d) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ z' ∈ ocube d, dist z z' < ρ := by
  set c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)) with hc
  set n := ‖c - z‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  set ε := ρ / (ρ + n + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε, div_lt_one (by positivity)]; linarith
  refine ⟨z + ε • (c - z), fun i => ?_, ?_⟩
  · have h := hz i
    have e : (z + ε • (c - z)) i = z i + ε * (1 / 2 - z i) := by simp [hc]
    rw [e]
    constructor <;> nlinarith [h.1, h.2]
  · rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith

lemma ball_pos (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ ocube d) (ρ : ℝ) (hρ : 0 < ρ) :
    0 < (cond volume (cube d)).real (Metric.ball z ρ) := by
  have hfin : volume (cube d) ≠ ⊤ := (cube_compact d).measure_lt_top.ne
  have hpos : 0 < volume (cube d ∩ Metric.ball z ρ) := by
    have h1 : 0 < volume (ocube d ∩ Metric.ball z ρ) :=
      ((ocube_open d).inter Metric.isOpen_ball).measure_pos volume ⟨z, hz, Metric.mem_ball_self hρ⟩
    exact h1.trans_le (measure_mono (Set.inter_subset_inter_left _ (ocube_subset d)))
  have hfin2 : volume (cube d ∩ Metric.ball z ρ) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt (cube_compact d).measure_lt_top).ne
  rw [measureReal_def, cond_apply (cube_closed d).measurableSet]
  refine ENNReal.toReal_pos ?_ ?_
  · exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin) hpos.ne').ne'
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      ((measure_mono Set.inter_subset_left).trans_lt' hpos).ne') hfin2

lemma exists_lb {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∀ j ∈ s, 0 < f j) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ j ∈ s, γ ≤ f j := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨m, hm, hmin⟩ := s.exists_min_image f hne
    exact ⟨f m, h m hm, hmin⟩

end OMA.P230456

open OMA.P230456

theorem OMA.solution : type_of% @OMA.S_mo_230456.main := by
  intro d r hd hr0 hr1
  obtain ⟨T, hTs, hTfin, hTcov⟩ :=
    finite_cover_balls_of_compact (cube_compact d) (show 0 < r / 4 by linarith)
  have hB : ∀ z : EuclideanSpace ℝ (Fin d), ∃ z' : EuclideanSpace ℝ (Fin d),
      z ∈ cube d → z' ∈ ocube d ∧ dist z z' < r / 4 := by
    intro z
    by_cases hz : z ∈ cube d
    · obtain ⟨z', h1, h2⟩ := near_ocube d z hz (r / 4) (by linarith)
      exact ⟨z', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose g hg using hB
  set s := hTfin.toFinset with hs
  have hp : ∀ j ∈ s, 0 < (cond volume (cube d)).real (Metric.ball (g j) (r / 2)) := by
    intro j hj
    have hjT : j ∈ T := by simpa [hs] using hj
    exact ball_pos d (g j) (hg j (hTs hjT)).1 (r / 2) (by linarith)
  obtain ⟨γ, hγ, hγle⟩ := exists_lb s _ hp
  refine ⟨s.card + 1, γ, by positivity, hγ, ?_⟩
  intro Ω _ P _ X hind hlaw t
  have hμ : IsProbabilityMeasure (cond volume (cube d)) := by
    rw [← (hlaw 0).map_eq]
    exact Measure.isProbabilityMeasure_map (hlaw 0).aemeasurable
  have hsub : {ω | (t : ℕ∞) < coveringNumber d r X ω} ⊆
      ⋃ j ∈ s, ⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball (g j) (r / 2))ᶜ := by
    intro ω hω
    by_contra hcon
    have hcon' : ∀ j ∈ s, ∃ i ∈ Finset.range t, X i ω ∈ Metric.ball (g j) (r / 2) := by
      intro j hj
      by_contra h
      push Not at h
      refine hcon (Set.mem_biUnion hj ?_)
      simp only [Set.mem_iInter]
      intro i hi
      exact h i hi
    have hle : coveringNumber d r X ω ≤ t := by
      unfold coveringNumber
      refine iInf₂_le t ?_
      intro x hx
      have hx' := hTcov hx
      simp only [Set.mem_iUnion, exists_prop] at hx'
      obtain ⟨j, hjT, hxj⟩ := hx'
      obtain ⟨i, hi, hXi⟩ := hcon' j (hTfin.mem_toFinset.mpr hjT)
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨i, hi, ?_⟩
      rw [Metric.mem_closedBall]
      have h1 := Metric.mem_ball.mp hxj
      have h2 := (hg j (hTs hjT)).2
      have h3 := Metric.mem_ball.mp hXi
      have h4 := dist_triangle x j (X i ω)
      have h5 := dist_triangle j (g j) (X i ω)
      rw [dist_comm (X i ω) (g j)] at h3
      linarith
    exact not_lt.mpr hle hω
  have hone : ∀ j ∈ s, P.real (⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball (g j) (r / 2))ᶜ)
      ≤ Real.exp (-γ * t) := by
    intro j hj
    have hU : MeasurableSet (Metric.ball (g j) (r / 2))ᶜ := Metric.isOpen_ball.measurableSet.compl
    have h1 := hind.meas_biInter (S := Finset.range t)
      (s := fun i => (X i) ⁻¹' (Metric.ball (g j) (r / 2))ᶜ) (fun i _ => ⟨_, hU, rfl⟩)
    have h2 : ∀ i, P ((X i) ⁻¹' (Metric.ball (g j) (r / 2))ᶜ)
        = cond volume (cube d) (Metric.ball (g j) (r / 2))ᶜ := fun i => by
      rw [← (hlaw i).map_eq, Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable hU]
    have h3 : P.real (⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball (g j) (r / 2))ᶜ)
        = ((cond volume (cube d)).real (Metric.ball (g j) (r / 2))ᶜ) ^ t := by
      rw [measureReal_def, h1, ENNReal.toReal_prod, measureReal_def]
      simp only [h2, Finset.prod_const, Finset.card_range]
    rw [h3, probReal_compl_eq_one_sub Metric.isOpen_ball.measurableSet]
    have h4 := hγle j hj
    have h5 : (cond volume (cube d)).real (Metric.ball (g j) (r / 2)) ≤ 1 := measureReal_le_one
    have h6 : 1 - (cond volume (cube d)).real (Metric.ball (g j) (r / 2)) ≤ Real.exp (-γ) := by
      have := Real.add_one_le_exp (-γ)
      linarith
    calc (1 - (cond volume (cube d)).real (Metric.ball (g j) (r / 2))) ^ t
        ≤ Real.exp (-γ) ^ t := pow_le_pow_left₀ (by linarith) h6 t
      _ = Real.exp (-γ * t) := by rw [← Real.exp_nat_mul]; ring_nf
  calc P.real {ω | (t : ℕ∞) < coveringNumber d r X ω}
      ≤ P.real (⋃ j ∈ s, ⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball (g j) (r / 2))ᶜ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ s, P.real (⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball (g j) (r / 2))ᶜ) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ s, Real.exp (-γ * t) := Finset.sum_le_sum hone
    _ = s.card * Real.exp (-γ * t) := by simp
    _ ≤ (s.card + 1) * Real.exp (-γ * t) := by nlinarith [Real.exp_pos (-γ * t)]

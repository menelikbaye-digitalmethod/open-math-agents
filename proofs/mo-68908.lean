import OMAStatements.S_mo_68908

-- Credit: @i-kacba
-- Uses Marcel Bischoff's orthogonality argument from the MathOverflow discussion.

open OMA.S_mo_68908 MeasureTheory Set
open scoped FourierTransform InnerProductSpace ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68908.main) := by
  intro h
  let z : Plane := EuclideanSpace.single 0 (3 : ℝ)
  let D : Set Plane := Metric.ball z 1
  let B : Set Space := Metric.ball 0 1
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < (volume : Measure Space) B := Metric.measure_ball_pos _ _ zero_lt_one
  have hBfin : (volume : Measure Space) B ≠ ∞ := measure_ball_lt_top.ne
  have hz : ‖z‖ = 3 := by simp [z]
  have hdisjoint (x : Space) (hx : x ∈ B) : x.snd ∉ D := by
    intro hxd
    have hxnorm : ‖x‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hxsnd : ‖x.snd‖ < 1 := (WithLp.norm_snd_le (p := 2) (α := Plane) (β := Plane) x).trans_lt hxnorm
    have hdist : dist x.snd z < 1 := hxd
    have htri : ‖z‖ ≤ dist x.snd z + ‖x.snd‖ := by
      simpa [dist_comm z x.snd] using dist_triangle z x.snd 0
    linarith
  let v : L2Space := indicatorConstLp 2 hB hBfin (1 : ℂ)
  have hv_pos : 0 < ‖v‖ := by
    dsimp only [v]
    rw [norm_indicatorConstLp' (by norm_num : (2 : ℝ≥0∞) ≠ 0) hBpos.ne']
    have hvol : 0 < (volume : Measure Space).real B := ENNReal.toReal_pos hBpos.ne' hBfin
    rw [norm_one, one_mul]
    exact Real.rpow_pos_of_pos hvol _
  have hzero (f : L2Space) (hf : f ∈ products D) : ⟪v, f⟫_ℂ = 0 := by
    obtain ⟨a, b, _, _, hb, hab⟩ := hf
    dsimp only [v]
    rw [L2.inner_indicatorConstLp_one hB hBfin]
    have heq : (f : Space → ℂ) =ᵐ[(volume : Measure Space).restrict B] (fun _ => 0) := by
      filter_upwards [ae_restrict_of_ae hab, ae_restrict_mem hB] with x hx hxB
      have hb0 := image_eq_zero_of_notMem_tsupport (fun h => hdisjoint x hxB (hb h))
      simp [hx, hb0]
    rw [integral_congr_ae heq, integral_zero]
  let L := (innerSL ℂ (𝓕 v)).toLinearMap
  have hle : complexFourierSpan D ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    change ⟪𝓕 v, 𝓕 f⟫_ℂ = 0
    simpa only [Lp.inner_fourier_eq] using hzero f hf
  have horth : 𝓕 v ∈ (complexFourierSpan D)ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro f hf
    exact hle hf
  have hvanish := (h D Metric.isBounded_ball).eq_zero_of_mem_orthogonal horth
  have hv_fourier : 0 < ‖𝓕 v‖ := by rwa [Lp.norm_fourier_eq]
  rw [hvanish, norm_zero] at hv_fourier
  exact (lt_irrefl 0) hv_fourier

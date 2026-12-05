import OMAStatements.S_mo_269479
import Mathlib
open scoped FourierTransform

namespace MyMO
open MeasureTheory Filter Topology

theorem nexp (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := Complex.norm_exp_le_exp_norm w

theorem bnd (h : EuclideanSpace ℝ (Fin 2) → ℂ) (hs : ∀ v, 1 ≤ ‖v‖ → h v = 0)
    (b : EuclideanSpace ℝ (Fin 2) → ℂ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ v, ‖v‖ < 1 → ‖b v‖ ≤ M)
    (K : ℝ) (z : ℂ) (hz : ‖z‖ ≤ K) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.exp (z * b v) * h v‖ ≤ Real.exp (K * M) * ‖h v‖ := by
  by_cases hv : ‖v‖ < 1
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (nexp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    exact mul_le_mul hz (hM v hv) (norm_nonneg _) ((norm_nonneg _).trans hz)
  · rw [hs v (not_lt.mp hv)]; simp

theorem entire (h : EuclideanSpace ℝ (Fin 2) → ℂ) (hh : Integrable h) (hs : ∀ v, 1 ≤ ‖v‖ → h v = 0)
    (b : EuclideanSpace ℝ (Fin 2) → ℂ) (hb : Continuous b) (M : ℝ) (hM : ∀ v, ‖v‖ < 1 → ‖b v‖ ≤ M) :
    Differentiable ℂ (fun z : ℂ => ∫ v, Complex.exp (z * b v) * h v) := by
  intro z0
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun v => Complex.exp (z * b v) * h v) volume :=
    fun z => (by fun_prop : Continuous fun v => Complex.exp (z * b v)).aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z v => Complex.exp (z * b v) * h v)
    (F' := fun z v => b v * (Complex.exp (z * b v) * h v)) (x₀ := z0)
    (bound := fun v => M * (Real.exp ((‖z0‖ + 1) * M) * ‖h v‖)) (s := Metric.ball z0 1)
    (hs := Metric.ball_mem_nhds z0 one_pos)
    (hF_meas := Eventually.of_forall fun z => hmeas z) (hF_int := ?_) (hF'_meas := ?_)
    (h_bound := ?_) (bound_integrable := ?_) (h_diff := ?_)
  · exact key.2.differentiableAt
  · refine Integrable.mono' (hh.norm.const_mul (Real.exp (‖z0‖ * M))) (hmeas z0) ?_
    exact Eventually.of_forall fun v => bnd h hs b M hM0 hM _ z0 le_rfl v
  · exact hb.aestronglyMeasurable.mul (hmeas z0)
  · refine Eventually.of_forall fun v z hz => ?_
    rw [norm_mul]
    by_cases hv : ‖v‖ < 1
    · refine mul_le_mul (hM v hv) (bnd h hs b M hM0 hM _ z ?_ v) (norm_nonneg _) hM0
      have := mem_ball_iff_norm.mp hz
      have := norm_le_norm_add_norm_sub' z z0
      linarith [norm_sub_rev z z0]
    · rw [hs v (not_lt.mp hv)]; simp
  · exact ((hh.norm.const_mul _).const_mul _)
  · refine Eventually.of_forall fun v z _ => ?_
    have := ((hasDerivAt_mul_const (b v) (x := z)).cexp).mul_const (h v)
    exact this.congr_deriv (by ring)

theorem y1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp

theorem coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
  simp [EuclideanSpace.inner_single_right]

theorem ye : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) OMA.S_mo_269479.e1 = 0 := by
  rw [OMA.S_mo_269479.e1, coord]; simp

theorem xe (x0 : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inner ℝ (x0 + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) OMA.S_mo_269479.e1 = x0 1 := by
  rw [inner_add_left, real_inner_smul_left, ye, mul_zero, add_zero, OMA.S_mo_269479.e1, coord]

theorem xy (x0 : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inner ℝ (x0 + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = x0 0 + t := by
  rw [inner_add_left, real_inner_smul_left, coord, real_inner_self_eq_norm_sq, y1]; ring

end MyMO

open MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269479.main) := by
  rintro ⟨δ, hδ, f, hf, ⟨x0, hx0⟩, -, hvan, hF⟩
  obtain ⟨g, hg, hgs, hfg⟩ : ∃ g : EuclideanSpace ℝ (Fin 2) → ℂ, Integrable g ∧
      tsupport g ⊆ Metric.ball 0 1 ∧ ∀ x, (f x : ℂ) = 𝓕⁻ g x := by
    rcases hF with ⟨hfi, hsup⟩ | h
    · have hc : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
      have hi : Integrable (fun x => (f x : ℂ)) := hfi.ofReal
      have hcF : Continuous (𝓕 (fun x => (f x : ℂ))) := by
        first
        | exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hi
        | exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi
      have hiF : Integrable (𝓕 (fun x => (f x : ℂ))) :=
        hcF.integrable_of_hasCompactSupport ((isCompact_closedBall 0 1).of_isClosed_subset
          (isClosed_tsupport _) (hsup.trans Metric.ball_subset_closedBall))
      refine ⟨_, hiF, hsup, fun x => ?_⟩
      exact (congrFun (Continuous.fourierInv_fourier_eq hc hi hiF) x).symm
    · exact h
  have hgz : ∀ v, 1 ≤ ‖v‖ → g v = 0 := by
    intro v hv
    by_contra hne
    have := hgs (subset_tsupport _ hne)
    rw [mem_ball_zero_iff] at this
    linarith
  set y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with hy
  have hy1 : ‖y‖ = 1 := MyMO.y1
  set h : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun v => Complex.exp (↑(2 * Real.pi * inner ℝ v x0) * Complex.I) * g v with hh
  set b : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => ↑(2 * Real.pi * inner ℝ v y) * Complex.I with hb
  have hhi : Integrable h := by
    refine Integrable.mono' hg.norm ((by fun_prop : Continuous fun v =>
      Complex.exp (↑(2 * Real.pi * inner ℝ v x0) * Complex.I)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
    simp only [hh, norm_mul]
    rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  have hhs : ∀ v, 1 ≤ ‖v‖ → h v = 0 := fun v hv => by simp [hh, hgz v hv]
  have hbM : ∀ v, ‖v‖ < 1 → ‖b v‖ ≤ 2 * Real.pi := by
    intro v hv
    simp only [hb, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_two, abs_of_pos Real.pi_pos]
    have := abs_real_inner_le_norm v y
    rw [hy1] at this
    nlinarith [Real.pi_pos]
  have hD := MyMO.entire h hhi hhs b (by fun_prop) _ hbM
  set F := fun z : ℂ => ∫ v, Complex.exp (z * b v) * h v with hFdef
  have hFt : ∀ t : ℝ, F t = (f (x0 + t • y) : ℂ) := by
    intro t
    rw [hfg, Real.fourierInv_eq']
    simp only [hFdef, hh, hb, smul_eq_mul]
    congr 1; ext v
    rw [← mul_assoc, ← Complex.exp_add, inner_add_right, inner_smul_right]
    first
    | (congr 2; push_cast; ring)
    | (congr 1; push_cast; ring)
    | (push_cast; ring_nf)
  -- vanishing for large t
  set R := |x0 0| + |x0 1| / δ + 1 with hR
  have hvanR : ∀ t : ℝ, R < t → F t = 0 := by
    intro t ht
    rw [hFt, hvan, Complex.ofReal_zero]
    set x := x0 + t • y with hx
    have hxe : inner ℝ x OMA.S_mo_269479.e1 = x0 1 := MyMO.xe x0 t
    have hxy : inner ℝ x y = x0 0 + t := MyMO.xy x0 t
    have hn : |x0 0 + t| ≤ ‖x‖ := by
      have := abs_real_inner_le_norm x y
      rwa [hy1, mul_one, hxy] at this
    have h1 : |x0 1| / δ < ‖x‖ := by
      have := neg_abs_le (x0 0)
      have := le_abs_self (x0 0 + t)
      linarith
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) h1
    rw [hxe, not_lt, div_le_iff₀ hxpos]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hA : AnalyticOnNhd ℂ F Set.univ := fun z _ => hD.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] ((R + 1 : ℝ) : ℂ), F z = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (R + 1)) (𝓝[≠] ((R + 1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun t ht h => ht (Complex.ofReal_injective h))
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : R < R + 1))] with t htt
    exact hvanR t htt
  have hz := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ _) hfreq (Set.mem_univ (0 : ℂ))
  have := hFt 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
  rw [this] at hz
  exact hx0 (by simpa using hz)

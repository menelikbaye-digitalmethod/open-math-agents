import OMAStatements.S_mo_173367
import Mathlib

namespace MO173367

open MeasureTheory ENNReal

theorem disproof : ¬ (type_of% @OMA.S_mo_173367.main) := by
  rintro ⟨d, s, p, q, a, C, hd, hs, hp, hq, h⟩
  let E := EuclideanSpace ℝ (Fin d)
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : E := EuclideanSpace.single i0 1
  have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_single]; simp
  let f : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  -- the right-hand side does not depend on the translation
  set K : ℝ := (eLpNorm (fun x => ‖iteratedFDeriv ℝ a f x‖) q volume).toReal with hK
  have hcont : Continuous fun x : E => ‖iteratedFDeriv ℝ a f x‖ :=
    ((f.contDiff (n := a)).continuous_iteratedFDeriv le_rfl).norm
  have hrhs : ∀ c : E, (eLpNorm (fun x => ‖iteratedFDeriv ℝ a (fun y => f (y - c)) x‖) q
      volume).toReal = K := by
    intro c
    have h1 : (fun y : E => f (y - c)) = fun y => f (y + -c) := by
      funext y; rw [sub_eq_add_neg]
    rw [h1]
    simp only [iteratedFDeriv_comp_add_right]
    have := eLpNorm_comp_measurePreserving (p := q) hcont.aestronglyMeasurable
      (measurePreserving_add_right (volume : Measure E) (-c))
    rw [hK, ← this]
    rfl
  set V : ℝ := volume.real (Metric.ball (0 : E) 1) with hV
  have hVpos : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  -- lower bound for the left-hand side
  have hlhs : ∀ L : ℝ, 2 ≤ L →
      L ^ s * V ≤ ∫ x, (1 + ‖x‖) ^ s * |f (x - L • e0)| ^ p := by
    intro L hL
    set c : E := L • e0
    have hc : ‖c‖ = L := by
      rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith)]
    set g : E → ℝ := fun x => (1 + ‖x‖) ^ s * |f (x - c)| ^ p
    have hgc : Continuous g := by
      apply Continuous.mul
      · exact (continuous_const.add continuous_norm).rpow_const
          (fun x => Or.inl (by show (1 + ‖x‖) ≠ 0; positivity))
      · exact ((f.continuous.comp (continuous_id.sub continuous_const)).abs).rpow_const
          (fun x => Or.inr (by linarith))
    have hgs : HasCompactSupport g := by
      have hu : HasCompactSupport (fun x : E => f (x - c)) :=
        f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight c)
      have hu2 : HasCompactSupport (fun x : E => |f (x - c)| ^ p) :=
        hu.comp_left (g := fun t : ℝ => |t| ^ p) (by simp; exact Real.zero_rpow (by linarith))
      exact hu2.mul_left
    have hgi : Integrable g volume := hgc.integrable_of_hasCompactSupport hgs
    have hg0 : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun x => by
      simp only [Pi.zero_apply, g]; positivity
    have hB : ∀ x ∈ Metric.ball c 1, L ^ s ≤ g x := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have h1 : f (x - c) = 1 := f.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le)
      have h2 : L ≤ 1 + ‖x‖ := by
        have := norm_sub_norm_le c x
        rw [norm_sub_rev] at this
        linarith
      simp only [g, h1, abs_one, Real.one_rpow, mul_one]
      exact Real.rpow_le_rpow (by linarith) h2 hs.le
    calc L ^ s * V = ∫ x in Metric.ball c 1, L ^ s := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hV, measureReal_def, measureReal_def,
            Measure.addHaar_ball_center (volume : Measure E) c]
      _ ≤ ∫ x in Metric.ball c 1, g x :=
          setIntegral_mono_on (integrableOn_const (measure_ball_lt_top).ne)
            hgi.integrableOn measurableSet_ball hB
      _ ≤ ∫ x, g x := setIntegral_le_integral hgi hg0
  -- choose a far translation
  set M : ℝ := max (C * K) 0 + 1 with hM
  have hMpos : 0 < M := by positivity
  set L : ℝ := max 2 (((M ^ p / V) ^ s⁻¹) + 1)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLs : M ^ p / V < L ^ s := by
    have h0 : 0 ≤ (M ^ p / V) ^ s⁻¹ := by positivity
    have h1 : (M ^ p / V) ^ s⁻¹ < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have := Real.rpow_lt_rpow h0 h1 hs
    rwa [Real.rpow_inv_rpow (by positivity) hs.ne'] at this
  have hkey : M ^ p < L ^ s * V := by
    rw [div_lt_iff₀ hVpos] at hLs; exact hLs
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => f (x - L • e0)) :=
    f.contDiff.comp (contDiff_id.sub contDiff_const)
  have hsc : HasCompactSupport (fun x : E => f (x - L • e0)) :=
    f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (L • e0))
  have hineq := h (fun x => f (x - L • e0)) hsm hsc
  rw [hrhs] at hineq
  have hlow := hlhs L hL2
  have h3 : M < (∫ x, (1 + ‖x‖) ^ s * |f (x - L • e0)| ^ p) ^ (1 / p) := by
    have h4 : (M ^ p) ^ (1 / p) < (L ^ s * V) ^ (1 / p) :=
      Real.rpow_lt_rpow (by positivity) hkey (by positivity)
    rw [one_div, Real.rpow_rpow_inv hMpos.le (by linarith)] at h4
    rw [one_div] at ⊢
    calc M < (L ^ s * V) ^ p⁻¹ := h4
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hlow (by positivity)
  have h5 : C * K < M := by rw [hM]; linarith [le_max_left (C * K) 0]
  linarith

end MO173367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173367.main) := MO173367.disproof

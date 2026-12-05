import OMAStatements.S_mo_422675

open Set ProbabilityTheory
open OMA.S_mo_422675

namespace MarginOptimization
private noncomputable abbrev C := (Real.sqrt (2 * Real.pi))⁻¹
private noncomputable abbrev ρ := gaussianPDFReal 0 1

private lemma density (x : ℝ) : ρ x = C * Real.exp (-x^2 / 2) := by
  simp [ρ, C, gaussianPDFReal]

private lemma dh (x : ℝ) : HasDerivAt ρ (-x * ρ x) x := by
  have hp := (((hasDerivAt_id x).pow 2).neg.div_const 2)
  change HasDerivAt (fun y : ℝ ↦ -y^2/2) (-(2 * x^(2-1) * 1)/2) x at hp
  have hh := hp.exp.const_mul C
  rw [funext density]
  have he : C * (Real.exp (-x^2/2) * (-(2 * x^(2-1) * 1)/2)) =
      -x * (C * Real.exp (-x^2/2)) := by ring
  rw [he] at hh
  exact hh

private lemma slope_bound (x : ℝ) : ‖-x * ρ x‖ ≤ C := by
  have h : |x| ≤ Real.exp (x^2 / 2) := by
    calc |x| ≤ x^2/2+1 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
         _ ≤ _ := Real.add_one_le_exp _
  have h' : |x| * Real.exp (-(x^2/2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  change |x| * ρ x ≤ C
  rw [density]
  calc
    _ = C * (|x| * Real.exp (-(x^2/2))) := by rw [neg_div]; ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left h' (by unfold C; positivity)
    _ = _ := mul_one _

private lemma cdf_deriv (x : ℝ) : HasDerivAt normalCDF (ρ x) x := by
  have hc : Continuous ρ := continuous_iff_continuousAt.2 fun z ↦ (dh z).continuousAt
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

private lemma scalar_error (u v : ℝ) :
    |normalCDF v - normalCDF u - ρ u * (v-u)| ≤ C * |v-u| ^ 2 := by
  have lip (x : ℝ) : ‖ρ x - ρ u‖ ≤ C * ‖x-u‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (dh z).hasDerivWithinAt) (fun z _ ↦ slope_bound z) (mem_univ _) (mem_univ _)
  let g (x : ℝ) := normalCDF x - ρ u * (x-u)
  have hg (x : ℝ) : HasDerivAt g (ρ x - ρ u) x := by
    simpa [g, Pi.sub_def] using (cdf_deriv x).sub (((hasDerivAt_id x).sub_const u).const_mul (ρ u))
  have h := (convex_uIcc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hg z).hasDerivWithinAt)
    (C := C * ‖v-u‖)
    (fun z hz ↦ (lip z).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz)
      (by unfold C; positivity))) left_mem_uIcc right_mem_uIcc
  simpa [g, Real.norm_eq_abs, sq, mul_assoc, sub_right_comm] using h

private lemma model_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : Fin n → E →L[ℝ] ℝ) (q : Fin n → ℝ) (c w : E) (δ : ℝ) (hr : ‖w-c‖ ≤ δ) :
    |loss A q w - loss A q c - linearPart A q c w| ≤
      (C * (∑ i, ‖A i‖ ^ 2) / n) * δ ^ 2 := by
  have one (i : Fin n) : |normalCDF (A i w+q i) - normalCDF (A i c+q i) -
      ρ (A i c+q i) * A i (w-c)| ≤ (C * δ^2) * ‖A i‖^2 := by
    have hh := scalar_error (A i c+q i) (A i w+q i)
    rw [add_sub_add_right_eq_sub, ← map_sub] at hh
    apply hh.trans
    calc
      _ ≤ C * (‖A i‖ * δ)^2 := by
        gcongr
        exact (A i).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
      _ = _ := by ring
  unfold loss linearPart
  rw [← sub_div, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ i, (C * δ^2) * ‖A i‖^2) / n := by
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ one i)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem result : type_of% @OMA.S_mo_422675.main := by
  classical
  constructor
  · intro E _ _ n k hn hk A q cell c δ hc hcenter hr
    have hsub (j : Fin k) := (hc j).exists_isMinOn ⟨c j, hcenter j⟩
      (f := linearPart A q (c j)) (by unfold linearPart; fun_prop)
    choose z hz hmin using hsub
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, Finset.mem_univ _⟩
    obtain ⟨best, _, hbest⟩ := Finset.exists_min_image Finset.univ (fun j ↦ loss A q (z j)) hne
    refine ⟨z, fun j ↦ ⟨hz j, hmin j⟩, best, fun j ↦ hbest j (Finset.mem_univ j), ?_⟩
    intro w hw
    obtain ⟨j, hw⟩ := mem_iUnion.mp hw
    have h1 := (abs_le.mp (model_error A q (c j) (z j) δ (hr j _ (hz j)))).2
    have h2 := (abs_le.mp (model_error A q (c j) w δ (hr j _ hw))).1
    have h3 : linearPart A q (c j) (z j) ≤ linearPart A q (c j) w := hmin j hw
    exact (hbest j (Finset.mem_univ _)).trans (by change _ ≤ _ + 2 * (C * _ / _) * _; linarith)
  · have hm : StrictMono normalCDF := strictMono_of_deriv_pos (fun x ↦ by
      rw [(cdf_deriv x).deriv]
      exact gaussianPDFReal_pos _ _ _ one_ne_zero)
    exact fun b ↦ ⟨b+1, hm (by linarith)⟩

end MarginOptimization

theorem OMA.solution : type_of% @OMA.S_mo_422675.main := MarginOptimization.result

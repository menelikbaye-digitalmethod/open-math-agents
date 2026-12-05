import OMAStatements.S_mo_221383

open OMA.S_mo_221383
open MeasureTheory

namespace ControlTrapProof

private theorem open_transfer {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (F : A → B) (J : B → ℝ) (u : A)
    (hf : ∀ s : Set A, s ∈ nhds u → F '' s ∈ nhds (F u))
    (h : {v | J (F v) ≤ J (F u)} ∈ nhds u) : {z | J z ≤ J (F u)} ∈ nhds (F u) := by
  apply Filter.mem_of_superset (hf _ h)
  rintro z ⟨v, hv, rfl⟩
  exact hv

private theorem position_deriv (u : ℝ → ℝ) (hu : Continuous u) (t : ℝ) :
    HasDerivAt (position u) (u t) t :=
  intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
    hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt

private theorem drift_continuous (u : ℝ → ℝ) (hu : Continuous u) :
    Continuous (fun s => climb (position u s)) := by
  have hx : Continuous (position u) :=
    continuous_iff_continuousAt.mpr fun t => (position_deriv u hu t).continuousAt
  unfold climb
  fun_prop

private theorem altitude_deriv (u : ℝ → ℝ) (hu : Continuous u) (t : ℝ) :
    HasDerivAt (altitude u) (climb (position u t)) t := by
  have h := drift_continuous u hu
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private def bump (t : ℝ) : ℝ := t * (1 - t)

private theorem affine_position (a b t : ℝ) :
    position (affineControl a b) t = b * t + a * bump t := by
  have deriv (s : ℝ) :
      HasDerivAt (fun q => b * q + a * bump q) (affineControl a b s) s := by
    have hh : HasDerivAt (fun q : ℝ => 1 - q) (-1) s := by
      have hsub := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      change HasDerivAt (fun q : ℝ => 1 - q) (0 - 1) s at hsub
      simpa only [zero_sub] using hsub
    have hb := (hasDerivAt_id s).mul hh
    change HasDerivAt bump (1 * (1 - s) + s * (-1)) s at hb
    rw [show 1 * (1 - s) + s * (-1) = 1 - 2 * s by ring] at hb
    have h := ((hasDerivAt_id s).const_mul b).add (hb.const_mul a)
    change HasDerivAt (fun q => b * q + a * bump q) (b * 1 + a * (1 - 2 * s)) s at h
    simpa [affineControl] using h
  have hc : Continuous (affineControl a b) := by unfold affineControl; fun_prop
  rw [position, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s)
    (hc.intervalIntegrable 0 t)]
  simp [bump]

private theorem integrate_four (f g h k : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    (∫ x in (0 : ℝ)..1, f x + g x + h x + k x) =
      (∫ x in (0 : ℝ)..1, f x) + (∫ x in (0 : ℝ)..1, g x) +
        (∫ x in (0 : ℝ)..1, h x) + ∫ x in (0 : ℝ)..1, k x := by
  have hfg : IntervalIntegrable (fun x => f x + g x) volume 0 1 :=
    (hf.add hg).intervalIntegrable 0 1
  have hfgh : IntervalIntegrable (fun x => f x + g x + h x) volume 0 1 :=
    ((hf.add hg).add hh).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hfgh (hk.intervalIntegrable 0 1),
    intervalIntegral.integral_add hfg (hh.intervalIntegrable 0 1),
    intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)]

private theorem cubic_altitude (x0 b : ℝ) :
    ∃ c d e f : ℝ, 0 < c ∧ ∀ a : ℝ,
      (∫ t in (0 : ℝ)..1, climb (x0 + position (affineControl a b) t)) =
        c * a ^ 3 + d * a ^ 2 + e * a + f := by
  let lead (t : ℝ) := bump t ^ 3
  let quad (t : ℝ) := bump t ^ 2 * (1 + 3 * (x0 + b * t))
  let lin (t : ℝ) := bump t * (2 * (x0 + b * t) + 3 * (x0 + b * t) ^ 2)
  let base (t : ℝ) := (x0 + b * t) ^ 2 + (x0 + b * t) ^ 3
  have hLead : Continuous lead := by dsimp [lead, bump]; fun_prop
  have hQuad : Continuous quad := by dsimp [quad, bump]; fun_prop
  have hLin : Continuous lin := by dsimp [lin, bump]; fun_prop
  have hBase : Continuous base := by dsimp [base]; fun_prop
  refine ⟨∫ t in (0 : ℝ)..1, lead t, ∫ t in (0 : ℝ)..1, quad t,
    ∫ t in (0 : ℝ)..1, lin t, ∫ t in (0 : ℝ)..1, base t, ?_, ?_⟩
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on (hLead.intervalIntegrable 0 1) _ zero_lt_one
    intro t ht
    have h₁ : 0 < t := ht.1
    have h₂ : 0 < 1 - t := sub_pos.mpr ht.2
    dsimp [lead, bump]
    positivity
  · intro a
    have he (t : ℝ) : climb (x0 + position (affineControl a b) t) =
        a ^ 3 * lead t + a ^ 2 * quad t + a * lin t + base t := by
      rw [affine_position]
      dsimp [climb, lead, quad, lin, base]
      ring
    simp_rw [he]
    have h₃ : Continuous (fun t => a ^ 3 * lead t) := continuous_const.mul hLead
    have h₂ : Continuous (fun t => a ^ 2 * quad t) := continuous_const.mul hQuad
    have h₁ : Continuous (fun t => a * lin t) := continuous_const.mul hLin
    rw [integrate_four _ _ _ _ h₃ h₂ h₁ hBase]
    simp only [intervalIntegral.integral_const_mul]
    ring

private theorem cubic_attains (c d e f y : ℝ) (hc : 0 < c) :
    ∃ a : ℝ, c * a ^ 3 + d * a ^ 2 + e * a + f = y := by
  let L := |d| + |e| + |f - y|
  let M := 1 + L / c
  let p (a : ℝ) := c * a ^ 3 + d * a ^ 2 + e * a + f
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hM : 1 ≤ M := le_add_of_nonneg_right (div_nonneg hL hc.le)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hM₂ : 1 ≤ M ^ 2 := by nlinarith [sq_nonneg (M - 1)]
  have hMM : M ≤ M ^ 2 := by nlinarith only [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hcm : c * M = c + L := by
    dsimp [M]
    field_simp [hc.ne']
  have hdom : L * M ^ 2 ≤ c * M ^ 3 := by
    have h : L ≤ c * M := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg M)]
  have hdPos := mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg M)
  have hdNeg := mul_le_mul_of_nonneg_right (neg_le_abs d) (sq_nonneg M)
  have heNeg := (mul_le_mul_of_nonneg_right (neg_le_abs e) hM₀).trans
    (mul_le_mul_of_nonneg_left hMM (abs_nonneg e))
  have hfPos := (le_abs_self (f-y)).trans (le_mul_of_one_le_right (abs_nonneg (f-y)) hM₂)
  have hfNeg := (neg_le_abs (f-y)).trans (le_mul_of_one_le_right (abs_nonneg (f-y)) hM₂)
  have hp₁ : p (-M) ≤ y := by dsimp only [p, L] at *; nlinarith only [hdom, hdPos, heNeg, hfPos]
  have hp₂ : y ≤ p M := by dsimp only [p, L] at *; nlinarith only [hdom, hdNeg, heNeg, hfNeg]
  have hpc : Continuous p := by dsimp only [p]; fun_prop
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hpc.continuousOn
    (show y ∈ Set.Icc (p (-M)) (p M) from ⟨hp₁, hp₂⟩)
  exact ⟨a, ha⟩

private theorem reachable (x0 y0 X Y : ℝ) :
    ∃ a b : ℝ, endpointFrom x0 y0 (affineControl a b) = (X, Y) := by
  let b := X - x0
  obtain ⟨c, d, e, f, hc, hform⟩ := cubic_altitude x0 b
  obtain ⟨a, ha⟩ := cubic_attains c d e f (Y - y0) hc
  refine ⟨a, b, Prod.ext ?_ ?_⟩
  · change x0 + position (affineControl a b) 1 = X
    rw [affine_position]
    simp [b, bump]
  · change y0 + (∫ t in (0 : ℝ)..1, climb (x0 + position (affineControl a b) t)) = Y
    rw [hform, ha]
    ring

private theorem objective_maximum (x y : ℝ) :
    objective x y ≤ 1 ∧ (objective x y = 1 ↔ x = 0 ∧ y = -1) := by
  have hden : 0 < 1 + x ^ 2 + (y + 1) ^ 2 := by positivity
  refine ⟨(div_le_one hden).mpr (by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]), ?_⟩
  constructor
  · intro h
    have h' := (div_eq_iff hden.ne').mp h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  · rintro ⟨rfl, rfl⟩
    norm_num [objective]

private theorem radial_improvement (x y r : ℝ) (hxy : ¬ (x = 0 ∧ y = -1))
    (h₀ : 0 ≤ r) (h₁ : r < 1) :
    objective x y < objective (r * x) (r * (y + 1) - 1) := by
  have hQ : 0 < x ^ 2 + (y + 1) ^ 2 := by
    by_cases hx : x = 0
    · have hy : y + 1 ≠ 0 := fun h => hxy ⟨hx, by linarith⟩
      exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg (y + 1))
  unfold objective
  apply one_div_lt_one_div_of_lt (by positivity)
  have hr : r ^ 2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + r by linarith)]
  nlinarith only [mul_lt_mul_of_pos_right hr hQ]

private theorem zero_control_value :
    objective (endpoint (fun _ => 0)).1 (endpoint (fun _ => 0)).2 = 1 / 2 := by
  norm_num [endpoint, position, altitude, objective, climb]

private theorem local_trap (u : ℝ → ℝ) (hu : Continuous u) (hlower : ∀ t ∈ Set.Icc 0 1, -1 ≤ u t) :
    objective (endpoint u).1 (endpoint u).2 ≤ objective (endpoint (fun _ => 0)).1 (endpoint (fun _ => 0)).2 := by
  have hstate (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : -1 ≤ position u t := by
    have hInt : (∫ _ in (0 : ℝ)..t, (-1 : ℝ)) ≤ position u t := by
      exact intervalIntegral.integral_mono_on ht.1 (continuous_const.intervalIntegrable 0 t)
        (hu.intervalIntegrable 0 t) (fun s hs => hlower s ⟨hs.1, hs.2.trans ht.2⟩)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg, mul_one] at hInt
    linarith [ht.2]
  have hheight : 0 ≤ altitude u 1 := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    unfold climb
    have h := mul_nonneg (sq_nonneg (position u t))
      (show 0 ≤ 1 + position u t by linarith [hstate t ht])
    nlinarith only [h]
  rw [zero_control_value]
  change 1 / (1 + (position u 1) ^ 2 + (altitude u 1 + 1) ^ 2) ≤ 1 / 2
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [sq_nonneg (position u 1), sq_nonneg (altitude u 1)]

end ControlTrapProof

theorem OMA.solution : type_of% @OMA.S_mo_221383.main := by
  refine ⟨@ControlTrapProof.open_transfer, ?_, ControlTrapProof.reachable,
    ControlTrapProof.objective_maximum, ControlTrapProof.radial_improvement, ControlTrapProof.zero_control_value, ControlTrapProof.local_trap⟩
  intro u hu t
  exact ⟨ControlTrapProof.position_deriv u hu t, ControlTrapProof.altitude_deriv u hu t⟩


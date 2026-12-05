import OMAStatements.S_mo_12302

/-!
Proof for mo-12302. The velocity is vi + A t on [0, Ts] and vi + 2 A Ts - A t on [Ts, Tf].
Integrating gives the distance. With X = A Ts + vi the two requirements give
X^2 = (vi^2 + vf^2)/2 + A d, and X is not negative because d is positive. So X is the square
root S, both velocities are at most S, and Ts = (S - vi)/A. Conversely, if both velocities are at
most S, then Ts = (S - vi)/A with stop time Ts + (S - vf)/A meets both requirements.
-/

open OMA.S_mo_12302 MeasureTheory

theorem OMA.mo12302_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Set.Ioo a b, f s = g s) : ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem OMA.mo12302_int {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Set.Ioo a b, f s = c) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hc : IntegrableOn (fun _ : ℝ => c) (Set.Ioo a b) volume :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  exact hc.congr_fun (fun s hs => (h s hs).symm) measurableSet_Ioo

theorem OMA.mo12302_lin (p q a b : ℝ) :
    ∫ t in a..b, (p + q * t) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => p) volume a b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t : ℝ => q * t) volume a b :=
    (by fun_prop : Continuous fun t : ℝ => q * t).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

theorem OMA.mo12302_acc1 (A Ts Tf t : ℝ) (ht : t ≤ Ts) :
    ∀ s ∈ Set.Ioo 0 t, accel A Ts Tf s = A := by
  intro s hs
  unfold accel
  rw [if_pos ⟨hs.1, hs.2.le.trans ht⟩]

theorem OMA.mo12302_acc2 (A Ts Tf t : ℝ) (ht : t ≤ Tf) :
    ∀ s ∈ Set.Ioo Ts t, accel A Ts Tf s = -A := by
  intro s hs
  unfold accel
  rw [if_neg (fun h => absurd h.2 (not_le.mpr hs.1)), if_pos ⟨hs.1, hs.2.trans_le ht⟩]

theorem OMA.mo12302_v1 (A Ts Tf t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ Ts) :
    ∫ s in (0 : ℝ)..t, accel A Ts Tf s = A * t := by
  rw [OMA.mo12302_congr h0 (OMA.mo12302_acc1 A Ts Tf t ht), intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem OMA.mo12302_v2 (A Ts Tf t : ℝ) (hTs : 0 ≤ Ts) (h1 : Ts ≤ t) (ht : t ≤ Tf) :
    ∫ s in (0 : ℝ)..t, accel A Ts Tf s = A * Ts + -A * (t - Ts) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (OMA.mo12302_int hTs (OMA.mo12302_acc1 A Ts Tf Ts le_rfl))
    (OMA.mo12302_int h1 (OMA.mo12302_acc2 A Ts Tf t ht)),
    OMA.mo12302_v1 A Ts Tf Ts hTs le_rfl,
    OMA.mo12302_congr h1 (OMA.mo12302_acc2 A Ts Tf t ht), intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem OMA.mo12302_dist (A vi Ts Tf : ℝ) (hTs : 0 ≤ Ts) (hTf : Ts ≤ Tf) :
    ∫ t in (0 : ℝ)..Tf, (vi + ∫ s in (0 : ℝ)..t, accel A Ts Tf s) =
      vi * (Ts - 0) + A * ((Ts ^ 2 - 0 ^ 2) / 2) +
        ((vi + 2 * A * Ts) * (Tf - Ts) + -A * ((Tf ^ 2 - Ts ^ 2) / 2)) := by
  have hW : Continuous fun t : ℝ => if t ≤ Ts then vi + A * t else (vi + 2 * A * Ts) + -A * t := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    ring
  have hEq : ∫ t in (0 : ℝ)..Tf, (vi + ∫ s in (0 : ℝ)..t, accel A Ts Tf s) =
      ∫ t in (0 : ℝ)..Tf, (if t ≤ Ts then vi + A * t else (vi + 2 * A * Ts) + -A * t) := by
    refine OMA.mo12302_congr (hTs.trans hTf) fun t ht => ?_
    by_cases h : t ≤ Ts
    · rw [if_pos h, OMA.mo12302_v1 A Ts Tf t ht.1.le h]
    · rw [if_neg h, OMA.mo12302_v2 A Ts Tf t hTs (not_le.mp h).le ht.2.le]
      ring
  rw [hEq, ← intervalIntegral.integral_add_adjacent_intervals (hW.intervalIntegrable 0 Ts)
    (hW.intervalIntegrable Ts Tf),
    OMA.mo12302_congr (g := fun t => vi + A * t) hTs (fun t ht => if_pos ht.2.le),
    OMA.mo12302_congr (g := fun t => (vi + 2 * A * Ts) + -A * t) hTf
      (fun t ht => if_neg (not_le.mpr ht.1)),
    OMA.mo12302_lin, OMA.mo12302_lin]

theorem OMA.solution : type_of% @OMA.S_mo_12302.main := by
  intro A vi vf d Ts hA hd
  have hpos : 0 < (vi ^ 2 + vf ^ 2) / 2 + A * d := by nlinarith [mul_pos hA hd, sq_nonneg vi, sq_nonneg vf]
  constructor
  · rintro ⟨hTs, Tf, hTf, hv, hx⟩
    rw [OMA.mo12302_v2 A Ts Tf Tf hTs hTf le_rfl] at hv
    rw [OMA.mo12302_dist A vi Ts Tf hTs hTf] at hx
    have key : (A * Ts + vi) ^ 2 = (vi ^ 2 + vf ^ 2) / 2 + A * d := by
      rw [← hv, ← hx]
      ring
    have hX : 0 ≤ A * Ts + vi := by
      by_contra hneg
      have hneg' : A * Ts + vi < 0 := not_le.mp hneg
      have h1 : vi ≤ A * Ts + vi := by nlinarith [mul_nonneg hA.le hTs]
      have h2 : vf ≤ A * Ts + vi := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hTf)]
      have h3 : (A * Ts + vi) ^ 2 ≤ vi ^ 2 := by nlinarith
      have h4 : (A * Ts + vi) ^ 2 ≤ vf ^ 2 := by nlinarith
      nlinarith [mul_pos hA hd]
    rw [← key, Real.sqrt_sq hX]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
      ring
    · nlinarith [mul_nonneg hA.le hTs]
    · nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hTf)]
  · rintro ⟨hTsEq, h1, h2⟩
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sqrt ((vi ^ 2 + vf ^ 2) / 2 + A * d) := ⟨_, rfl⟩
    rw [← hS] at hTsEq h1 h2
    have hS2 : S ^ 2 = (vi ^ 2 + vf ^ 2) / 2 + A * d := by
      rw [hS]
      exact Real.sq_sqrt hpos.le
    have hATs : A * Ts = S - vi := by
      rw [hTsEq]
      field_simp
      ring
    have hTs : 0 ≤ Ts := by
      rw [hTsEq]
      exact div_nonneg (by linarith) hA.le
    have hTf : Ts ≤ Ts + (S - vf) / A := by
      have : 0 ≤ (S - vf) / A := div_nonneg (by linarith) hA.le
      linarith
    have hATf : A * (Ts + (S - vf) / A) = (S - vi) + (S - vf) := by
      rw [mul_add, hATs]
      field_simp
    refine ⟨hTs, Ts + (S - vf) / A, hTf, ?_, ?_⟩
    · rw [OMA.mo12302_v2 A Ts _ _ hTs hTf le_rfl]
      have e : A * ((S - vf) / A) = S - vf := by field_simp
      nlinarith
    · rw [OMA.mo12302_dist A vi Ts _ hTs hTf]
      have e : A * ((S - vf) / A) = S - vf := by field_simp
      have hd' : A * d = S ^ 2 - (vi ^ 2 + vf ^ 2) / 2 := by linarith
      have hgoal : A * (vi * (Ts - 0) + A * ((Ts ^ 2 - 0 ^ 2) / 2) +
          ((vi + 2 * A * Ts) * (Ts + (S - vf) / A - Ts) +
            -A * (((Ts + (S - vf) / A) ^ 2 - Ts ^ 2) / 2))) = A * d := by
        rw [hd']
        have e2 : (A * Ts) = S - vi := hATs
        have e3 : A * ((S - vf) / A) = S - vf := e
        calc A * (vi * (Ts - 0) + A * ((Ts ^ 2 - 0 ^ 2) / 2) +
              ((vi + 2 * A * Ts) * (Ts + (S - vf) / A - Ts) +
                -A * (((Ts + (S - vf) / A) ^ 2 - Ts ^ 2) / 2)))
            = vi * (A * Ts) + (A * Ts) ^ 2 / 2 + (vi + 2 * (A * Ts)) * (A * ((S - vf) / A)) -
                ((A * Ts + A * ((S - vf) / A)) ^ 2 - (A * Ts) ^ 2) / 2 := by ring
          _ = S ^ 2 - (vi ^ 2 + vf ^ 2) / 2 := by
            rw [e2, e3]
            ring
      exact mul_left_cancel₀ hA.ne' hgoal

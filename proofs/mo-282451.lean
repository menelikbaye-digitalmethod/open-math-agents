import OMAStatements.S_mo_282451

namespace OMA.P_mo_282451

open Filter Topology MeasureTheory Finset
open scoped BigOperators Real

/-- The cosine product whose integral yields `f d r m`. -/
noncomputable def P (d r m : ℕ) (θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 m, Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)

lemma term_cast_real {d r k : ℕ} (hr : r < d) (hk : 1 ≤ k) :
    (OMA.S_mo_282451.term d r k : ℝ) = (k : ℝ) * (d : ℝ) - (r : ℝ) := by
  unfold OMA.S_mo_282451.term
  have hle : r ≤ k * d := le_trans (le_of_lt hr) (Nat.le_mul_of_pos_left d hk)
  rw [Nat.cast_sub hle, Nat.cast_mul]

lemma term_add_cast_real {d r k L : ℕ} (hr : r < d) (hk : 1 ≤ k) :
    (OMA.S_mo_282451.term d r (k + L) : ℝ) =
      (OMA.S_mo_282451.term d r k : ℝ) + (L : ℝ) * (d : ℝ) := by
  rw [term_cast_real hr hk, term_cast_real hr (by omega)]
  push_cast
  ring

/-! ### Part 1: Exact Fourier integral representation of `f d r m` -/

lemma integral_exp_int_mul_I (N : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ)) =
      if N = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hN
  · subst hN
    simp [two_mul]
  · have hc : Complex.I * (N : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast hN
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ)) / (Complex.I * (N : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => Complex.I * (N : ℂ) * (x : ℂ)) (Complex.I * (N : ℂ)) θ := by
        simpa using h1.const_mul (Complex.I * (N : ℂ))
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (N : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ)) * (Complex.I * (N : ℂ))) θ :=
        h2.cexp
      have h4 := h3.div_const (Complex.I * (N : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hc] using h4
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ))) volume
        (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdiff : Complex.exp (Complex.I * (N : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (N : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have h2pi : Complex.I * (N : ℂ) * (Real.pi : ℂ) =
          Complex.I * (N : ℂ) * ((-Real.pi : ℝ) : ℂ) + (N : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [h2pi, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hdiff]

lemma two_pow_mul_P_eq_sum (d r m : ℕ) (θ : ℝ) :
    ((2 : ℂ) ^ m) * (P d r m θ : ℂ) =
      ∑ A ∈ (Finset.Icc 1 m).powerset,
        Complex.exp (Complex.I *
          (((2 * ∑ k ∈ A, OMA.S_mo_282451.term d r k : ℕ) : ℤ) -
            (OMA.S_mo_282451.total d r m : ℕ) : ℤ) * (θ : ℂ)) := by
  have hprod : ((2 : ℂ) ^ m) * (P d r m θ : ℂ) =
      ∏ k ∈ Finset.Icc 1 m,
        (Complex.exp (Complex.I * ((OMA.S_mo_282451.term d r k : ℕ) : ℂ) * (θ : ℂ)) +
         Complex.exp (Complex.I * (-((OMA.S_mo_282451.term d r k : ℕ) : ℂ)) * (θ : ℂ))) := by
    unfold P
    have h2pow : (2 : ℂ) ^ m = ∏ _k ∈ Finset.Icc 1 m, (2 : ℂ) := by simp
    rw [h2pow, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((((OMA.S_mo_282451.term d r k : ℝ) * θ : ℝ) : ℂ)) * Complex.I =
        Complex.I * ((OMA.S_mo_282451.term d r k : ℕ) : ℂ) * (θ : ℂ) := by
      push_cast; ring
    have h2 : -((((OMA.S_mo_282451.term d r k : ℝ) * θ : ℝ) : ℂ)) * Complex.I =
        Complex.I * (-((OMA.S_mo_282451.term d r k : ℕ) : ℂ)) * (θ : ℂ) := by
      push_cast; ring
    rw [h1, h2]
    ring
  rw [hprod, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro A hA
  have hAsub : A ⊆ Finset.Icc 1 m := Finset.mem_powerset.mp hA
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have htot : OMA.S_mo_282451.total d r m =
      ∑ k ∈ A, OMA.S_mo_282451.term d r k +
      ∑ k ∈ Finset.Icc 1 m \ A, OMA.S_mo_282451.term d r k := by
    unfold OMA.S_mo_282451.total
    exact (Finset.sum_sdiff hAsub).symm.trans (add_comm _ _)
  have hcast :
      ((2 * ∑ k ∈ A, OMA.S_mo_282451.term d r k : ℕ) : ℂ) -
          (OMA.S_mo_282451.total d r m : ℂ) =
      (∑ k ∈ A, ((OMA.S_mo_282451.term d r k : ℕ) : ℂ)) -
      (∑ k ∈ Finset.Icc 1 m \ A, ((OMA.S_mo_282451.term d r k : ℕ) : ℂ)) := by
    rw [htot]
    push_cast
    ring
  have hA1 : ∑ x ∈ A, Complex.I * ((OMA.S_mo_282451.term d r x : ℕ) : ℂ) * (θ : ℂ) =
      Complex.I * (∑ k ∈ A, ((OMA.S_mo_282451.term d r k : ℕ) : ℂ)) * (θ : ℂ) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hA2 : ∑ x ∈ Finset.Icc 1 m \ A, Complex.I * (-((OMA.S_mo_282451.term d r x : ℕ) : ℂ)) * (θ : ℂ) =
      -(Complex.I * (∑ k ∈ Finset.Icc 1 m \ A, ((OMA.S_mo_282451.term d r k : ℕ) : ℂ)) * (θ : ℂ)) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_neg_distrib]
    ring
  rw [hA1, hA2, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast]
  ring

lemma f_eq_integral_neg_pi_pi (d r m : ℕ) :
    (OMA.S_mo_282451.f d r m : ℝ) =
      ((2 : ℝ) ^ m / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, P d r m θ := by
  have hint_c : ∫ θ in (-Real.pi)..Real.pi, ((2 : ℂ) ^ m) * (P d r m θ : ℂ) =
      (OMA.S_mo_282451.f d r m : ℂ) * (2 * Real.pi : ℂ) := by
    simp_rw [two_pow_mul_P_eq_sum]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [integral_exp_int_mul_I]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 m).powerset.filter
          (fun A => (((2 * ∑ k ∈ A, OMA.S_mo_282451.term d r k : ℕ) : ℤ) -
            (OMA.S_mo_282451.total d r m : ℕ) : ℤ) = 0) =
          (Finset.Icc 1 m).powerset.filter
            (fun A => 2 * ∑ k ∈ A, OMA.S_mo_282451.term d r k = OMA.S_mo_282451.total d r m) := by
        apply Finset.filter_congr
        intro A _
        constructor
        · intro h; omega
        · intro h; omega
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      rfl
    · intro A _
      apply Continuous.intervalIntegrable
      fun_prop
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hint_c
  have hre := congrArg Complex.re hint_c
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show (2 : ℂ) ^ m = (((2 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl,
    show (OMA.S_mo_282451.f d r m : ℂ) * (2 * (Real.pi : ℂ)) =
      (((OMA.S_mo_282451.f d r m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hre
  field_simp [hpi]
  linarith

lemma P_neg (d r m : ℕ) (θ : ℝ) : P d r m (-θ) = P d r m θ := by
  unfold P
  apply Finset.prod_congr rfl
  intro k _
  rw [mul_neg, Real.cos_neg]

lemma P_add_pi (d r m : ℕ) (heven : Even (OMA.S_mo_282451.total d r m)) (θ : ℝ) :
    P d r m (θ + Real.pi) = P d r m θ := by
  unfold P
  have hcos : ∀ k ∈ Finset.Icc 1 m,
      Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * (θ + Real.pi)) =
        (-1 : ℝ) ^ (OMA.S_mo_282451.term d r k) * Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ) := by
    intro k _
    rw [mul_add, Real.cos_add_nat_mul_pi]
  rw [Finset.prod_congr rfl hcos, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change (-1 : ℝ) ^ (OMA.S_mo_282451.total d r m) * _ = _
  rw [heven.neg_one_pow, one_mul]

lemma integral_neg_pi_pi_eq_four_mul_zero_pi_div_two (d r m : ℕ)
    (heven : Even (OMA.S_mo_282451.total d r m)) :
    ∫ θ in (-Real.pi)..Real.pi, P d r m θ =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), P d r m θ := by
  have hcont : Continuous (P d r m) := by
    unfold P
    fun_prop
  have h1 : ∫ θ in (-Real.pi)..Real.pi, P d r m θ =
      (∫ θ in (-Real.pi)..(-Real.pi / 2), P d r m θ) +
      (∫ θ in (-Real.pi / 2)..Real.pi, P d r m θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (-Real.pi / 2) (μ := volume))
      (hcont.intervalIntegrable (-Real.pi / 2) Real.pi (μ := volume))).symm
  have h2 : ∫ θ in (-Real.pi / 2)..Real.pi, P d r m θ =
      (∫ θ in (-Real.pi / 2)..0, P d r m θ) +
      (∫ θ in (0 : ℝ)..(Real.pi / 2), P d r m θ) +
      (∫ θ in (Real.pi / 2)..Real.pi, P d r m θ) := by
    have ha := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi / 2) 0 (μ := volume))
      (hcont.intervalIntegrable 0 Real.pi (μ := volume))).symm
    have hb := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2) (μ := volume))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi (μ := volume))).symm
    linarith
  have hneg : ∫ θ in (-Real.pi / 2)..0, P d r m θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), P d r m θ := by
    have hcomp := intervalIntegral.integral_comp_neg (f := P d r m) (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [neg_zero, P_neg] at hcomp
    have : -(Real.pi / 2) = -Real.pi / 2 := by ring
    rw [← this, hcomp]
  have hleft : ∫ θ in (-Real.pi)..(-Real.pi / 2), P d r m θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), P d r m θ := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := P d r m) (a := -Real.pi) (b := -Real.pi / 2) Real.pi
    simp only [P_add_pi d r m heven] at hcomp
    have ha : -Real.pi + Real.pi = 0 := by ring
    have hb : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
    rw [ha, hb] at hcomp
    exact hcomp
  have hright : ∫ θ in (Real.pi / 2)..Real.pi, P d r m θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), P d r m θ := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := P d r m) (a := -Real.pi / 2) (b := 0) Real.pi
    simp only [P_add_pi d r m heven] at hcomp
    have ha : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
    have hb : 0 + Real.pi = Real.pi := by ring
    rw [ha, hb] at hcomp
    rw [← hcomp, hneg]
  linarith

lemma f_eq_integral_zero_pi_div_two (d r m : ℕ) (heven : Even (OMA.S_mo_282451.total d r m)) :
    (OMA.S_mo_282451.f d r m : ℝ) =
      (2 * (2 : ℝ) ^ m / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), P d r m θ := by
  rw [f_eq_integral_neg_pi_pi, integral_neg_pi_pi_eq_four_mul_zero_pi_div_two d r m heven]
  ring

/-! ### Part 2: Elementary trigonometric and sum-of-powers bounds -/

lemma cos_le_exp_neg_half_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2) / 2) := by
  have hsin : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := by
    have hmono : MonotoneOn (fun t : ℝ => Real.sin t - t * Real.cos t) (Set.Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      · exact (by fun_prop : Continuous fun t : ℝ => Real.sin t - t * Real.cos t).continuousOn
      · exact (by fun_prop : Differentiable ℝ fun t : ℝ => Real.sin t - t * Real.cos t).differentiableOn
      · intro t ht
        have ht' : t ∈ Set.Ioo 0 (Real.pi / 2) := by rwa [interior_Icc] at ht
        have hd : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
          have h1 := Real.hasDerivAt_sin t
          have h2 := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t)
          have h3 := h1.fun_sub h2
          rwa [show Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t by ring] at h3
        rw [hd.deriv]
        exact mul_nonneg (le_of_lt ht'.1) (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht'.1) (by linarith [ht'.2]))
    intro t ht
    have h0 := hmono ⟨le_refl 0, by positivity⟩ ht ht.1
    simp at h0
    linarith
  have hanti : AntitoneOn (fun t : ℝ => Real.cos t * Real.exp (t ^ 2 / 2)) (Set.Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    · exact (by fun_prop : Continuous fun t : ℝ => Real.cos t * Real.exp (t ^ 2 / 2)).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun t : ℝ => Real.cos t * Real.exp (t ^ 2 / 2)).differentiableOn
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 (Real.pi / 2) := by rwa [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ => Real.cos s * Real.exp (s ^ 2 / 2))
          ((t * Real.cos t - Real.sin t) * Real.exp (t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_cos t
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have h := ((hasDerivAt_pow 2 t).div_const 2)
          rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by norm_num] at h
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t :=
          hsq.exp
        have h3 := h1.fun_mul h2
        rwa [show -Real.sin t * Real.exp (t ^ 2 / 2) + Real.cos t * (Real.exp (t ^ 2 / 2) * t) =
            (t * Real.cos t - Real.sin t) * Real.exp (t ^ 2 / 2) by ring] at h3
      rw [hd.deriv]
      have hst := hsin t ⟨le_of_lt ht'.1, le_of_lt ht'.2⟩
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  have hle := hanti ⟨le_refl 0, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp at hle
  have hpos : 0 < Real.exp (-(x ^ 2) / 2) := Real.exp_pos _
  have hmul : Real.cos x * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 2) ≤ 1 * Real.exp (-(x ^ 2) / 2) :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
  have hcancel : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]
    have : x ^ 2 / 2 + -(x ^ 2) / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
  exact hmul

lemma exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hmono : MonotoneOn (fun s : ℝ => 1 - s + s ^ 2 / 2 - Real.exp (-s)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous fun s : ℝ => 1 - s + s ^ 2 / 2 - Real.exp (-s)).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun s : ℝ => 1 - s + s ^ 2 / 2 - Real.exp (-s)).differentiableOn
    · intro s hs
      have hd : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - Real.exp (-u))
          (-1 + s + Real.exp (-s)) s := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
          rwa [show (0 : ℝ) - 1 = -1 by ring] at h
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
          have h := (hasDerivAt_pow 2 s).div_const 2
          rwa [show ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = s by norm_num] at h
        have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
          have h := ((hasDerivAt_id' s).fun_neg).exp
          rwa [show Real.exp (-s) * -1 = -Real.exp (-s) by ring] at h
        have h4 := (h1.fun_add h2).fun_sub h3
        rwa [show (-1 : ℝ) + s - -Real.exp (-s) = -1 + s + Real.exp (-s) by ring] at h4
      rw [hd.deriv]
      have hadd := Real.add_one_le_exp (-s)
      linarith
  have h0 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
  simp at h0
  linarith

lemma one_sub_half_sq_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)).differentiableOn
    · intro s hs
      have hs0 : 0 ≤ s := by
        have : s ∈ Set.Ioi (0 : ℝ) := by rwa [interior_Ici] at hs
        exact le_of_lt this
      have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (s - Real.sin s) s := by
        have h1 := Real.hasDerivAt_cos s
        have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-s) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 2)
          rwa [show (0 : ℝ) - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = -s by norm_num] at h
        have h3 := h1.fun_sub h2
        rwa [show -Real.sin s - -s = s - Real.sin s by ring] at h3
      rw [hd.deriv]
      linarith [Real.sin_le hs0]
  have h0 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
  simp at h0
  linarith

lemma exp_neg_half_sq_sub_pow_four_le_cos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(x ^ 2) / 2 - x ^ 4) ≤ Real.cos x := by
  have ht0 : 0 ≤ x ^ 2 / 2 + x ^ 4 := by positivity
  have h1 := exp_neg_le_one_sub_add_half_sq ht0
  have h2 := one_sub_half_sq_le_cos hx0
  have harg : -(x ^ 2) / 2 - x ^ 4 = -(x ^ 2 / 2 + x ^ 4) := by ring
  rw [harg]
  have hpoly : 1 - (x ^ 2 / 2 + x ^ 4) + (x ^ 2 / 2 + x ^ 4) ^ 2 / 2 ≤ 1 - x ^ 2 / 2 := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hx6 : x ^ 6 ≤ x ^ 4 / 4 := by nlinarith
    have hx8 : x ^ 8 ≤ x ^ 4 / 16 := by nlinarith
    have hexp : (x ^ 2 / 2 + x ^ 4) ^ 2 / 2 = x ^ 4 / 8 + x ^ 6 / 2 + x ^ 8 / 2 := by ring
    linarith
  linarith

lemma abs_cos_mul_cos_add_le (α β : ℝ) :
    |Real.cos α * Real.cos (α + β)| ≤ (1 + |Real.cos β|) / 2 := by
  have ham : |Real.cos α * Real.cos (α + β)| ≤ (Real.cos α ^ 2 + Real.cos (α + β) ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|Real.cos α| - |Real.cos (α + β)|), sq_abs (Real.cos α), sq_abs (Real.cos (α + β))]
  have htrig : Real.cos α ^ 2 + Real.cos (α + β) ^ 2 = 1 + Real.cos (2 * α + β) * Real.cos β := by
    have hc1 : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
    have hc2 : Real.cos (2 * (α + β)) = 2 * Real.cos (α + β) ^ 2 - 1 := Real.cos_two_mul (α + β)
    have hprod : Real.cos (2 * α) + Real.cos (2 * (α + β)) = 2 * Real.cos (2 * α + β) * Real.cos β := by
      have h := Real.cos_add_cos (2 * (α + β)) (2 * α)
      have ha : (2 * (α + β) + 2 * α) / 2 = 2 * α + β := by ring
      have hb : (2 * (α + β) - 2 * α) / 2 = β := by ring
      rw [ha, hb] at h
      linarith
    linarith
  have hbd : Real.cos (2 * α + β) * Real.cos β ≤ |Real.cos β| := by
    calc Real.cos (2 * α + β) * Real.cos β
        ≤ |Real.cos (2 * α + β) * Real.cos β| := le_abs_self _
      _ = |Real.cos (2 * α + β)| * |Real.cos β| := abs_mul _ _
      _ ≤ 1 * |Real.cos β| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.cos β| := one_mul _
  linarith

lemma abs_cos_le_of_dist_pi_mul {x c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ Real.pi / 2)
    (hdist : ∀ n : ℤ, c ≤ |x - (n : ℝ) * Real.pi|) :
    |Real.cos x| ≤ Real.cos c := by
  let n : ℤ := round (x / Real.pi)
  let t : ℝ := x - (n : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_le : |t| ≤ Real.pi / 2 := by
    have hround := abs_sub_round (x / Real.pi)
    have ht_eq : t = (x / Real.pi - (n : ℝ)) * Real.pi := by
      dsimp [t, n]
      field_simp [ne_of_gt hpi]
    rw [ht_eq, abs_mul, abs_of_pos hpi]
    nlinarith
  have ht_ge : c ≤ |t| := hdist n
  have hcos_eq : |Real.cos x| = Real.cos |t| := by
    have hx : x = t + (n : ℝ) * Real.pi := by dsimp [t]; ring
    rw [hx, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      ← Real.cos_abs t]
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg t], ht_le⟩)
  rw [hcos_eq]
  exact Real.strictAntiOn_cos.antitoneOn ⟨hc0, by linarith⟩ ⟨abs_nonneg t, by linarith⟩ ht_ge

lemma sum_sq_Icc (m : ℕ) :
    6 * (∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2) = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

lemma sum_sq_range (m : ℕ) :
    6 * (∑ k ∈ Finset.range m, (k : ℝ) ^ 2) = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-! ### Part 3: Major arc asymptotics on `[0, 1 / (2 * d * m)]` -/

lemma sum_term_sq_bounds {d r m : ℕ} (hr : r < d) :
    (d : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6) ≤
      ∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2 ∧
    ∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2 ≤
      (d : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hr
  constructor
  · have hlow : ∑ k ∈ Finset.Icc 1 m, ((k - 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [term_cast_real hr hk1]
      have hsub : ((k - 1 : ℕ) : ℝ) * (d : ℝ) ≤ (k : ℝ) * (d : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub hk1]; push_cast; nlinarith
      have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) * (d : ℝ) := by positivity
      nlinarith
    have hshift : ∑ k ∈ Finset.Icc 1 m, ((k - 1 : ℕ) : ℝ) ^ 2 = ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 := by
      apply Finset.sum_nbij (fun k => k - 1)
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_range] at hy
        exact ⟨y + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro k _; rfl
    rw [← Finset.sum_mul, hshift] at hlow
    have hsr : ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
      linarith [sum_sq_range m]
    rw [hsr] at hlow
    linarith
  · have hup : ∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [term_cast_real hr hk1]
      have hnn : 0 ≤ (k : ℝ) * (d : ℝ) - (r : ℝ) := by
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith
      have hle : (k : ℝ) * (d : ℝ) - (r : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      nlinarith
    rw [← Finset.sum_mul] at hup
    have hsi : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
      linarith [sum_sq_Icc m]
    rw [hsi] at hup
    linarith

lemma major_arc_tendsto {d r : ℕ} (hr : r < d) :
    Tendsto
      (fun m : ℕ => (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (0 : ℝ)..(1 / (2 * (d : ℝ) * (m : ℝ))), P d r m θ)
      atTop (𝓝 (Real.sqrt (6 * Real.pi) / 2)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let c : ℕ → ℝ := fun m => (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))
  let g : ℕ → ℝ → ℝ := fun m u =>
    Set.indicator (Set.Ioc 0 (Real.sqrt (m : ℝ) / 2)) (fun u => P d r m (u / c m)) u
  have hrewrite : ∀ m : ℕ, 1 ≤ m →
      c m * ∫ θ in (0 : ℝ)..(1 / (2 * (d : ℝ) * (m : ℝ))), P d r m θ =
        ∫ u in Set.Ioi (0 : ℝ), g m u := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hc_pos : 0 < c m := by dsimp [c]; positivity
    have hdiv := intervalIntegral.integral_comp_div (f := P d r m) (a := (0 : ℝ))
      (b := Real.sqrt (m : ℝ) / 2) (ne_of_gt hc_pos)
    have ha : (0 : ℝ) / c m = 0 := zero_div _
    have hb : Real.sqrt (m : ℝ) / 2 / c m = 1 / (2 * (d : ℝ) * (m : ℝ)) := by
      dsimp [c]
      field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos, ne_of_gt hsqrt_pos]
    rw [ha, hb, smul_eq_mul] at hdiv
    rw [← hdiv, intervalIntegral.integral_of_le (by positivity)]
    have hsub : Set.Ioc (0 : ℝ) (Real.sqrt (m : ℝ) / 2) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
    dsimp [g]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  have hbound_func : ∀ m : ℕ, 4 ≤ m → ∀ u : ℝ, 0 < u →
      ‖g m u‖ ≤ Real.exp (-(1 / 12 : ℝ) * u ^ 2) := by
    intro m hm u hu
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hc_pos : 0 < c m := by dsimp [c]; positivity
    dsimp [g]
    by_cases hmem : u ∈ Set.Ioc (0 : ℝ) (Real.sqrt (m : ℝ) / 2)
    · rw [Set.indicator_of_mem hmem]
      have hu_le : u ≤ Real.sqrt (m : ℝ) / 2 := hmem.2
      have harg_le : ∀ k ∈ Finset.Icc 1 m,
          0 ≤ (OMA.S_mo_282451.term d r k : ℝ) * (u / c m) ∧
          (OMA.S_mo_282451.term d r k : ℝ) * (u / c m) ≤ 1 / 2 := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have ha_nn : 0 ≤ (OMA.S_mo_282451.term d r k : ℝ) := Nat.cast_nonneg _
        have ha_le : (OMA.S_mo_282451.term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
          rw [term_cast_real hr hk1]
          have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
          have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith
        constructor
        · positivity
        · calc (OMA.S_mo_282451.term d r k : ℝ) * (u / c m)
              ≤ ((m : ℝ) * (d : ℝ)) * ((Real.sqrt (m : ℝ) / 2) / c m) := by
                apply mul_le_mul ha_le (div_le_div_of_nonneg_right hu_le (le_of_lt hc_pos))
                  (by positivity) (by positivity)
            _ = 1 / 2 := by
                dsimp [c]
                field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos, ne_of_gt hsqrt_pos]
      have hP_nn : 0 ≤ P d r m (u / c m) := by
        unfold P
        apply Finset.prod_nonneg
        intro k hk
        have h1 := harg_le k hk
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      rw [abs_of_nonneg hP_nn]
      have hP_le : P d r m (u / c m) ≤
          Real.exp (-(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) * (u / c m) ^ 2 / 2) := by
        unfold P
        calc ∏ k ∈ Finset.Icc 1 m, Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * (u / c m))
            ≤ ∏ k ∈ Finset.Icc 1 m, Real.exp (-((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2) := by
              apply Finset.prod_le_prod
              · intro k hk
                have h1 := harg_le k hk
                exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              · intro k hk
                have h1 := harg_le k hk
                exact cos_le_exp_neg_half_sq h1.1 (by linarith [Real.pi_gt_three])
          _ = Real.exp (∑ k ∈ Finset.Icc 1 m, -((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2) :=
              (Real.exp_sum _ _).symm
          _ = Real.exp (-(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) * (u / c m) ^ 2 / 2) := by
              congr 1
              have : ∀ k ∈ Finset.Icc 1 m,
                  -((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2 =
                  (OMA.S_mo_282451.term d r k : ℝ) ^ 2 * (-((u / c m) ^ 2) / 2) := fun _ _ => by ring
              rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
              ring
      refine le_trans hP_le (Real.exp_le_exp.mpr ?_)
      have hS2 := (sum_term_sq_bounds (m := m) hr).1
      have hc2 : (c m) ^ 2 = (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
        dsimp [c]
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        calc ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))) ^ 2
            = (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * (Real.sqrt (m : ℝ) ^ 2) := by ring
          _ = (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by rw [hsq]; ring
      have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
      have hfrac : (1 / 6 : ℝ) * (c m) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2 := by
        rw [hc2]
        have hpoly : (m : ℝ) ^ 3 ≤ (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
          have hsq : (m : ℝ) ^ 2 ≤ ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by nlinarith
          nlinarith
        have : (1 / 6 : ℝ) * ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) ≤
            (d : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6) := by
          have hd2 : 0 ≤ (d : ℝ) ^ 2 := by positivity
          nlinarith
        linarith
      have hdiv_ge : (1 / 6 : ℝ) ≤
          (∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) / (c m) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact hfrac
      have hrew : -(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) * (u / c m) ^ 2 / 2 =
          -(((∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) / (c m) ^ 2) / 2) * u ^ 2 := by
        field_simp [ne_of_gt hc_pos]
      rw [hrew]
      nlinarith [sq_nonneg u]
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact le_of_lt (Real.exp_pos _)
  have hpointwise : ∀ u : ℝ, 0 < u →
      Tendsto (fun m : ℕ => g m u) atTop (𝓝 (Real.exp (-(1 / 6 : ℝ) * u ^ 2))) := by
    intro u hu
    have hS2_tend : Tendsto
        (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3))
        atTop (𝓝 (1 / 3 : ℝ)) := by
      have hlow_t : Tendsto (fun m : ℕ => ((m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6) / (m : ℝ) ^ 3)
          atTop (𝓝 (1 / 3 : ℝ)) := by
        have h1 : Tendsto (fun m : ℕ => (1 - 1 / (m : ℝ)) * (2 - 1 / (m : ℝ)) / 6) atTop (𝓝 (1 / 3 : ℝ)) := by
          have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_atTop_nhds_zero_nat
          have h2 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
            ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv)).div_const (6 : ℝ))
          convert h2 using 1
          congr 1
          norm_num
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
      have hup_t : Tendsto (fun m : ℕ => ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) / (m : ℝ) ^ 3)
          atTop (𝓝 (1 / 3 : ℝ)) := by
        have h1 : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) * (2 + 1 / (m : ℝ)) / 6) atTop (𝓝 (1 / 3 : ℝ)) := by
          have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_atTop_nhds_zero_nat
          have h2 := ((((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul
            ((tendsto_const_nhds (x := (2 : ℝ))).add hinv)).div_const (6 : ℝ))
          convert h2 using 1
          congr 1
          norm_num
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hup_t ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hpos : (0 : ℝ) < (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by positivity
        have h1 := (sum_term_sq_bounds (m := m) hr).1
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hpos)
        have hsimp : (d : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6) /
            ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) =
            ((m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6) / (m : ℝ) ^ 3 := by
          field_simp [ne_of_gt hd_pos]
        rwa [hsimp] at h2
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hpos : (0 : ℝ) < (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by positivity
        have h1 := (sum_term_sq_bounds (m := m) hr).2
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hpos)
        have hsimp : (d : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) /
            ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) =
            ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) / (m : ℝ) ^ 3 := by
          field_simp [ne_of_gt hd_pos]
        rwa [hsimp] at h2
    have hlow_exp : Tendsto
        (fun m : ℕ => Real.exp (-(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) /
          ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) * (u ^ 2 / 2) - u ^ 4 / (m : ℝ)))
        atTop (𝓝 (Real.exp (-(1 / 6 : ℝ) * u ^ 2))) := by
      have harg : Tendsto
          (fun m : ℕ => -(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) /
            ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) * (u ^ 2 / 2) - u ^ 4 / (m : ℝ))
          atTop (𝓝 (-(1 / 6 : ℝ) * u ^ 2)) := by
        have h1 := ((hS2_tend.neg).mul_const (u ^ 2 / 2)).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => u ^ 4 / (m : ℝ)) atTop (𝓝 0))
        convert h1 using 1
        · ext m; ring
        · congr 1; ring
      exact (Real.continuous_exp.tendsto _).comp harg
    have hup_exp : Tendsto
        (fun m : ℕ => Real.exp (-(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) /
          ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) * (u ^ 2 / 2)))
        atTop (𝓝 (Real.exp (-(1 / 6 : ℝ) * u ^ 2))) := by
      have harg : Tendsto
          (fun m : ℕ => -(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) /
            ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) * (u ^ 2 / 2))
          atTop (𝓝 (-(1 / 6 : ℝ) * u ^ 2)) := by
        have h1 := (hS2_tend.neg).mul_const (u ^ 2 / 2)
        convert h1 using 1
        · ext m; ring
        · congr 1; ring
      exact (Real.continuous_exp.tendsto _).comp harg
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * u ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_exp hup_exp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max M 1)] with m hm
      have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
      have hmM : M ≤ m := le_trans (le_max_left M 1) hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hc_pos : 0 < c m := by dsimp [c]; positivity
      have hu_le : u ≤ Real.sqrt (m : ℝ) / 2 := by
        have h1 : 4 * u ^ 2 ≤ (m : ℝ) := le_trans (le_of_lt hM) (by exact_mod_cast hmM)
        have h2 : 2 * u ≤ Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * u)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      dsimp [g]
      rw [Set.indicator_of_mem (show u ∈ Set.Ioc 0 (Real.sqrt (m : ℝ) / 2) from ⟨hu, hu_le⟩)]
      have harg_le : ∀ k ∈ Finset.Icc 1 m,
          0 ≤ (OMA.S_mo_282451.term d r k : ℝ) * (u / c m) ∧
          (OMA.S_mo_282451.term d r k : ℝ) * (u / c m) ≤ 1 / 2 := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have ha_le : (OMA.S_mo_282451.term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
          rw [term_cast_real hr hk1]
          have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
          have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith
        exact ⟨by positivity, by
          calc (OMA.S_mo_282451.term d r k : ℝ) * (u / c m)
              ≤ ((m : ℝ) * (d : ℝ)) * ((Real.sqrt (m : ℝ) / 2) / c m) :=
                mul_le_mul ha_le (div_le_div_of_nonneg_right hu_le (le_of_lt hc_pos))
                  (by positivity) (by positivity)
            _ = 1 / 2 := by dsimp [c]; field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos, ne_of_gt hsqrt_pos]⟩
      have hP_ge : Real.exp (∑ k ∈ Finset.Icc 1 m,
            (-((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2 -
              ((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 4)) ≤ P d r m (u / c m) := by
        unfold P
        rw [Real.exp_sum]
        apply Finset.prod_le_prod
        · intro k _; exact le_of_lt (Real.exp_pos _)
        · intro k hk
          have h1 := harg_le k hk
          exact exp_neg_half_sq_sub_pow_four_le_cos h1.1 h1.2
      refine le_trans (Real.exp_le_exp.mpr ?_) hP_ge
      rw [Finset.sum_sub_distrib]
      have hc2 : (c m) ^ 2 = (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
        dsimp [c]
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        calc ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))) ^ 2
            = (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * (Real.sqrt (m : ℝ) ^ 2) := by ring
          _ = (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by rw [hsq]; ring
      have hc4 : (c m) ^ 4 = (d : ℝ) ^ 4 * (m : ℝ) ^ 6 := by
        calc (c m) ^ 4 = ((c m) ^ 2) ^ 2 := by ring
          _ = ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) ^ 2 := by rw [hc2]
          _ = (d : ℝ) ^ 4 * (m : ℝ) ^ 6 := by ring
      have hS2_eq : ∑ k ∈ Finset.Icc 1 m, -((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2 =
          -(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) / ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) * (u ^ 2 / 2) := by
        have : ∀ k ∈ Finset.Icc 1 m,
            -((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2 =
            (OMA.S_mo_282451.term d r k : ℝ) ^ 2 * (-(u ^ 2 / 2) / (c m) ^ 2) := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hc2]
        ring
      have hS4_le : ∑ k ∈ Finset.Icc 1 m, ((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 4 ≤ u ^ 4 / (m : ℝ) := by
        calc ∑ k ∈ Finset.Icc 1 m, ((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 4
            ≤ ∑ _k ∈ Finset.Icc 1 m, (((m : ℝ) * (d : ℝ)) * (u / c m)) ^ 4 := by
              apply Finset.sum_le_sum
              intro k hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
              have ha_le : (OMA.S_mo_282451.term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
                rw [term_cast_real hr hk1]
                have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
                have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                nlinarith
              gcongr
          _ = (m : ℝ) * (((m : ℝ) * (d : ℝ)) * (u / c m)) ^ 4 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = u ^ 4 / (m : ℝ) := by
              have : (m : ℝ) * (((m : ℝ) * (d : ℝ)) * (u / c m)) ^ 4 =
                  (m : ℝ) ^ 5 * (d : ℝ) ^ 4 * u ^ 4 / (c m) ^ 4 := by ring
              rw [this, hc4]
              field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos]
      rw [hS2_eq]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (max M 1)] with m hm
      have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
      have hmM : M ≤ m := le_trans (le_max_left M 1) hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hc_pos : 0 < c m := by dsimp [c]; positivity
      have hu_le : u ≤ Real.sqrt (m : ℝ) / 2 := by
        have h1 : 4 * u ^ 2 ≤ (m : ℝ) := le_trans (le_of_lt hM) (by exact_mod_cast hmM)
        have h2 : 2 * u ≤ Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * u)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      dsimp [g]
      rw [Set.indicator_of_mem (show u ∈ Set.Ioc 0 (Real.sqrt (m : ℝ) / 2) from ⟨hu, hu_le⟩)]
      have harg_le : ∀ k ∈ Finset.Icc 1 m,
          0 ≤ (OMA.S_mo_282451.term d r k : ℝ) * (u / c m) ∧
          (OMA.S_mo_282451.term d r k : ℝ) * (u / c m) ≤ 1 / 2 := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have ha_le : (OMA.S_mo_282451.term d r k : ℝ) ≤ (m : ℝ) * (d : ℝ) := by
          rw [term_cast_real hr hk1]
          have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
          have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith
        exact ⟨by positivity, by
          calc (OMA.S_mo_282451.term d r k : ℝ) * (u / c m)
              ≤ ((m : ℝ) * (d : ℝ)) * ((Real.sqrt (m : ℝ) / 2) / c m) :=
                mul_le_mul ha_le (div_le_div_of_nonneg_right hu_le (le_of_lt hc_pos))
                  (by positivity) (by positivity)
            _ = 1 / 2 := by dsimp [c]; field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos, ne_of_gt hsqrt_pos]⟩
      have hc2 : (c m) ^ 2 = (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
        dsimp [c]
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
        calc ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))) ^ 2
            = (d : ℝ) ^ 2 * (m : ℝ) ^ 2 * (Real.sqrt (m : ℝ) ^ 2) := by ring
          _ = (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by rw [hsq]; ring
      unfold P
      calc ∏ k ∈ Finset.Icc 1 m, Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * (u / c m))
          ≤ ∏ k ∈ Finset.Icc 1 m, Real.exp (-((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2) := by
            apply Finset.prod_le_prod
            · intro k hk
              have h1 := harg_le k hk
              exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
            · intro k hk
              have h1 := harg_le k hk
              exact cos_le_exp_neg_half_sq h1.1 (by linarith [Real.pi_gt_three])
        _ = Real.exp (∑ k ∈ Finset.Icc 1 m, -((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(∑ k ∈ Finset.Icc 1 m, (OMA.S_mo_282451.term d r k : ℝ) ^ 2) /
              ((d : ℝ) ^ 2 * (m : ℝ) ^ 3) * (u ^ 2 / 2)) := by
            congr 1
            have : ∀ k ∈ Finset.Icc 1 m,
                -((OMA.S_mo_282451.term d r k : ℝ) * (u / c m)) ^ 2 / 2 =
                (OMA.S_mo_282451.term d r k : ℝ) ^ 2 * (-(u ^ 2 / 2) / (c m) ^ 2) := fun _ _ => by ring
            rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hc2]
            ring
  have hdct : Tendsto (fun m : ℕ => ∫ u in Set.Ioi (0 : ℝ), g (m + 4) u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2))) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun u => Real.exp (-(1 / 12 : ℝ) * u ^ 2))
    · intro m
      dsimp [g]
      exact ((by unfold P; fun_prop : Continuous fun u => P d r (m + 4) (u / c (m + 4))).measurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
    · exact (integrable_exp_neg_mul_sq (b := (1 / 12 : ℝ)) (by norm_num)).integrableOn
    · intro m
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact hbound_func (m + 4) (by omega) u hu
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hpointwise u hu).comp (tendsto_add_atTop_nat 4)
  have hgauss : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 6 : ℝ) * u ^ 2) = Real.sqrt (6 * Real.pi) / 2 := by
    rw [integral_gaussian_Ioi (1 / 6 : ℝ)]
    congr 2
    ring
  rw [hgauss] at hdct
  have hdct' : Tendsto (fun m : ℕ => ∫ u in Set.Ioi (0 : ℝ), g m u) atTop (𝓝 (Real.sqrt (6 * Real.pi) / 2)) :=
    (tendsto_add_atTop_iff_nat 4).mp hdct
  refine hdct'.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (hrewrite m hm).symm

/-! ### Part 4: Minor arc exponential decay on `[1 / (2 * d * m), π / 2]` -/

lemma abs_prod_cos_le_of_subset {d r m : ℕ} (θ : ℝ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 m)
    {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ k ∈ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ B) :
    |P d r m θ| ≤ B ^ S.card := by
  unfold P
  rw [Finset.abs_prod, ← Finset.prod_sdiff hS]
  have h1 : ∏ k ∈ Finset.Icc 1 m \ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ 1 := by
    apply Finset.prod_le_one
    · intro k _; exact abs_nonneg _
    · intro k _; exact Real.abs_cos_le_one _
  have h2 : ∏ k ∈ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ B ^ S.card := by
    calc ∏ k ∈ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)|
        ≤ ∏ _k ∈ S, B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hB
      _ = B ^ S.card := by simp
  calc (∏ k ∈ Finset.Icc 1 m \ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)|) *
        (∏ k ∈ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)|)
      ≤ 1 * B ^ S.card := mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
    _ = B ^ S.card := one_mul _

lemma abs_prod_cos_le_of_step_pairs {d r m L : ℕ} (hL1 : 1 ≤ L) (h4L : 4 * L ≤ m)
    (θ : ℝ) {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hB : ∀ k, 1 ≤ k →
      |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ) *
        Real.cos ((OMA.S_mo_282451.term d r (k + L) : ℝ) * θ)| ≤ B) :
    |P d r m θ| ≤ B ^ (m / 4) := by
  set q : ℕ := m / (2 * L)
  have hq1 : 1 ≤ q := by
    have : 2 * L ≤ m := by omega
    exact Nat.div_pos this (by omega)
  have h4qL : m / 4 ≤ q * L := by
    have hrem : m < (q + 1) * (2 * L) := by
      have hdiv := Nat.lt_div_mul_add (a := m) (b := 2 * L) (by omega)
      have hmul : (q + 1) * (2 * L) = q * (2 * L) + 2 * L := by ring
      rw [hmul]
      exact hdiv
    have h2q : q + 1 ≤ 2 * q := by omega
    have hmul : (q + 1) * (2 * L) ≤ (2 * q) * (2 * L) := Nat.mul_le_mul_right _ h2q
    have h4 : (2 * q) * (2 * L) = 4 * (q * L) := by ring
    omega
  -- Index pairs by (t, s) in range q ×ˢ range L -> k = 2*L*t + s + 1 and k + L = 2*L*t + s + L + 1
  let f1 : ℕ × ℕ → ℕ := fun p => 2 * L * p.1 + p.2 + 1
  let f2 : ℕ × ℕ → ℕ := fun p => 2 * L * p.1 + p.2 + L + 1
  let I := Finset.range q ×ˢ Finset.range L
  let S1 := I.image f1
  let S2 := I.image f2
  have hf1_inj : Set.InjOn f1 I := by
    rintro ⟨t₁, s₁⟩ h₁ ⟨t₂, s₂⟩ h₂ heq
    simp only [I, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
    dsimp [f1] at heq
    have ht : t₁ = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : 2 * L * t₁ + 2 * L ≤ 2 * L * t₂ := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) hlt
        omega
      · have hmul : 2 * L * t₂ + 2 * L ≤ 2 * L * t₁ := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) hgt
        omega
    subst ht
    exact Prod.ext rfl (by omega)
  have hf2_inj : Set.InjOn f2 I := by
    rintro ⟨t₁, s₁⟩ h₁ ⟨t₂, s₂⟩ h₂ heq
    simp only [I, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
    dsimp [f2] at heq
    have ht : t₁ = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : 2 * L * t₁ + 2 * L ≤ 2 * L * t₂ := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) hlt
        omega
      · have hmul : 2 * L * t₂ + 2 * L ≤ 2 * L * t₁ := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) hgt
        omega
    subst ht
    exact Prod.ext rfl (by omega)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨⟨t₁, s₁⟩, h₁, rfl⟩
    rcases hx2 with ⟨⟨t₂, s₂⟩, h₂, heq⟩
    simp only [I, Finset.mem_product, Finset.mem_range] at h₁ h₂
    dsimp [f1, f2] at heq
    have ht : t₁ = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : 2 * L * t₁ + 2 * L ≤ 2 * L * t₂ := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) hlt
        omega
      · have hmul : 2 * L * t₂ + 2 * L ≤ 2 * L * t₁ := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) hgt
        omega
    subst ht
    omega
  have hsub : S1 ∪ S2 ⊆ Finset.Icc 1 m := by
    have hq2L : 2 * L * q ≤ m := by
      simpa [q, mul_comm] using Nat.div_mul_le_self m (2 * L)
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx <;> rw [Finset.mem_image] at hx
    · rcases hx with ⟨⟨t, s⟩, h, rfl⟩
      simp only [I, Finset.mem_product, Finset.mem_range] at h
      simp only [Finset.mem_Icc, f1]
      have hmul : 2 * L * t + 2 * L ≤ 2 * L * q := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) h.1
      omega
    · rcases hx with ⟨⟨t, s⟩, h, rfl⟩
      simp only [I, Finset.mem_product, Finset.mem_range] at h
      simp only [Finset.mem_Icc, f2]
      have hmul : 2 * L * t + 2 * L ≤ 2 * L * q := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left (2 * L) h.1
      omega
  unfold P
  rw [Finset.abs_prod, ← Finset.prod_sdiff hsub]
  have hrem_le : ∏ k ∈ Finset.Icc 1 m \ (S1 ∪ S2),
      |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
  have hpair_prod : ∏ k ∈ S1 ∪ S2, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ B ^ (q * L) := by
    rw [Finset.prod_union hdisj, Finset.prod_image (fun a ha b hb => hf1_inj ha hb),
      Finset.prod_image (fun a ha b hb => hf2_inj ha hb), ← Finset.prod_mul_distrib]
    calc ∏ p ∈ I,
          (|Real.cos ((OMA.S_mo_282451.term d r (f1 p) : ℝ) * θ)| *
            |Real.cos ((OMA.S_mo_282451.term d r (f2 p) : ℝ) * θ)|)
        ≤ ∏ _p ∈ I, B := by
          apply Finset.prod_le_prod
          · intro p _; positivity
          · intro p _
            rw [← abs_mul]
            have hf2_eq : f2 p = f1 p + L := by dsimp [f1, f2]; omega
            rw [hf2_eq]
            exact hB (f1 p) (by dsimp [f1]; omega)
      _ = B ^ (q * L) := by
          simp [I, Finset.card_product]
  have hpow_le : B ^ (q * L) ≤ B ^ (m / 4) := pow_le_pow_of_le_one hB0 hB1 h4qL
  calc (∏ k ∈ Finset.Icc 1 m \ (S1 ∪ S2), |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)|) *
        (∏ k ∈ S1 ∪ S2, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)|)
      ≤ 1 * B ^ (q * L) := mul_le_mul hrem_le hpair_prod (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
    _ = B ^ (q * L) := one_mul _
    _ ≤ B ^ (m / 4) := hpow_le

lemma minor_arc_case1 {d r m : ℕ} (hr : r < d) (hm : 4 ≤ m) (θ : ℝ) (j : ℤ)
    (hε_le : |(d : ℝ) * θ - (j : ℝ) * Real.pi| ≤ Real.pi / 2)
    (hcase1 : 2 * Real.pi / (m : ℝ) ≤ |(d : ℝ) * θ - (j : ℝ) * Real.pi|) :
    |P d r m θ| ≤ ((1 + Real.cos (Real.pi / 4)) / 2) ^ (m / 4) := by
  set ε : ℝ := (d : ℝ) * θ - (j : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hε_pos : 0 < |ε| := lt_of_lt_of_le (by positivity) hcase1
  set c1 : ℝ := (1 + Real.cos (Real.pi / 4)) / 2
  have hc1_lt : c1 < 1 := by
    have : Real.cos (Real.pi / 4) < 1 := by
      rw [Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    dsimp [c1]; linarith
  have hc1_nn : 0 ≤ c1 := by
    dsimp [c1]
    have := Real.cos_nonneg_of_mem_Icc (x := Real.pi / 4) ⟨by linarith, by linarith⟩
    linarith
  set L : ℕ := ⌊Real.pi / (2 * |ε|)⌋₊
  have hL1 : 1 ≤ L := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    linarith
  have h4L : 4 * L ≤ m := by
    have h1 : (L : ℝ) ≤ Real.pi / (2 * |ε|) := Nat.floor_le (by positivity)
    have h2 : Real.pi / (2 * |ε|) ≤ (m : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2 * Real.pi ≤ |ε| * (m : ℝ) := (div_le_iff₀ hm_pos).mp hcase1
      linarith
    have h3 : (4 * L : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h3
  have hLε_ge : Real.pi / 4 ≤ (L : ℝ) * |ε| := by
    have hlt : Real.pi / (2 * |ε|) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2L : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      linarith
    have h1 : Real.pi / (2 * |ε|) ≤ 2 * (L : ℝ) := le_trans (le_of_lt hlt) h2L
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hLε_le : (L : ℝ) * |ε| ≤ Real.pi / 2 := by
    have h1 : (L : ℝ) ≤ Real.pi / (2 * |ε|) := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hε_pos)
    have h3 : Real.pi / (2 * |ε|) * |ε| = Real.pi / 2 := by field_simp [ne_of_gt hε_pos]
    linarith
  have hcos_L : |Real.cos ((L : ℝ) * (d : ℝ) * θ)| ≤ Real.cos (Real.pi / 4) := by
    have harg : (L : ℝ) * (d : ℝ) * θ = (L : ℝ) * ε + (((L : ℤ) * j : ℤ) : ℝ) * Real.pi := by
      dsimp [ε]; push_cast; ring
    have hLε_abs : |(L : ℝ) * ε| = (L : ℝ) * |ε| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg L)]
    rw [harg, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      ← Real.cos_abs ((L : ℝ) * ε), hLε_abs]
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg (Nat.cast_nonneg L) (abs_nonneg ε)], hLε_le⟩)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
      ⟨by positivity, by linarith⟩ hLε_ge
  apply abs_prod_cos_le_of_step_pairs hL1 h4L θ hc1_nn (le_of_lt hc1_lt)
  intro k hk
  rw [term_add_cast_real hr hk, add_mul]
  have hpair := abs_cos_mul_cos_add_le ((OMA.S_mo_282451.term d r k : ℝ) * θ) ((L : ℝ) * (d : ℝ) * θ)
  dsimp [c1]
  linarith

lemma minor_arc_case2 {d r m : ℕ} (hr : r < d) (hcop : Nat.Coprime d r) (hm : 1 ≤ m)
    (θ : ℝ) (j : ℤ) (hdiv : ¬ ((d : ℤ) ∣ j))
    (hcase : |(d : ℝ) * θ - (j : ℝ) * Real.pi| < 2 * Real.pi / (m : ℝ)) :
    |P d r m θ| ≤ (Real.cos (Real.pi / (2 * (d : ℝ)))) ^ (m / (8 * d)) := by
  set ε : ℝ := (d : ℝ) * θ - (j : ℝ) * Real.pi
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set c2 : ℝ := Real.cos (Real.pi / (2 * (d : ℝ)))
  have hc2_nn : 0 ≤ c2 := by
    dsimp [c2]
    have hle : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num) (by linarith)
    have hnn : 0 ≤ Real.pi / (2 * (d : ℝ)) := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
  let S := Finset.Icc 1 (m / (8 * d))
  have hSsub : S ⊆ Finset.Icc 1 m := by
    intro k hk; simp only [S, Finset.mem_Icc] at hk ⊢
    have : m / (8 * d) ≤ m := Nat.div_le_self m (8 * d)
    omega
  have hSbd : ∀ k ∈ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ c2 := by
    intro k hk
    simp only [S, Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    rw [term_cast_real hr hk1]
    apply abs_cos_le_of_dist_pi_mul (by positivity)
      (div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num) (by linarith))
    intro n
    have hdecomp : ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ - (n : ℝ) * Real.pi =
        (((k : ℤ) * j - n) * (d : ℤ) - (r : ℤ) * j : ℤ) / (d : ℝ) * Real.pi +
        ((k : ℝ) - (r : ℝ) / (d : ℝ)) * ε := by
      have hθ_eq : θ = ((j : ℝ) * Real.pi + ε) / (d : ℝ) := by
        dsimp [ε]; field_simp [ne_of_gt hd_pos]; ring
      rw [hθ_eq]
      push_cast
      field_simp [ne_of_gt hd_pos]
      ring
    rw [hdecomp]
    have hM_ne : (((k : ℤ) * j - n) * (d : ℤ) - (r : ℤ) * j : ℤ) ≠ 0 := by
      intro hzero
      have hdvd_rj : (d : ℤ) ∣ (r : ℤ) * j := by
        refine ⟨(k : ℤ) * j - n, ?_⟩
        linarith
      have hcopZ : IsCoprime (d : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      exact hdiv (hcopZ.dvd_of_dvd_mul_left hdvd_rj)
    have hM_abs : (1 : ℝ) ≤ |((((k : ℤ) * j - n) * (d : ℤ) - (r : ℤ) * j : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(((k : ℤ) * j - n) * (d : ℤ) - (r : ℤ) * j : ℤ)| :=
        Int.one_le_abs hM_ne
      exact_mod_cast this
    have hterm1 : Real.pi / (d : ℝ) ≤
        |((((k : ℤ) * j - n) * (d : ℤ) - (r : ℤ) * j : ℤ) : ℝ) / (d : ℝ) * Real.pi| := by
      rw [abs_mul, abs_div, abs_of_pos hd_pos, abs_of_pos hpi]
      have : (1 : ℝ) / (d : ℝ) * Real.pi ≤
          |((((k : ℤ) * j - n) * (d : ℤ) - (r : ℤ) * j : ℤ) : ℝ)| / (d : ℝ) * Real.pi := by
        gcongr
      linarith [show (1 : ℝ) / (d : ℝ) * Real.pi = Real.pi / (d : ℝ) by ring]
    have hterm2 : |((k : ℝ) - (r : ℝ) / (d : ℝ)) * ε| ≤ Real.pi / (4 * (d : ℝ)) := by
      have hkr_nn : 0 ≤ (k : ℝ) - (r : ℝ) / (d : ℝ) := by
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hr_lt : (r : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hr)
        linarith
      have hkr_le : (k : ℝ) - (r : ℝ) / (d : ℝ) ≤ (m : ℝ) / (8 * (d : ℝ)) := by
        have hk_le : 8 * d * k ≤ m := by
          have h1 : k ≤ m / (8 * d) := hk.2
          have h2 := Nat.mul_div_le m (8 * d)
          have h3 : 8 * d * k ≤ 8 * d * (m / (8 * d)) := Nat.mul_le_mul_left _ h1
          omega
        have hkR : 8 * (d : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
        have hr0 : (0 : ℝ) ≤ (r : ℝ) / (d : ℝ) := by positivity
        have : (k : ℝ) ≤ (m : ℝ) / (8 * (d : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      rw [abs_mul, abs_of_nonneg hkr_nn]
      calc ((k : ℝ) - (r : ℝ) / (d : ℝ)) * |ε|
          ≤ ((m : ℝ) / (8 * (d : ℝ))) * (2 * Real.pi / (m : ℝ)) :=
            mul_le_mul hkr_le (le_of_lt hcase) (abs_nonneg _) (by positivity)
        _ = Real.pi / (4 * (d : ℝ)) := by field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos]; ring
    have htri := abs_sub_abs_le_abs_add
      ((((k : ℤ) * j - n) * (d : ℤ) - (r : ℤ) * j : ℤ) / (d : ℝ) * Real.pi)
      (((k : ℝ) - (r : ℝ) / (d : ℝ)) * ε)
    have hhalf : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / (d : ℝ) - Real.pi / (4 * (d : ℝ)) := by
      have : Real.pi / (d : ℝ) - Real.pi / (4 * (d : ℝ)) = 3 * Real.pi / (4 * (d : ℝ)) := by ring
      rw [this]
      have : Real.pi / (2 * (d : ℝ)) = 2 * Real.pi / (4 * (d : ℝ)) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hSc : S.card = m / (8 * d) := by simp [S, Nat.card_Icc]
  rw [← hSc]
  exact abs_prod_cos_le_of_subset θ S hSsub hc2_nn hSbd

lemma minor_arc_case3 {d r m : ℕ} (hr : r < d) (hm : 48 ≤ m)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (1 / (2 * (d : ℝ) * (m : ℝ))) (Real.pi / 2))
    (j : ℤ) (hdiv : (d : ℤ) ∣ j)
    (hcase : |(d : ℝ) * θ - (j : ℝ) * Real.pi| < 2 * Real.pi / (m : ℝ)) :
    |P d r m θ| ≤ (Real.cos (Real.pi / 16)) ^ (m / 16) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set c3 : ℝ := Real.cos (Real.pi / 16)
  have hc3_nn : 0 ≤ c3 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc3_le1 : c3 ≤ 1 := Real.cos_le_one _
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.1
  have hj0 : j = 0 := by
    rcases hdiv with ⟨q, hq⟩
    have hq_zero : q = 0 := by
      have h1 : -(2 * Real.pi / (m : ℝ)) < (d : ℝ) * θ - ((d : ℤ) * q : ℤ) * Real.pi := by
        have := (abs_lt.mp hcase).1; rwa [hq] at this
      have h2 : (d : ℝ) * θ - ((d : ℤ) * q : ℤ) * Real.pi < 2 * Real.pi / (m : ℝ) := by
        have := (abs_lt.mp hcase).2; rwa [hq] at this
      have h2m : 2 * Real.pi / (m : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hm_pos (by norm_num)]
        have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
        nlinarith
      have hθ1 : θ ≤ Real.pi / 2 := hθ.2
      have hq_lt1 : (q : ℝ) < 1 := by
        have hlt : (d : ℝ) * ((q : ℝ) * Real.pi) < (d : ℝ) * (Real.pi / 2) + Real.pi / 2 := by
          push_cast at h1; nlinarith
        by_contra hqge
        push Not at hqge
        have hqp : Real.pi ≤ (q : ℝ) * Real.pi := by nlinarith
        have hdqp : (d : ℝ) * Real.pi ≤ (d : ℝ) * ((q : ℝ) * Real.pi) :=
          mul_le_mul_of_nonneg_left hqp (le_of_lt hd_pos)
        nlinarith
      have hq_gt : (-1 : ℝ) < (q : ℝ) := by
        have hgt : -(Real.pi / 2) < (d : ℝ) * ((q : ℝ) * Real.pi) := by
          push_cast at h2; nlinarith
        by_contra hqle
        push Not at hqle
        have hqp : (q : ℝ) * Real.pi ≤ -Real.pi := by nlinarith
        have hdqp : (d : ℝ) * ((q : ℝ) * Real.pi) ≤ (d : ℝ) * (-Real.pi) :=
          mul_le_mul_of_nonneg_left hqp (le_of_lt hd_pos)
        nlinarith
      have hq_lt1' : q < 1 := by exact_mod_cast hq_lt1
      have hq_gt' : -1 < q := by exact_mod_cast hq_gt
      omega
    simp [hq, hq_zero]
  have hdθ_lo : 1 / (2 * (m : ℝ)) ≤ (d : ℝ) * θ := by
    have h1 := mul_le_mul_of_nonneg_left hθ.1 (le_of_lt hd_pos)
    have h2 : (d : ℝ) * (1 / (2 * (d : ℝ) * (m : ℝ))) = 1 / (2 * (m : ℝ)) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hm_pos]
    linarith
  have hdθ_hi : (d : ℝ) * θ < 2 * Real.pi / (m : ℝ) := by
    have h1 := (abs_lt.mp hcase).2
    rw [hj0] at h1
    simpa using h1
  by_cases hsub : (d : ℝ) * θ ≤ Real.pi / (2 * (m : ℝ))
  · let S := Finset.Icc (m / 2 + 1) m
    have hSsub : S ⊆ Finset.Icc 1 m := by
      intro k hk; simp only [S, Finset.mem_Icc] at hk ⊢; omega
    have hSbd : ∀ k ∈ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ c3 := by
      intro k hk
      simp only [S, Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k := by omega
      rw [term_cast_real hr hk1]
      have hlow : Real.pi / 16 ≤ ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ := by
        have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hr
        have hstep1 : ((k : ℝ) - 1) * ((d : ℝ) * θ) ≤ ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ := by nlinarith
        have hkm2 : ((m : ℝ) - 1) / 2 ≤ (k : ℝ) - 1 := by
          have : m ≤ 2 * (k - 1) + 1 := by omega
          have h' : (m : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          rw [Nat.cast_sub hk1] at h'
          push_cast at h'
          linarith
        have hprod_ge : ((m : ℝ) - 1) / 2 * (1 / (2 * (m : ℝ))) ≤ ((k : ℝ) - 1) * ((d : ℝ) * θ) :=
          mul_le_mul hkm2 hdθ_lo (by positivity) (by
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            linarith)
        have hm24 : (24 : ℝ) ≤ m := by exact_mod_cast (by omega : 24 ≤ m)
        have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
        have hfrac : Real.pi / 16 ≤ ((m : ℝ) - 1) / 2 * (1 / (2 * (m : ℝ))) := by
          rw [show ((m : ℝ) - 1) / 2 * (1 / (2 * (m : ℝ))) = ((m : ℝ) - 1) / (4 * (m : ℝ)) by ring]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        linarith
      have hhigh : ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ ≤ Real.pi / 2 := by
        have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hk.2
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hkd_le : (k : ℝ) * (d : ℝ) - (r : ℝ) ≤ (m : ℝ) * (d : ℝ) := by nlinarith
        have h1 : ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ ≤ (m : ℝ) * ((d : ℝ) * θ) := by
          have := mul_le_mul_of_nonneg_right hkd_le hθ0
          linarith
        have h2 : (m : ℝ) * ((d : ℝ) * θ) ≤ (m : ℝ) * (Real.pi / (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hsub (le_of_lt hm_pos)
        have h3 : (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 := by
          field_simp [ne_of_gt hm_pos]
        linarith
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhigh⟩)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
        ⟨by linarith, by linarith⟩ hlow
    have hcard : m / 16 ≤ S.card := by
      have hSc : S.card = m - m / 2 := by dsimp [S]; rw [Nat.card_Icc]; omega
      omega
    exact le_trans (abs_prod_cos_le_of_subset θ S hSsub hc3_nn hSbd)
      (pow_le_pow_of_le_one hc3_nn hc3_le1 hcard)
  · push Not at hsub
    let S := Finset.Icc (m / 8 + 2) (m / 4)
    have hSsub : S ⊆ Finset.Icc 1 m := by
      intro k hk; simp only [S, Finset.mem_Icc] at hk ⊢; omega
    have hSbd : ∀ k ∈ S, |Real.cos ((OMA.S_mo_282451.term d r k : ℝ) * θ)| ≤ c3 := by
      intro k hk
      simp only [S, Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k := by omega
      rw [term_cast_real hr hk1]
      have hlow : Real.pi / 16 ≤ ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ := by
        have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hr
        have hstep1 : ((k : ℝ) - 1) * ((d : ℝ) * θ) ≤ ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ := by nlinarith
        have hkm8 : (m : ℝ) / 8 ≤ (k : ℝ) - 1 := by
          have h3 : m ≤ 8 * (k - 1) := by omega
          have hR : (m : ℝ) ≤ 8 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h3
          rw [Nat.cast_sub hk1] at hR
          push_cast at hR
          linarith
        have hprod_ge : ((m : ℝ) / 8) * (Real.pi / (2 * (m : ℝ))) ≤ ((k : ℝ) - 1) * ((d : ℝ) * θ) :=
          mul_le_mul hkm8 (le_of_lt hsub) (by positivity) (by
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            linarith)
        have hsimp : ((m : ℝ) / 8) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 16 := by
          field_simp [ne_of_gt hm_pos]; ring
        linarith
      have hhigh : ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ ≤ Real.pi / 2 := by
        have hkm4 : (k : ℝ) ≤ (m : ℝ) / 4 := by
          have : 4 * k ≤ m := by omega
          have hR : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hkd_le : (k : ℝ) * (d : ℝ) - (r : ℝ) ≤ ((m : ℝ) / 4) * (d : ℝ) := by nlinarith
        have h1 : ((k : ℝ) * (d : ℝ) - (r : ℝ)) * θ ≤ ((m : ℝ) / 4) * ((d : ℝ) * θ) := by
          have := mul_le_mul_of_nonneg_right hkd_le hθ0
          linarith
        have h2 : ((m : ℝ) / 4) * ((d : ℝ) * θ) ≤ ((m : ℝ) / 4) * (2 * Real.pi / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hdθ_hi) (by positivity)
        have h3 : ((m : ℝ) / 4) * (2 * Real.pi / (m : ℝ)) = Real.pi / 2 := by
          field_simp [ne_of_gt hm_pos]; ring
        linarith
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhigh⟩)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
        ⟨by linarith, by linarith⟩ hlow
    have hcard : m / 16 ≤ S.card := by
      have hSc : S.card = m / 4 - (m / 8 + 1) := by dsimp [S]; rw [Nat.card_Icc]; omega
      omega
    exact le_trans (abs_prod_cos_le_of_subset θ S hSsub hc3_nn hSbd)
      (pow_le_pow_of_le_one hc3_nn hc3_le1 hcard)

lemma minor_arc_exp_bound {d r : ℕ} (hr : r < d) (hcop : Nat.Coprime d r) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      ∀ θ ∈ Set.Icc (1 / (2 * (d : ℝ) * (m : ℝ))) (Real.pi / 2),
        |P d r m θ| ≤ ρ ^ m := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpi : 0 < Real.pi := Real.pi_pos
  set c2 : ℝ := Real.cos (Real.pi / (2 * (d : ℝ)))
  set c3 : ℝ := Real.cos (Real.pi / 16)
  set c1 : ℝ := (1 + Real.cos (Real.pi / 4)) / 2
  have hc1_lt : c1 < 1 := by
    have : Real.cos (Real.pi / 4) < 1 := by
      rw [Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    dsimp [c1]; linarith
  have hc1_nn : 0 ≤ c1 := by
    dsimp [c1]; linarith [Real.cos_nonneg_of_mem_Icc (x := Real.pi / 4) ⟨by linarith, by linarith⟩]
  have hc2_lt : c2 < 1 := by
    dsimp [c2]
    have hpos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hle : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num) (by linarith)
    calc Real.cos (Real.pi / (2 * (d : ℝ))) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_refl 0, by linarith⟩ ⟨le_of_lt hpos, by linarith⟩ hpos
      _ = 1 := Real.cos_zero
  have hc2_nn : 0 ≤ c2 := by
    dsimp [c2]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hnn : 0 ≤ Real.pi / (2 * (d : ℝ)) := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith,
      div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num) (by linarith)⟩
  have hc3_lt : c3 < 1 := by
    dsimp [c3]
    calc Real.cos (Real.pi / 16) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_refl 0, by linarith⟩ ⟨by positivity, by linarith⟩ (by positivity)
      _ = 1 := Real.cos_zero
  have hc3_nn : 0 ≤ c3 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  set B : ℝ := max c1 (max c2 c3)
  have hB0 : 0 ≤ B := le_trans hc1_nn (le_max_left _ _)
  have hB1 : B < 1 := max_lt hc1_lt (max_lt hc2_lt hc3_lt)
  set K : ℕ := 16 * d
  have hK_pos : 0 < K := by dsimp [K]; omega
  set ρ : ℝ := if B = 0 then 0 else B ^ ((1 : ℝ) / (2 * (K : ℝ)))
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; split_ifs <;> positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]; split_ifs with hBz
    · norm_num
    · exact Real.rpow_lt_one (le_of_lt (lt_of_le_of_ne hB0 (Ne.symm hBz))) hB1 (by positivity)
  refine ⟨ρ, hρ0, hρ1, 2 * K + 48, ?_⟩
  intro m hm θ hθ
  have hBpow_le_ρ : B ^ (m / K) ≤ ρ ^ m := by
    have hdiv_ge : (m : ℝ) / (2 * (K : ℝ)) ≤ ((m / K : ℕ) : ℝ) := by
      have h1 : m < (m / K + 1) * K := by
        have := Nat.lt_div_mul_add (a := m) (b := K) hK_pos; linarith
      have h2 : 1 ≤ m / K := Nat.div_pos (by omega) hK_pos
      have h3 : m / K + 1 ≤ 2 * (m / K) := by omega
      have h4 : m ≤ 2 * (m / K) * K :=
        le_trans (le_of_lt h1) (Nat.mul_le_mul_right K h3)
      have h4R : (m : ℝ) ≤ 2 * ((m / K : ℕ) : ℝ) * (K : ℝ) := by exact_mod_cast h4
      rw [div_le_iff₀ (by positivity)]; linarith
    dsimp [ρ]
    split_ifs with hBz
    · rw [hBz, zero_pow (by have : 1 ≤ m / K := Nat.div_pos (by omega) hK_pos; omega),
        zero_pow (by omega)]
    · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBz)
      rw [← Real.rpow_natCast B (m / K), ← Real.rpow_natCast (B ^ ((1 : ℝ) / (2 * (K : ℝ)))) m,
        ← Real.rpow_mul (le_of_lt hBpos)]
      apply Real.rpow_le_rpow_of_exponent_ge hBpos (le_of_lt hB1)
      have : (1 : ℝ) / (2 * (K : ℝ)) * (m : ℝ) = (m : ℝ) / (2 * (K : ℝ)) := by ring
      rw [this]; exact hdiv_ge
  refine le_trans ?_ hBpow_le_ρ
  let j : ℤ := round ((d : ℝ) * θ / Real.pi)
  have hε_le : |(d : ℝ) * θ - (j : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have hround := abs_sub_round ((d : ℝ) * θ / Real.pi)
    have hε_eq : (d : ℝ) * θ - (j : ℝ) * Real.pi = ((d : ℝ) * θ / Real.pi - (j : ℝ)) * Real.pi := by
      dsimp [j]; field_simp [ne_of_gt hpi]
    rw [hε_eq, abs_mul, abs_of_pos hpi]; nlinarith
  by_cases hcase1 : 2 * Real.pi / (m : ℝ) ≤ |(d : ℝ) * θ - (j : ℝ) * Real.pi|
  · have h1 := minor_arc_case1 hr (by omega) θ j hε_le hcase1
    have hdiv_le : m / K ≤ m / 4 := Nat.div_le_div_left (by dsimp [K]; omega) (by norm_num)
    exact le_trans h1 (le_trans (pow_le_pow_left₀ hc1_nn (le_max_left _ _) _)
      (pow_le_pow_of_le_one hB0 (le_of_lt hB1) hdiv_le))
  · push Not at hcase1
    by_cases hdiv : (d : ℤ) ∣ j
    · have h3 := minor_arc_case3 hr (by omega) θ hθ j hdiv hcase1
      have hdiv_le : m / K ≤ m / 16 := Nat.div_le_div_left (by dsimp [K]; omega) (by norm_num)
      exact le_trans h3 (le_trans (pow_le_pow_left₀ hc3_nn (le_trans (le_max_right _ _) (le_max_right _ _)) _)
        (pow_le_pow_of_le_one hB0 (le_of_lt hB1) hdiv_le))
    · have h2 := minor_arc_case2 hr hcop (by omega) θ j hdiv hcase1
      have hdiv_le : m / K ≤ m / (8 * d) := Nat.div_le_div_left (by dsimp [K]; omega) (by omega)
      exact le_trans h2 (le_trans (pow_le_pow_left₀ hc2_nn (le_trans (le_max_left _ _) (le_max_right _ _)) _)
        (pow_le_pow_of_le_one hB0 (le_of_lt hB1) hdiv_le))

lemma minor_arc_tendsto {d r : ℕ} (hr : r < d) (hcop : Nat.Coprime d r) :
    Tendsto
      (fun m : ℕ => (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (1 / (2 * (d : ℝ) * (m : ℝ)))..(Real.pi / 2), P d r m θ)
      atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨ρ, hρ0, hρ1, M₀, hbound⟩ := minor_arc_exp_bound hr hcop
  have hnorm_tend : Tendsto (fun m : ℕ => (d : ℝ) * (Real.pi / 2) * ((m : ℝ) ^ 2 * ρ ^ m)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * ρ ^ m) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_nonneg hρ0])
    simpa using hpow.const_mul ((d : ℝ) * (Real.pi / 2))
  refine squeeze_zero_norm' ?_ hnorm_tend
  filter_upwards [Filter.eventually_ge_atTop (max M₀ 2)] with m hm
  have hmM : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hle_pi : 1 / (2 * (d : ℝ) * (m : ℝ)) ≤ Real.pi / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2dm : (4 : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hint_le : ‖∫ θ in (1 / (2 * (d : ℝ) * (m : ℝ)))..(Real.pi / 2), P d r m θ‖ ≤
      ρ ^ m * (Real.pi / 2) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / (2 * (d : ℝ) * (m : ℝ)))
      (b := Real.pi / 2) (f := P d r m) (C := ρ ^ m) (fun θ hθ => by
        rw [Set.uIoc_of_le hle_pi] at hθ
        rw [Real.norm_eq_abs]
        exact hbound m hmM θ ⟨le_of_lt hθ.1, hθ.2⟩)
    have hlen : |Real.pi / 2 - 1 / (2 * (d : ℝ) * (m : ℝ))| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg (by linarith)]
      have : 0 ≤ 1 / (2 * (d : ℝ) * (m : ℝ)) := by positivity
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlen (pow_nonneg hρ0 m))
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ‖∫ θ in (1 / (2 * (d : ℝ) * (m : ℝ)))..(Real.pi / 2), P d r m θ‖
      ≤ (d : ℝ) * ((m : ℝ) * (m : ℝ)) * (ρ ^ m * (Real.pi / 2)) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hm_pos)) (le_of_lt hd_pos)
        · exact hint_le
        · exact norm_nonneg _
        · positivity
    _ = (d : ℝ) * (Real.pi / 2) * ((m : ℝ) ^ 2 * ρ ^ m) := by ring

lemma tendsto_scaled_integral {d r : ℕ} (hr : r < d) (hcop : Nat.Coprime d r) :
    Tendsto
      (fun m : ℕ => (d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), P d r m θ)
      atTop (𝓝 (Real.sqrt (6 * Real.pi) / 2)) := by
  have hsum := (major_arc_tendsto hr).add (minor_arc_tendsto hr hcop)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  have hcont : Continuous (P d r m) := by unfold P; fun_prop
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]

end OMA.P_mo_282451

theorem OMA.solution : type_of% @OMA.S_mo_282451.main := by
  intro d r hr hcop
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlim : Filter.Tendsto
      (fun m : ℕ => ((2 / Real.pi) / Real.sqrt (6 / Real.pi)) *
        ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), OMA.P_mo_282451.P d r m θ))
      Filter.atTop (nhds 1) := by
    have h1 := (OMA.P_mo_282451.tendsto_scaled_integral hr hcop).const_mul
      ((2 / Real.pi) / Real.sqrt (6 / Real.pi))
    have hconst : ((2 / Real.pi) / Real.sqrt (6 / Real.pi)) * (Real.sqrt (6 * Real.pi) / 2) = 1 := by
      have hsq : Real.sqrt (6 * Real.pi) / Real.sqrt (6 / Real.pi) = Real.pi := by
        rw [← Real.sqrt_div (by positivity)]
        have : (6 * Real.pi) / (6 / Real.pi) = Real.pi ^ 2 := by
          field_simp [ne_of_gt hpi_pos]
        rw [this, Real.sqrt_sq (le_of_lt hpi_pos)]
      have hne : Real.sqrt (6 / Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      calc ((2 / Real.pi) / Real.sqrt (6 / Real.pi)) * (Real.sqrt (6 * Real.pi) / 2)
          = (1 / Real.pi) * (Real.sqrt (6 * Real.pi) / Real.sqrt (6 / Real.pi)) := by
            field_simp [ne_of_gt hpi_pos, hne]
        _ = (1 / Real.pi) * Real.pi := by rw [hsq]
        _ = 1 := one_div_mul_cancel (ne_of_gt hpi_pos)
    rwa [hconst] at h1
  have hlim_inf : Filter.Tendsto
      (fun m : ℕ => ((2 / Real.pi) / Real.sqrt (6 / Real.pi)) *
        ((d : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), OMA.P_mo_282451.P d r m θ))
      (Filter.atTop ⊓ Filter.principal {m | Even (OMA.S_mo_282451.total d r m)}) (nhds 1) :=
    hlim.mono_left inf_le_left
  refine hlim_inf.congr' ?_
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop ⊓ Filter.principal {m | Even (OMA.S_mo_282451.total d r m)},
      1 ≤ m :=
    (Filter.eventually_ge_atTop 1).filter_mono inf_le_left
  have hev2 : ∀ᶠ m : ℕ in Filter.atTop ⊓ Filter.principal {m | Even (OMA.S_mo_282451.total d r m)},
      Even (OMA.S_mo_282451.total d r m) :=
    (Filter.eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  filter_upwards [hev1, hev2] with m hm1 heven
  rw [OMA.P_mo_282451.f_eq_integral_zero_pi_div_two d r m heven]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hrpow : (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) * Real.sqrt (m : ℝ) := by
    have hsplit : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hm_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (6 / Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hm_sqrt_ne : (m : ℝ) * Real.sqrt (m : ℝ) ≠ 0 := by positivity
  field_simp [ne_of_gt hd_pos, ne_of_gt hpi_pos, h2m, hsqrt_ne, hm_sqrt_ne]


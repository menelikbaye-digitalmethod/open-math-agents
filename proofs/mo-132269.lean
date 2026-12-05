import OMAStatements.S_mo_132269

-- Problem: An elementary expression for $_3F_2(1,1,9/4;2,2;-1)$
-- Upstream: formal-conjectures statements/mo-132269.lean:0 (declaration OMA.S_mo_132269.main)
-- Credit: @MattPrig

open Filter Topology MeasureTheory

private noncomputable def c : ℕ → ℝ
  | 0 => 1
  | n + 1 => -(((n : ℝ) + 5 / 4) / ((n : ℝ) + 1)) * c n

private lemma gamma_eq_c (n : ℕ) :
    (-1 : ℝ) ^ n * Real.Gamma (5 / 4 + (n : ℝ)) =
      (Real.Gamma (1 / 4) / 4) * (n.factorial : ℝ) * c n := by
  induction n with
  | zero =>
    have h54 : Real.Gamma (5 / 4 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
      have := Real.Gamma_add_one (show (1 / 4 : ℝ) ≠ 0 by norm_num)
      have heq : (1 / 4 : ℝ) + 1 = 5 / 4 := by norm_num
      rw [heq] at this
      exact this
    simp [c, h54]
    ring
  | succ n ih =>
    have hne : (5 / 4 : ℝ) + (n : ℝ) ≠ 0 := by positivity
    have hgam : Real.Gamma (5 / 4 + ((n + 1 : ℕ) : ℝ)) =
        (5 / 4 + (n : ℝ)) * Real.Gamma (5 / 4 + (n : ℝ)) := by
      rw [show (5 / 4 : ℝ) + ((n + 1 : ℕ) : ℝ) = (5 / 4 + (n : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hne
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ, hgam]
    calc
      (-1 : ℝ) ^ n * (-1) * ((5 / 4 + (n : ℝ)) * Real.Gamma (5 / 4 + (n : ℝ)))
          = -(5 / 4 + (n : ℝ)) * ((-1 : ℝ) ^ n * Real.Gamma (5 / 4 + (n : ℝ))) := by ring
      _ = -(5 / 4 + (n : ℝ)) * ((Real.Gamma (1 / 4) / 4) * (n.factorial : ℝ) * c n) := by rw [ih]
      _ = (Real.Gamma (1 / 4) / 4) * (((n + 1).factorial : ℕ) : ℝ) * c (n + 1) := by
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, c]
        field_simp [hn1]
        ring

private lemma term_eq_c {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_mo_132269.term n = (Real.Gamma (1 / 4) / 4) * (c n / (n : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold OMA.S_mo_132269.term
  rw [gamma_eq_c (m + 1)]
  have hgam : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Real.Gamma_nat_eq_factorial m
  rw [hgam]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.factorial_succ, Nat.cast_mul]
  field_simp [hm_ne, hn_ne]

private lemma c_sq_le {n : ℕ} (hn : 1 ≤ n) : c n ^ 2 ≤ (25 / 16 : ℝ) * (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hne
    · norm_num [c]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hne
      have ih' := ih hn1
      have hsq : c (n + 1) ^ 2 = (((n : ℝ) + 5 / 4) / ((n : ℝ) + 1)) ^ 2 * c n ^ 2 := by
        simp only [c]
        ring
      rw [hsq]
      have hstep : (((n : ℝ) + 5 / 4) / ((n : ℝ) + 1)) ^ 2 * ((25 / 16 : ℝ) * (n : ℝ)) ≤
          (25 / 16 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
        push_cast
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [sq_nonneg (n : ℝ)]
      exact (mul_le_mul_of_nonneg_left ih' (sq_nonneg _)).trans hstep

private lemma tendsto_abs_c_div :
    Tendsto (fun N : ℕ => |c (N + 1)| / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun N : ℕ => (|c (N + 1)| / ((N + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun N : ℕ => (25 / 16 : ℝ) / ((N + 1 : ℕ) : ℝ))
      (fun N => sq_nonneg _) ?_ ?_
    · intro N
      have h1 : (|c (N + 1)| / ((N + 1 : ℕ) : ℝ)) ^ 2 =
          c (N + 1) ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_pow, sq_abs]
      rw [h1]
      have hle := c_sq_le (show 1 ≤ N + 1 by omega)
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      calc
        c (N + 1) ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2
            ≤ ((25 / 16 : ℝ) * ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hle (sq_nonneg _)
        _ = (25 / 16 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
          field_simp [hpos.ne']
    · have hinv : Tendsto (fun N : ℕ => (25 / 16 : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹) atTop
          (𝓝 ((25 / 16 : ℝ) * 0)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (25 / 16 : ℝ)
      simpa [div_eq_mul_inv] using hinv
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N => ?_
  exact Real.sqrt_sq (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

private noncomputable def fN (N : ℕ) (t : ℝ) : ℝ := ∑ n ∈ Finset.range (N + 1), c n * t ^ n

private noncomputable def PN (N : ℕ) (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, c n * t ^ (n - 1)

private lemma fN_zero (N : ℕ) : fN N 0 = 1 := by
  unfold fN
  rw [Finset.sum_eq_single 0]
  · simp [c]
  · intro b _ hb0
    rw [zero_pow hb0, mul_zero]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.succ_pos N))

private lemma fN_sub_one (N : ℕ) (t : ℝ) : fN N t - 1 = t * PN N t := by
  unfold fN PN
  rw [Finset.sum_range_succ', c, pow_zero, mul_one, add_sub_cancel_right]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, hN⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro n1 hn1 n2 hn2 heq
    obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hn1
    obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hn2
    omega
  · intro m hm
    refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by omega⟩
  · intro n hn
    obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hn
    have heq : n - 1 + 1 = n := by omega
    rw [pow_succ, heq]
    ring

private lemma integral_PN (N : ℕ) :
    ∫ t in (0 : ℝ)..1, PN N t = ∑ n ∈ Finset.Icc 1 N, c n / (n : ℝ) := by
  unfold PN
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hn
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have heq : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
    rw [heq, hcast, one_pow, zero_pow (by omega), sub_zero]
    ring
  · intro n _
    exact ((continuous_pow (n - 1)).const_mul (c n)).intervalIntegrable 0 1

private lemma poly_deriv_cancel (N : ℕ) (t : ℝ) :
    (5 / 4 : ℝ) * fN N t +
      (1 + t) * (∑ n ∈ Finset.range (N + 1), c n * ((n : ℝ) * t ^ (n - 1))) =
      -((N + 1 : ℕ) : ℝ) * c (N + 1) * t ^ N := by
  induction N with
  | zero =>
    simp [fN, c]
  | succ N ih =>
    have hf : fN (N + 1) t = fN N t + c (N + 1) * t ^ (N + 1) := by
      unfold fN
      exact Finset.sum_range_succ _ (N + 1)
    have hfd : ∑ n ∈ Finset.range (N + 2), c n * ((n : ℝ) * t ^ (n - 1)) =
        (∑ n ∈ Finset.range (N + 1), c n * ((n : ℝ) * t ^ (n - 1))) +
          c (N + 1) * (((N + 1 : ℕ) : ℝ) * t ^ N) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hf, hfd]
    have hc_next : -((N + 2 : ℕ) : ℝ) * c (N + 2) = (((N + 1 : ℕ) : ℝ) + 5 / 4) * c (N + 1) := by
      simp only [c]
      have hne : (((N + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    calc
      (5 / 4 : ℝ) * (fN N t + c (N + 1) * t ^ (N + 1)) +
          (1 + t) * ((∑ n ∈ Finset.range (N + 1), c n * ((n : ℝ) * t ^ (n - 1))) +
            c (N + 1) * (((N + 1 : ℕ) : ℝ) * t ^ N))
          = ((5 / 4 : ℝ) * fN N t +
              (1 + t) * (∑ n ∈ Finset.range (N + 1), c n * ((n : ℝ) * t ^ (n - 1)))) +
            ((N + 1 : ℕ) : ℝ) * c (N + 1) * t ^ N +
            (((N + 1 : ℕ) : ℝ) + 5 / 4) * c (N + 1) * t ^ (N + 1) := by
          rw [pow_succ]; ring
      _ = (((N + 1 : ℕ) : ℝ) + 5 / 4) * c (N + 1) * t ^ (N + 1) := by rw [ih]; ring
      _ = -((N + 2 : ℕ) : ℝ) * c (N + 2) * t ^ (N + 1) := by rw [hc_next]

private lemma hasDerivAt_mul_fN (N : ℕ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x => (1 + x) ^ (5 / 4 : ℝ) * fN N x)
      (-((N + 1 : ℕ) : ℝ) * c (N + 1) * t ^ N * (1 + t) ^ (1 / 4 : ℝ)) t := by
  have h1t : 0 < 1 + t := by linarith
  have hd_pow : HasDerivAt (fun x => (1 + x) ^ (5 / 4 : ℝ))
      ((5 / 4 : ℝ) * (1 + t) ^ (1 / 4 : ℝ)) t := by
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h0 := hadd.rpow_const (p := (5 / 4 : ℝ)) (Or.inl h1t.ne')
    exact h0.congr_deriv (by rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]; ring)
  have hd_fN : HasDerivAt (fN N) (∑ n ∈ Finset.range (N + 1), c n * ((n : ℝ) * t ^ (n - 1))) t := by
    unfold fN
    exact HasDerivAt.fun_sum (u := Finset.range (N + 1)) (A := fun n x => c n * x ^ n)
      (A' := fun n => c n * ((n : ℝ) * t ^ (n - 1))) fun n _ => (hasDerivAt_pow n t).const_mul (c n)
  have hmul := hd_pow.mul hd_fN
  refine hmul.congr_deriv ?_
  have hrpow : (1 + t) ^ (5 / 4 : ℝ) = (1 + t) ^ (1 / 4 : ℝ) * (1 + t) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add h1t, Real.rpow_one]
  rw [hrpow]
  have hcan := poly_deriv_cancel N t
  linear_combination (1 + t) ^ (1 / 4 : ℝ) * hcan

private noncomputable def h (t : ℝ) : ℝ :=
  if t = 0 then -(5 / 4 : ℝ) else ((1 + t) ^ (-(5 / 4 : ℝ)) - 1) / t

private lemma continuousOn_h : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hd : HasDerivAt (fun x : ℝ => (1 + x) ^ (-(5 / 4 : ℝ))) (-(5 / 4 : ℝ)) 0 := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 (0 : ℝ) := (hasDerivAt_id 0).const_add 1
      have h0 := hadd.rpow_const (p := -(5 / 4 : ℝ)) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
      simpa using h0
    have hslope : Tendsto (fun x : ℝ => x⁻¹ * ((1 + x) ^ (-(5 / 4 : ℝ)) - (1 + (0 : ℝ)) ^ (-(5 / 4 : ℝ))))
        (𝓝[≠] (0 : ℝ)) (𝓝 (-(5 / 4 : ℝ))) := by
      simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
    have hlim : Tendsto h (𝓝[≠] (0 : ℝ)) (𝓝 (h 0)) := by
      have heq : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
          h x = x⁻¹ * ((1 + x) ^ (-(5 / 4 : ℝ)) - (1 + (0 : ℝ)) ^ (-(5 / 4 : ℝ))) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
        simp [h, hx, div_eq_inv_mul]
      rw [show h 0 = -(5 / 4 : ℝ) by simp [h]]
      exact hslope.congr' (heq.mono fun _ hx => hx.symm)
    exact (continuousAt_iff_punctured_nhds.mpr hlim).continuousWithinAt
  · have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hc1 : ContinuousAt (fun x : ℝ => ((1 + x) ^ (-(5 / 4 : ℝ)) - 1) / x) t := by
      refine ContinuousAt.div ?_ continuousAt_id ht0
      refine ContinuousAt.sub ?_ continuousAt_const
      exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1t))
    have hev : h =ᶠ[𝓝 t] fun x : ℝ => ((1 + x) ^ (-(5 / 4 : ℝ)) - 1) / x := by
      filter_upwards [isOpen_ne.mem_nhds ht0] with x hx
      simp [h, hx]
    exact (hc1.congr hev.symm).continuousWithinAt

private lemma abs_PN_sub_h_le (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |PN N t - h t| ≤ |c (N + 1)| * t ^ N := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hP0 : PN N 0 = -(5 / 4 : ℝ) ∨ N = 0 := by
      by_cases hN0 : N = 0
      · exact Or.inr hN0
      · left
        unfold PN
        rw [Finset.sum_eq_single 1]
        · norm_num [c]
        · intro b hb hb1
          have h1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          rw [zero_pow (by omega), mul_zero]
        · intro h1
          exfalso
          exact h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rcases hP0 with hP0 | rfl
    · have hh0 : h 0 = -(5 / 4 : ℝ) := by simp [h]
      rw [hP0, hh0, sub_self, abs_zero]
      positivity
    · simp [PN, h, c]
  · have ht_ne : t ≠ 0 := ht_pos.ne'
    have h1t : 0 < 1 + t := by linarith
    have hint_core : IntervalIntegrable (fun s : ℝ => s ^ N * (1 + s) ^ (1 / 4 : ℝ)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
      intro x hx
      have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
      have hc1 : ContinuousAt (fun y : ℝ => y ^ N) x := (continuous_pow N).continuousAt
      have hc2 : ContinuousAt (fun y : ℝ => (1 + y) ^ (1 / 4 : ℝ)) x :=
        ((continuous_const.add continuous_id).continuousAt).rpow_const (Or.inl hx1)
      exact (hc1.mul hc2).continuousWithinAt
    have hftc : ∫ s in (0 : ℝ)..t,
        (-((N + 1 : ℕ) : ℝ) * c (N + 1) * s ^ N * (1 + s) ^ (1 / 4 : ℝ)) =
        (1 + t) ^ (5 / 4 : ℝ) * fN N t - 1 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => (1 + x) ^ (5 / 4 : ℝ) * fN N x)
        (f' := fun x => -((N + 1 : ℕ) : ℝ) * c (N + 1) * x ^ N * (1 + x) ^ (1 / 4 : ℝ))
        (a := 0) (b := t)
        (fun x hx => by
          rw [Set.uIcc_of_le ht.1] at hx
          exact hasDerivAt_mul_fN N (by linarith [hx.1]))
        (by
          have := hint_core.const_mul (-((N + 1 : ℕ) : ℝ) * c (N + 1))
          exact this.congr fun x _ => by ring)
      rw [fN_zero N] at h1
      simpa using h1
    have hInt_eq : (1 + t) ^ (5 / 4 : ℝ) * fN N t - 1 =
        (-((N + 1 : ℕ) : ℝ) * c (N + 1)) * ∫ s in (0 : ℝ)..t, s ^ N * (1 + s) ^ (1 / 4 : ℝ) := by
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by ring
    have hInt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, s ^ N * (1 + s) ^ (1 / 4 : ℝ) := by
      refine intervalIntegral.integral_nonneg ht.1 fun s hs => ?_
      exact mul_nonneg (pow_nonneg hs.1 N) (Real.rpow_nonneg (by linarith [hs.1]) _)
    have hInt_le : ∫ s in (0 : ℝ)..t, s ^ N * (1 + s) ^ (1 / 4 : ℝ) ≤
        (1 + t) ^ (1 / 4 : ℝ) * (t ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
      have hmono : ∫ s in (0 : ℝ)..t, s ^ N * (1 + s) ^ (1 / 4 : ℝ) ≤
          ∫ s in (0 : ℝ)..t, (1 + t) ^ (1 / 4 : ℝ) * s ^ N := by
        refine intervalIntegral.integral_mono_on ht.1 hint_core
          (((continuous_pow N).const_mul _).intervalIntegrable 0 t) fun s hs => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
          (pow_nonneg hs.1 N)
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero N),
        sub_zero] at hmono
      simpa [Nat.cast_add, Nat.cast_one] using hmono
    have hpos54 : (0 : ℝ) < (1 + t) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos h1t _
    have hpos14 : (0 : ℝ) < (1 + t) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1t _
    have hdiff : PN N t - h t =
        ((1 + t) ^ (5 / 4 : ℝ) * fN N t - 1) / (t * (1 + t) ^ (5 / 4 : ℝ)) := by
      have hrneg : (1 + t) ^ (-(5 / 4 : ℝ)) = ((1 + t) ^ (5 / 4 : ℝ))⁻¹ :=
        Real.rpow_neg h1t.le (5 / 4 : ℝ)
      have hfsub := fN_sub_one N t
      simp only [h, if_neg ht_ne, hrneg]
      have hPN : PN N t = (fN N t - 1) / t := by
        rw [hfsub]
        field_simp [ht_ne]
      rw [hPN]
      field_simp [ht_ne, hpos54.ne']
      ring
    have hrpow : (1 + t) ^ (5 / 4 : ℝ) = (1 + t) ^ (1 / 4 : ℝ) * (1 + t) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add h1t, Real.rpow_one]
    rw [hdiff, hInt_eq, abs_div, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (N + 1)), abs_of_nonneg hInt_nn,
      abs_of_pos (mul_pos ht_pos hpos54)]
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc
      ((N + 1 : ℕ) : ℝ) * |c (N + 1)| * (∫ s in (0 : ℝ)..t, s ^ N * (1 + s) ^ (1 / 4 : ℝ)) /
          (t * (1 + t) ^ (5 / 4 : ℝ))
          ≤ ((N + 1 : ℕ) : ℝ) * |c (N + 1)| *
              ((1 + t) ^ (1 / 4 : ℝ) * (t ^ (N + 1) / ((N + 1 : ℕ) : ℝ))) /
              (t * (1 + t) ^ (5 / 4 : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos ht_pos hpos54).le
        exact mul_le_mul_of_nonneg_left hInt_le (mul_nonneg hN1_pos.le (abs_nonneg _))
      _ = |c (N + 1)| * t ^ N / (1 + t) := by
        rw [hrpow, pow_succ]
        field_simp [hN1_pos.ne', ht_ne, hpos14.ne', h1t.ne']
      _ ≤ |c (N + 1)| * t ^ N := by
        exact div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg ht.1 N)) (by linarith [ht.1])

private lemma tendsto_partial_sums_integral :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, OMA.S_mo_132269.term n) atTop
      (𝓝 ((Real.Gamma (1 / 4) / 4) * ∫ t in (0 : ℝ)..1, h t)) := by
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / (n : ℝ)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, h t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_abs_c_div
    intro N
    rw [← integral_PN N, Real.norm_eq_abs]
    have hPN_int : IntervalIntegrable (PN N) volume 0 1 := by
      unfold PN
      exact (continuous_finsetSum _ fun n _ =>
        (continuous_pow (n - 1)).const_mul (c n)).intervalIntegrable 0 1
    have hh_int : IntervalIntegrable h volume 0 1 :=
      continuousOn_h.intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub hPN_int hh_int]
    have hle1 : |∫ t in (0 : ℝ)..1, (PN N t - h t)| ≤ ∫ t in (0 : ℝ)..1, |PN N t - h t| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun t => PN N t - h t)
          (show (0 : ℝ) ≤ 1 by norm_num)
    have hle2 : ∫ t in (0 : ℝ)..1, |PN N t - h t| ≤
        ∫ t in (0 : ℝ)..1, |c (N + 1)| * t ^ N := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hPN_int.sub hh_int).abs)
        (((continuous_pow N).const_mul _).intervalIntegrable 0 1)
        fun t ht => abs_PN_sub_h_le N ht
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero N), sub_zero] at hle2
    simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hle1.trans hle2
  have hmul := hsum.const_mul (Real.Gamma (1 / 4) / 4)
  refine hmul.congr fun N => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => (term_eq_c (Finset.mem_Icc.mp hn).1).symm

private noncomputable def F (u : ℝ) : ℝ :=
  -1 / u + (1 / 2) * Real.log (u + 1) + (1 / 4) * Real.log (u ^ 2 + 1) - (1 / 2) * Real.arctan u

private noncomputable def g (t : ℝ) : ℝ := -4 * F ((1 + t) ^ ((1 : ℝ) / 4))

private lemma hasDerivAt_F {u : ℝ} (hu : 0 < u) :
    HasDerivAt F (1 / u ^ 2 + 1 / (2 * (u + 1)) + (u - 1) / (2 * (u ^ 2 + 1))) u := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hu1_ne : u + 1 ≠ 0 := by linarith
  have hu2_ne : u ^ 2 + 1 ≠ 0 := by positivity
  have d1 : HasDerivAt (fun x : ℝ => -1 / x) (1 / u ^ 2) u := by
    have h0 := ((hasDerivAt_inv hu_ne).const_mul (-1 : ℝ)).congr_deriv
      (show (-1 : ℝ) * -(u ^ 2)⁻¹ = 1 / u ^ 2 by field_simp [hu_ne])
    simpa [div_eq_mul_inv] using h0
  have d2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (x + 1)) (1 / (2 * (u + 1))) u := by
    have h0 := (((hasDerivAt_id u).add_const 1).log hu1_ne).const_mul (1 / 2 : ℝ)
    exact h0.congr_deriv (by simp only [id_eq]; field_simp [hu1_ne])
  have d3 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * Real.log (x ^ 2 + 1))
      (u / (2 * (u ^ 2 + 1))) u := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 1
    have h0 := (hsq.log hu2_ne).const_mul (1 / 4 : ℝ)
    exact h0.congr_deriv (by field_simp [hu2_ne]; ring)
  have d4 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.arctan x)
      (1 / (2 * (u ^ 2 + 1))) u := by
    have h0 := (Real.hasDerivAt_arctan u).const_mul (1 / 2 : ℝ)
    exact h0.congr_deriv (by field_simp [hu2_ne]; ring)
  have hall := ((d1.add d2).add d3).sub d4
  exact hall.congr_deriv (by field_simp [hu_ne, hu1_ne, hu2_ne]; ring)

private lemma hasDerivAt_g {t : ℝ} (ht : 0 < t) : HasDerivAt g (h t) t := by
  have h1t : 0 < 1 + t := by linarith
  let u : ℝ := (1 + t) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos h1t _
  have hu4 : u ^ 4 = 1 + t := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
    norm_num
  have hu3 : (1 + t) ^ (-(3 / 4 : ℝ)) = 1 / u ^ 3 := by
    have hmul : u ^ 3 * (1 + t) ^ (-(3 / 4 : ℝ)) = 1 := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le, ← Real.rpow_add h1t]
      norm_num
    rw [eq_div_iff (pow_pos hu_pos 3).ne']
    linarith
  have hu5 : (1 + t) ^ (-(5 / 4 : ℝ)) = 1 / u ^ 5 := by
    have hmul : u ^ 5 * (1 + t) ^ (-(5 / 4 : ℝ)) = 1 := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le, ← Real.rpow_add h1t]
      norm_num
    rw [eq_div_iff (pow_pos hu_pos 5).ne']
    linarith
  have hdu : HasDerivAt (fun x : ℝ => (1 + x) ^ ((1 : ℝ) / 4))
      ((1 / 4 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ))) t := by
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h0 := hadd.rpow_const (p := (1 : ℝ) / 4) (Or.inl h1t.ne')
    exact h0.congr_deriv (by rw [show (1 : ℝ) / 4 - 1 = -(3 / 4 : ℝ) by norm_num]; ring)
  have hcomp : HasDerivAt g
      ((-4 : ℝ) * ((1 / u ^ 2 + 1 / (2 * (u + 1)) + (u - 1) / (2 * (u ^ 2 + 1))) *
        ((1 / 4 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ))))) t :=
    ((hasDerivAt_F hu_pos).comp t hdu).const_mul (-4 : ℝ)
  refine hcomp.congr_deriv ?_
  simp only [h, if_neg ht.ne', hu5]
  rw [hu3]
  have hu1_ne : u + 1 ≠ 0 := by linarith
  have hu2_ne : u ^ 2 + 1 ≠ 0 := by positivity
  have ht_eq : t = u ^ 4 - 1 := by linarith
  rw [ht_eq]
  have hu4_ne : u ^ 4 - 1 ≠ 0 := by linarith
  field_simp [hu_pos.ne', hu1_ne, hu2_ne, hu4_ne]
  ring

private lemma integral_h_eq : ∫ t in (0 : ℝ)..1, h t = g 1 - g 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) ?_
    (fun t ht => hasDerivAt_g ht.1) (continuousOn_h.intervalIntegrable_of_Icc (by norm_num))
  intro t ht
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hu : 0 < (1 + t) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos h1t _
  have hcu : ContinuousAt (fun x : ℝ => (1 + x) ^ ((1 : ℝ) / 4)) t :=
    ((continuous_const.add continuous_id).continuousAt).rpow_const (Or.inl h1t.ne')
  have hcF : ContinuousAt F ((1 + t) ^ ((1 : ℝ) / 4)) := (hasDerivAt_F hu).continuousAt
  have hcomp : ContinuousAt (fun x : ℝ => F ((1 + x) ^ ((1 : ℝ) / 4))) t :=
    ContinuousAt.comp (g := F) (f := fun x : ℝ => (1 + x) ^ ((1 : ℝ) / 4)) hcF hcu
  exact (hcomp.const_mul (-4 : ℝ)).continuousWithinAt

private lemma alg_power_term (r : ℝ) (hr : 0 < r) (hr4 : r ^ 4 = 2) :
    16 / r = 8 * (8 : ℝ) ^ ((1 : ℝ) / 4) := by
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 4) = 2 / r := by
    have hpos1 : 0 ≤ (8 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
    have hpos2 : 0 ≤ 2 / r := by positivity
    have hpow : ((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (2 / r) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_pow, hr4]
      norm_num
    have hsq : ((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (2 / r) ^ 2 := by
      have hsub : (((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 - (2 / r) ^ 2) *
          (((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 + (2 / r) ^ 2) = 0 := by
        linear_combination hpow
      have hpos_sum : 0 < ((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 + (2 / r) ^ 2 := by positivity
      nlinarith
    nlinarith
  rw [h8]
  ring

private lemma alg_log_term (r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = Real.sqrt 2) (hr4 : r ^ 4 = 2) :
    8 * Real.log ((r + 1) / 2) + 4 * Real.log ((r ^ 2 + 1) / 2) =
      Real.log ((24 * Real.sqrt (69708 + 49291 * Real.sqrt 2) + 3168 * Real.sqrt 2 + 4481) / 4096) := by
  have h1 : 0 < (r + 1) / 2 := by linarith
  have h2 : 0 < (r ^ 2 + 1) / 2 := by positivity
  rw [show (8 : ℝ) * Real.log ((r + 1) / 2) = Real.log (((r + 1) / 2) ^ 8) by
        rw [Real.log_pow]; norm_num,
      show (4 : ℝ) * Real.log ((r ^ 2 + 1) / 2) = Real.log (((r ^ 2 + 1) / 2) ^ 4) by
        rw [Real.log_pow]; norm_num,
      ← Real.log_mul (pow_pos h1 8).ne' (pow_pos h2 4).ne']
  congr 1
  have hprod : (r + 1) ^ 8 * (r ^ 2 + 1) ^ 4 =
      4481 + 3168 * r ^ 2 + (3768 * r + 2664 * r ^ 3) := by
    linear_combination (r ^ 12 + 8 * r ^ 11 + 32 * r ^ 10 + 88 * r ^ 9 + 190 * r ^ 8 +
      344 * r ^ 7 + 544 * r ^ 6 + 776 * r ^ 5 + 1026 * r ^ 4 + 1288 * r ^ 3 +
      1568 * r ^ 2 + 1880 * r + 2240) * hr4
  have hodd : 3768 * r + 2664 * r ^ 3 = 24 * Real.sqrt (69708 + 49291 * Real.sqrt 2) := by
    have hnn : 0 ≤ 3768 * r + 2664 * r ^ 3 := by positivity
    have hrad_nn : 0 ≤ 69708 + 49291 * Real.sqrt 2 := by positivity
    have hsq : (3768 * r + 2664 * r ^ 3) ^ 2 =
        (24 * Real.sqrt (69708 + 49291 * Real.sqrt 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_nn, ← hr2]
      have h6 : r ^ 6 = 2 * r ^ 2 := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hr4]
      ring_nf
      rw [h6, hr4]
      ring
    nlinarith [Real.sqrt_nonneg (69708 + 49291 * Real.sqrt 2)]
  rw [div_pow, div_pow, ← mul_div_mul_comm, hprod, hodd, hr2]
  norm_num
  ring

private lemma alg_arctan_term (r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = Real.sqrt 2) (hr4 : r ^ 4 = 2) :
    8 * (Real.arctan r - Real.arctan 1) =
      Real.arctan (24 * Real.sqrt (49291 * Real.sqrt 2 - 13260) / 6913) := by
  have hr_gt1 : 1 < r := by nlinarith [sq_nonneg (r - 1), sq_nonneg (r ^ 2 - 1)]
  have hr2_lt : r ^ 2 < 3 / 2 := by nlinarith [sq_nonneg (r ^ 2)]
  have hr_lt : r < 5 / 4 := by nlinarith [sq_nonneg (r ^ 2)]
  let t1 : ℝ := (r - 1) / (r + 1)
  have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
  have ht1_lt : t1 < 1 / 5 := by
    dsimp [t1]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hstep1 : Real.arctan 1 + Real.arctan t1 = Real.arctan r := by
    rw [Real.arctan_add (by nlinarith : (1 : ℝ) * t1 < 1)]
    congr 1
    dsimp [t1]
    have hne : r + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  let t2 : ℝ := 2 * t1 / (1 - t1 ^ 2)
  have ht2_pos : 0 < t2 := div_pos (by linarith) (by nlinarith)
  have ht2_lt : t2 < 1 / 2 := by
    dsimp [t2]
    rw [div_lt_iff₀ (by nlinarith)]
    nlinarith
  have hstep2 : Real.arctan t1 + Real.arctan t1 = Real.arctan t2 := by
    rw [Real.arctan_add (by nlinarith : t1 * t1 < 1)]
    congr 1
    dsimp [t2]
    ring
  let t4 : ℝ := 2 * t2 / (1 - t2 ^ 2)
  have ht4_pos : 0 < t4 := div_pos (by linarith) (by nlinarith)
  have ht4_lt : t4 < 1 := by
    dsimp [t4]
    rw [div_lt_iff₀ (by nlinarith)]
    have ht1_lt2 : t1 < 1 / 8 := by
      dsimp [t1]
      rw [div_lt_iff₀ (by linarith)]
      have : r < 9 / 7 := by nlinarith [sq_nonneg (r ^ 2)]
      linarith
    have ht2_lt2 : t2 < 1 / 3 := by
      dsimp [t2]
      rw [div_lt_iff₀ (by nlinarith)]
      nlinarith
    nlinarith
  have hstep3 : Real.arctan t2 + Real.arctan t2 = Real.arctan t4 := by
    rw [Real.arctan_add (by nlinarith : t2 * t2 < 1)]
    congr 1
    dsimp [t4]
    ring
  let t8 : ℝ := 2 * t4 / (1 - t4 ^ 2)
  have hstep4 : Real.arctan t4 + Real.arctan t4 = Real.arctan t8 := by
    rw [Real.arctan_add (by nlinarith : t4 * t4 < 1)]
    congr 1
    dsimp [t8]
    ring
  have h8eq : 8 * (Real.arctan r - Real.arctan 1) = Real.arctan t8 := by
    linarith [hstep1, hstep2, hstep3, hstep4]
  rw [h8eq]
  congr 1
  have ht2_eq : t2 = (r ^ 2 - 1) / (2 * r) := by
    have h1 : r + 1 ≠ 0 := by linarith
    have h2 : 1 - t1 ^ 2 ≠ 0 := by nlinarith only [ht1_pos, ht1_lt]
    dsimp [t2]
    rw [div_eq_div_iff h2 (by positivity : (2 : ℝ) * r ≠ 0)]
    dsimp [t1]
    have hsq_ne : (r + 1) ^ 2 ≠ 0 := pow_ne_zero 2 h1
    apply mul_right_cancel₀ hsq_ne
    have hL : 2 * ((r - 1) / (r + 1)) * (2 * r) * (r + 1) ^ 2 = 4 * r * (r - 1) * (r + 1) := by
      have hc : (r - 1) / (r + 1) * (r + 1) = r - 1 := div_mul_cancel₀ _ h1
      linear_combination 4 * r * (r + 1) * hc
    have hR : (r ^ 2 - 1) * (1 - ((r - 1) / (r + 1)) ^ 2) * (r + 1) ^ 2 =
        (r ^ 2 - 1) * ((r + 1) ^ 2 - (r - 1) ^ 2) := by
      rw [mul_assoc]
      congr 1
      rw [div_pow, sub_mul, one_mul, div_mul_cancel₀ _ hsq_ne]
    rw [hL, hR]
    ring
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith only [hr_gt1]
  have ht4_eq : t4 = 4 * r * (r ^ 2 - 1) / (6 * r ^ 2 - 3) := by
    have hden1 : 6 * r ^ 2 - 3 ≠ 0 := by linarith [hr2_gt1]
    have hden2 : 1 - t2 ^ 2 ≠ 0 := by nlinarith only [ht2_pos, ht2_lt]
    dsimp [t4]
    rw [div_eq_div_iff hden2 hden1, ht2_eq]
    have h4r2 : (2 * r) ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ h4r2
    have hL : 2 * ((r ^ 2 - 1) / (2 * r)) * (6 * r ^ 2 - 3) * (2 * r) ^ 2 =
        2 * (r ^ 2 - 1) * (2 * r) * (6 * r ^ 2 - 3) := by
      have hc : (r ^ 2 - 1) / (2 * r) * (2 * r) = r ^ 2 - 1 := div_mul_cancel₀ _ (by positivity)
      linear_combination 2 * (6 * r ^ 2 - 3) * (2 * r) * hc
    have hR : 4 * r * (r ^ 2 - 1) * (1 - ((r ^ 2 - 1) / (2 * r)) ^ 2) * (2 * r) ^ 2 =
        4 * r * (r ^ 2 - 1) * ((2 * r) ^ 2 - (r ^ 2 - 1) ^ 2) := by
      rw [div_pow, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ h4r2]
    rw [hL, hR]
    linear_combination (4 * r ^ 3 - 4 * r) * hr4
  have ht8_eq : t8 = (120 * r - 72 * r ^ 3) / (145 - 84 * r ^ 2) := by
    have hden1 : 6 * r ^ 2 - 3 ≠ 0 := by linarith [hr2_gt1]
    have hden2 : 145 - 84 * r ^ 2 ≠ 0 := by linarith [hr2_lt]
    have hden3 : 1 - t4 ^ 2 ≠ 0 := by nlinarith only [ht4_pos, ht4_lt]
    dsimp [t8]
    rw [div_eq_div_iff hden3 hden2, ht4_eq]
    have hsq_ne : (6 * r ^ 2 - 3) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
    apply mul_right_cancel₀ hsq_ne
    have hL : 2 * (4 * r * (r ^ 2 - 1) / (6 * r ^ 2 - 3)) * (145 - 84 * r ^ 2) *
        (6 * r ^ 2 - 3) ^ 2 =
        8 * r * (r ^ 2 - 1) * (6 * r ^ 2 - 3) * (145 - 84 * r ^ 2) := by
      have hc : 4 * r * (r ^ 2 - 1) / (6 * r ^ 2 - 3) * (6 * r ^ 2 - 3) = 4 * r * (r ^ 2 - 1) :=
        div_mul_cancel₀ _ hden1
      linear_combination 2 * (145 - 84 * r ^ 2) * (6 * r ^ 2 - 3) * hc
    have hR : (120 * r - 72 * r ^ 3) *
        (1 - (4 * r * (r ^ 2 - 1) / (6 * r ^ 2 - 3)) ^ 2) * (6 * r ^ 2 - 3) ^ 2 =
        (120 * r - 72 * r ^ 3) * ((6 * r ^ 2 - 3) ^ 2 - (4 * r * (r ^ 2 - 1)) ^ 2) := by
      rw [mul_assoc]
      congr 1
      rw [div_pow, sub_mul, one_mul, div_mul_cancel₀ _ hsq_ne]
    rw [hL, hR]
    linear_combination (-1152 * r ^ 5 + 2784 * r ^ 3 - 1200 * r) * hr4
  rw [ht8_eq]
  clear ht8_eq ht4_eq ht2_eq h8eq hstep4 hstep3 ht4_lt ht4_pos hstep2 ht2_lt ht2_pos hstep1 ht1_lt ht1_pos t8 t4 t2 t1
  have hnum_pos : 0 < 120 * r - 72 * r ^ 3 := by
    nlinarith only [hr, hr2_lt]
  have hden_pos : 0 < 145 - 84 * r ^ 2 := by linarith [hr2_lt]
  have hrad_nn : 0 ≤ 49291 * Real.sqrt 2 - 13260 := by
    rw [← hr2]; linarith [hr2_gt1]
  have hsq : ((120 * r - 72 * r ^ 3) / (145 - 84 * r ^ 2)) ^ 2 =
      (24 * Real.sqrt (49291 * Real.sqrt 2 - 13260) / 6913) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hrad_nn, ← hr2]
    rw [div_eq_div_iff (pow_pos hden_pos 2).ne' (by norm_num)]
    have h6 : r ^ 6 = 2 * r ^ 2 := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hr4]
    ring_nf
    rw [h6, hr4]
    ring
  have hlhs_nn : 0 ≤ (120 * r - 72 * r ^ 3) / (145 - 84 * r ^ 2) :=
    div_nonneg hnum_pos.le hden_pos.le
  have hrhs_nn : 0 ≤ 24 * Real.sqrt (49291 * Real.sqrt 2 - 13260) / 6913 := by positivity
  nlinarith only [hsq, hlhs_nn, hrhs_nn]

private lemma eval_closedForm :
    (Real.Gamma (1 / 4) / 4) * (g 1 - g 0) = OMA.S_mo_132269.closedForm := by
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr4 : r ^ 4 = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr2 : r ^ 2 = Real.sqrt 2 := by
    have hsq : (r ^ 2) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      linear_combination hr4
    nlinarith [sq_nonneg r, Real.sqrt_nonneg 2]
  have hg1 : g 1 = -4 * F r := by
    unfold g
    norm_num [r]
  have hg0 : g 0 = -4 * F 1 := by
    unfold g
    norm_num
  have hF_diff : 4 * (g 1 - g 0) =
      16 / r - 16 - (8 * Real.log ((r + 1) / 2) + 4 * Real.log ((r ^ 2 + 1) / 2)) +
        8 * (Real.arctan r - Real.arctan 1) := by
    rw [hg1, hg0]
    unfold F
    have hlog1 : Real.log ((r + 1) / 2) = Real.log (r + 1) - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have hlog2 : Real.log ((r ^ 2 + 1) / 2) = Real.log (r ^ 2 + 1) - Real.log 2 :=
      Real.log_div (by positivity) (by norm_num)
    rw [hlog1, hlog2]
    norm_num
    ring
  rw [alg_power_term r hr_pos hr4, alg_log_term r hr_pos hr2 hr4,
    alg_arctan_term r hr_pos hr2 hr4] at hF_diff
  unfold OMA.S_mo_132269.closedForm
  calc
    (Real.Gamma (1 / 4) / 4) * (g 1 - g 0)
        = (Real.Gamma (1 / 4) / 16) * (4 * (g 1 - g 0)) := by ring
    _ = _ := by rw [hF_diff]

theorem OMA.solution : type_of% @OMA.S_mo_132269.main := by
  have hlim := tendsto_partial_sums_integral
  rw [integral_h_eq, eval_closedForm] at hlim
  exact hlim

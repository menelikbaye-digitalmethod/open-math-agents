import OMAStatements.S_mo_446329

open MeasureTheory Set Filter Topology OMA.S_mo_446329

namespace OMA.P_mo_446329

/-- A density integrable on `(0, ∞)` is interval integrable between nonnegative endpoints. -/
lemma intInt (f : ℝ → ℝ) (hfi : IntegrableOn f (Ioi 0)) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    IntervalIntegrable f volume a c :=
  ⟨hfi.mono_set (fun _ ht => lt_of_le_of_lt ha ht.1),
   hfi.mono_set (fun _ ht => lt_of_le_of_lt hc ht.1)⟩

/-- Lower bound for the weighted mass on a slab. -/
lemma piece (b : ℝ) (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfi : IntegrableOn f (Ioi 0)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (u + b) * ((∫ t in (0:ℝ)..v, f t) - ∫ t in (0:ℝ)..u, f t) ≤ ∫ t in u..v, (t + b) * f t := by
  have hiu : IntervalIntegrable f volume 0 u := intInt f hfi le_rfl hu
  have hiv : IntervalIntegrable f volume 0 v := intInt f hfi le_rfl (hu.trans huv)
  have hiuv : IntervalIntegrable f volume u v := intInt f hfi hu (hu.trans huv)
  rw [intervalIntegral.integral_interval_sub_left hiv hiu, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on huv (hiuv.const_mul (u + b))
    (hiuv.continuousOn_mul (by fun_prop)) ?_
  intro t ht
  have h0 : 0 ≤ f t := hf0 t (hu.trans ht.1)
  have h1 : u ≤ t := ht.1
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

/-- Riemann-Stieltjes type lower bound on the grid `h, 2h, ..., m h`. -/
lemma grid (b : ℝ) (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfi : IntegrableOn f (Ioi 0)) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ((m : ℝ) * h + b) * (∫ t in (0:ℝ)..((m : ℝ) * h), f t)
      - h * ∑ i ∈ Finset.range m, (∫ t in (0:ℝ)..(((i : ℝ) + 1) * h), f t)
      ≤ ∫ t in (0:ℝ)..((m : ℝ) * h), (t + b) * f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0:ℝ) ≤ (m : ℝ) * h := by positivity
    have hle : (m : ℝ) * h ≤ ((m : ℝ) + 1) * h := by nlinarith
    have hp := piece b f hf0 hfi hm hle
    have hsplit : (∫ t in (0:ℝ)..((m : ℝ) * h), (t + b) * f t)
        + (∫ t in ((m : ℝ) * h)..(((m : ℝ) + 1) * h), (t + b) * f t)
        = ∫ t in (0:ℝ)..(((m : ℝ) + 1) * h), (t + b) * f t := by
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (intInt f hfi le_rfl hm).continuousOn_mul (by fun_prop)
      · exact (intInt f hfi hm (hm.trans hle)).continuousOn_mul (by fun_prop)
    push_cast
    rw [Finset.sum_range_succ]
    linarith [ih, hp, hsplit]

lemma sum_id_succ (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Every feasible pair has `C ≥ 1 + √2 / 2`. -/
lemma lower_bound (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) (C : ℝ) (hF : Feasible b f C) :
    1 + Real.sqrt 2 / 2 ≤ C := by
  obtain ⟨hf0, hint, h1, h2⟩ := hF
  have hfi : IntegrableOn f (Ioi 0) := by
    by_contra hn
    have h0 := integral_undef hn
    rw [h0] at hint
    norm_num at hint
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 1 < Real.sqrt 2 :=
    lt_of_not_ge (fun h : 1 ≥ Real.sqrt 2 => by nlinarith [Real.sqrt_nonneg 2, hs2sq])
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.sqrt 2 * b := ⟨_, rfl⟩
  have hLb : b < L := by rw [hL]; nlinarith [mul_pos (sub_pos.2 hs2) hb]
  have hLpos : 0 < L := hb.trans hLb
  have hL2 : L ^ 2 = 2 * b ^ 2 := by rw [hL, mul_pow, hs2sq]
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (C - 1) / b := ⟨_, rfl⟩
  have hkb : k * b = C - 1 := by rw [hk]; field_simp
  have hFk : ∀ x : ℝ, 0 < x → (∫ t in (0:ℝ)..x, f t) ≤ k * x := by
    intro x hx
    have h := h1 x hx
    have h' : b / x * (∫ t in (0:ℝ)..x, f t) ≤ C - 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hx] at h'
    have e : (C - 1) * x = b * (k * x) := by rw [← hkb]; ring
    have h'' : b * (∫ t in (0:ℝ)..x, f t) ≤ b * (k * x) := by linarith
    exact le_of_mul_le_mul_left h'' hb
  have key : ∀ (n : ℕ) (X : ℝ), L ≤ X →
      (L + b) * (∫ t in (0:ℝ)..X, f t) ≤ b * C + (C - 1) * b * (1 + 1 / ((n : ℝ) + 1)) := by
    intro n X hX
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hh0 : 0 < h := by rw [hh]; exact div_pos hLpos hN
    have hNh : (((n + 1 : ℕ) : ℝ)) * h = L := by rw [hh]; push_cast; field_simp
    have hg := grid b f hf0 hfi hh0 (n + 1)
    rw [hNh] at hg
    have hpX := piece b f hf0 hfi hLpos.le hX
    have hsplit : (∫ t in (0:ℝ)..L, (t + b) * f t) + (∫ t in L..X, (t + b) * f t)
        = ∫ t in (0:ℝ)..X, (t + b) * f t := by
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (intInt f hfi le_rfl hLpos.le).continuousOn_mul (by fun_prop)
      · exact (intInt f hfi hLpos.le (hLpos.le.trans hX)).continuousOn_mul (by fun_prop)
    have hXpos : 0 < X := hLpos.trans_le hX
    have hX2 := h2 X (hLb.trans_le hX)
    have htail : 0 ≤ X * ∫ t in Ioi X, f t :=
      mul_nonneg hXpos.le
        (setIntegral_nonneg measurableSet_Ioi (fun t ht => hf0 t (hXpos.trans ht).le))
    have hbound : (∫ t in (0:ℝ)..X, (t + b) * f t) ≤ b * C := by
      have e : b * (1 / b * ((∫ t in (0:ℝ)..X, (t + b) * f t) + X * ∫ t in Ioi X, f t))
          = (∫ t in (0:ℝ)..X, (t + b) * f t) + X * ∫ t in Ioi X, f t := by
        rw [← mul_assoc, mul_one_div_cancel hb.ne', one_mul]
      have := mul_le_mul_of_nonneg_left hX2 hb.le
      rw [e] at this
      linarith
    have hsum : h * ∑ i ∈ Finset.range (n + 1), (∫ t in (0:ℝ)..(((i : ℝ) + 1) * h), f t)
        ≤ h * ∑ i ∈ Finset.range (n + 1), (k * (((i : ℝ) + 1) * h)) := by
      refine mul_le_mul_of_nonneg_left ?_ hh0.le
      apply Finset.sum_le_sum
      intro i _
      exact hFk _ (by positivity)
    have hgauss := sum_id_succ (n + 1)
    have hrew : ∑ i ∈ Finset.range (n + 1), (k * (((i : ℝ) + 1) * h))
        = k * h * ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hrew, hgauss] at hsum
    push_cast at hsum
    have hh2 : h ^ 2 = 2 * b ^ 2 / ((n : ℝ) + 1) ^ 2 := by rw [hh, div_pow, hL2]
    have hcalc : h * (k * h * (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) / 2))
        = (C - 1) * b * (1 + 1 / ((n : ℝ) + 1)) := by
      rw [← hkb]
      have e : h * (k * h * (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) / 2))
          = k * h ^ 2 * (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) / 2) := by ring
      rw [e, hh2]
      field_simp
    linarith [hg, hpX, hsplit, hbound, hsum, hcalc]
  have hlim : Tendsto (fun X : ℝ => ∫ t in (0:ℝ)..X, f t) atTop (𝓝 1) := by
    have := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hfi tendsto_id
    rwa [hint] at this
  have key2 : ∀ n : ℕ, L + b ≤ b * C + (C - 1) * b * (1 + 1 / ((n : ℝ) + 1)) := by
    intro n
    have h3 : Tendsto (fun X : ℝ => (L + b) * ∫ t in (0:ℝ)..X, f t) atTop (𝓝 ((L + b) * 1)) :=
      hlim.const_mul (L + b)
    have h4 := le_of_tendsto h3 (eventually_atTop.2 ⟨L, fun X hX => key n X hX⟩)
    linarith
  have hseq : Tendsto (fun n : ℕ => b * C + (C - 1) * b * (1 + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (b * C + (C - 1) * b * (1 + 0))) :=
    (((tendsto_const_nhds (x := (1:ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((C - 1) * b)).const_add (b * C)
  have hfin := ge_of_tendsto' hseq key2
  have hmul : 0 ≤ b * (C - (1 + Real.sqrt 2 / 2)) := by nlinarith [hfin, hL]
  refine not_lt.mp (fun hlt => ?_)
  have := mul_pos hb (sub_pos.2 hlt)
  linarith

/-- Integral of `φ * optDensity` over a set, as an integral over the support. -/
lemma opt_set_integral (b : ℝ) (A : Set ℝ) (φ : ℝ → ℝ) :
    ∫ t in A, φ t * optDensity b t
      = ∫ t in A ∩ Set.Icc 0 (Real.sqrt 2 * b), φ t * (1 / (Real.sqrt 2 * b)) := by
  have h : (fun t => φ t * optDensity b t)
      = Set.indicator (Set.Icc 0 (Real.sqrt 2 * b)) (fun t => φ t * (1 / (Real.sqrt 2 * b))) := by
    ext t
    by_cases ht : t ∈ Set.Icc 0 (Real.sqrt 2 * b)
    · simp [optDensity, ht]
    · simp [optDensity, ht]
  rw [h, setIntegral_indicator measurableSet_Icc]

lemma opt_int1 (b : ℝ) (A : Set ℝ) :
    ∫ t in A, optDensity b t
      = ∫ _ in A ∩ Set.Icc 0 (Real.sqrt 2 * b), (1 / (Real.sqrt 2 * b)) := by
  have := opt_set_integral b A (fun _ => 1)
  simpa using this

lemma opt_total (b : ℝ) (hb : 0 < b) : ∫ t in Set.Ioi (0:ℝ), optDensity b t = 1 := by
  have hL : 0 < Real.sqrt 2 * b := by positivity
  rw [opt_int1]
  have hset : Set.Ioi (0:ℝ) ∩ Set.Icc 0 (Real.sqrt 2 * b) = Set.Ioc 0 (Real.sqrt 2 * b) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, _, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h1.le, h2⟩
  rw [hset, setIntegral_const, Real.volume_real_Ioc_of_le hL.le, smul_eq_mul, sub_zero,
    mul_one_div_cancel hL.ne']

lemma opt_cdf (b : ℝ) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0:ℝ)..x, optDensity b t
      = min x (Real.sqrt 2 * b) * (1 / (Real.sqrt 2 * b)) := by
  have hL : 0 < Real.sqrt 2 * b := by positivity
  rw [intervalIntegral.integral_of_le hx.le, opt_int1]
  have hset : Set.Ioc (0:ℝ) x ∩ Set.Icc 0 (Real.sqrt 2 * b)
      = Set.Ioc 0 (min x (Real.sqrt 2 * b)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h1.le, h3⟩
  rw [hset, setIntegral_const, Real.volume_real_Ioc_of_le (le_min hx.le hL.le), smul_eq_mul,
    sub_zero]

lemma opt_lin (b : ℝ) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0:ℝ)..x, (t + b) * optDensity b t
      = (min x (Real.sqrt 2 * b) ^ 2 / 2 + b * min x (Real.sqrt 2 * b))
        * (1 / (Real.sqrt 2 * b)) := by
  have hL : 0 < Real.sqrt 2 * b := by positivity
  rw [intervalIntegral.integral_of_le hx.le, opt_set_integral]
  have hset : Set.Ioc (0:ℝ) x ∩ Set.Icc 0 (Real.sqrt 2 * b)
      = Set.Ioc 0 (min x (Real.sqrt 2 * b)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h1.le, h3⟩
  rw [hset, ← intervalIntegral.integral_of_le (le_min hx.le hL.le),
    intervalIntegral.integral_mul_const]
  have hm : ∀ m : ℝ, ∫ t in (0:ℝ)..m, (t + b) = m ^ 2 / 2 + b * m := by
    intro m
    rw [intervalIntegral.integral_add (f := fun t : ℝ => t) (g := fun _ : ℝ => b)
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    simp [integral_id]
    ring
  rw [hm]

lemma opt_tail (b : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, optDensity b t
      = max (Real.sqrt 2 * b - x) 0 * (1 / (Real.sqrt 2 * b)) := by
  rw [opt_int1]
  have hset : Set.Ioi x ∩ Set.Icc 0 (Real.sqrt 2 * b) = Set.Ioc x (Real.sqrt 2 * b) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, _, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hx.trans h1).le, h2⟩
  rw [hset, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]

/-- The uniform density on `[0, √2 b]` is feasible with `C = 1 + √2 / 2`. -/
lemma witness (b : ℝ) (hb : 0 < b) : Feasible b (optDensity b) (1 + Real.sqrt 2 / 2) := by
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL : 0 < Real.sqrt 2 * b := by positivity
  have hLb : (Real.sqrt 2 * b) ^ 2 = 2 * b ^ 2 := by rw [mul_pow, hs2sq]
  have hT : Real.sqrt 2 / 2 = (Real.sqrt 2 * b) / (2 * b) := by field_simp
  unfold Feasible
  refine ⟨?_, opt_total b hb, ?_, ?_⟩
  · intro t _
    unfold optDensity
    exact Set.indicator_nonneg (fun _ _ => by positivity) t
  · intro x hx
    rw [opt_cdf b hb hx, hT]
    generalize Real.sqrt 2 * b = L at *
    have hbL : b / L = L / (2 * b) := by
      rw [div_eq_div_iff hL.ne' (by positivity)]
      nlinarith [hLb]
    have hc : (1 / L) * L = 1 := by field_simp
    rcases le_total x L with hxL | hLx
    · rw [min_eq_left hxL]
      have : b / x * (x * (1 / L)) = b / L := by field_simp
      rw [this, hbL]
    · rw [min_eq_right hLx]
      have : b / x * (L * (1 / L)) = b / x := by field_simp
      rw [this]
      have : b / x ≤ b / L := div_le_div_of_nonneg_left hb.le hL hLx
      linarith [hbL]
  · intro x hx
    have hx0 : 0 < x := hb.trans hx
    rw [opt_lin b hb hx0, opt_tail b hx0, hT]
    generalize Real.sqrt 2 * b = L at *
    have hc0 : 0 < 1 / L := by positivity
    have hc : (1 / L) * L = 1 := by field_simp
    have hfinal : 1 / b * (b + L / 2) = 1 + L / (2 * b) := by field_simp
    rcases le_total x L with hxL | hLx
    · rw [min_eq_left hxL, max_eq_left (by linarith)]
      have hP : x * L - x ^ 2 / 2 + b * x ≤ (b + L / 2) * L := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxL) (by linarith : (0:ℝ) ≤ L - x + 2 * b), hLb]
      have key : (x ^ 2 / 2 + b * x) * (1 / L) + x * ((L - x) * (1 / L)) ≤ b + L / 2 := by
        calc (x ^ 2 / 2 + b * x) * (1 / L) + x * ((L - x) * (1 / L))
            = (1 / L) * (x * L - x ^ 2 / 2 + b * x) := by ring
          _ ≤ (1 / L) * ((b + L / 2) * L) := mul_le_mul_of_nonneg_left hP hc0.le
          _ = b + L / 2 := by linear_combination (b + L / 2) * hc
      calc 1 / b * ((x ^ 2 / 2 + b * x) * (1 / L) + x * ((L - x) * (1 / L)))
          ≤ 1 / b * (b + L / 2) := mul_le_mul_of_nonneg_left key (by positivity)
        _ = 1 + L / (2 * b) := hfinal
    · rw [min_eq_right hLx, max_eq_right (by linarith)]
      have key : (L ^ 2 / 2 + b * L) * (1 / L) + x * (0 * (1 / L)) = b + L / 2 := by
        linear_combination (L / 2 + b) * hc
      rw [key, hfinal]

/-- Control for the reading of the first constraint at `x = 0`: with Lean's convention
`b / 0 = 0` it would read `1 ≤ C`, which already follows from the constraints at `x > 0`, so
imposing it as well does not change the feasible set. -/
lemma controls_x0 (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) (C : ℝ) (hF : Feasible b f C) :
    1 + b / 0 * (∫ t in (0 : ℝ)..0, f t) ≤ C := by
  obtain ⟨hf0, _, h1, _⟩ := hF
  have h := h1 1 one_pos
  rw [div_one] at h
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t ht => hf0 t ht.1)
  have := mul_nonneg hb.le hnn
  simp
  linarith

end OMA.P_mo_446329

theorem OMA.solution : type_of% @OMA.S_mo_446329.main := by
  intro b hb
  exact ⟨⟨⟨OMA.S_mo_446329.optDensity b, OMA.P_mo_446329.witness b hb⟩,
    fun C hC => by
      obtain ⟨f, hf⟩ := hC
      exact OMA.P_mo_446329.lower_bound b hb f C hf⟩, OMA.P_mo_446329.witness b hb⟩

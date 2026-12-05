import OMAStatements.S_mo_503927
import Mathlib

open Filter Set

private noncomputable def bb (C : ℝ) (k m : ℕ) : ℝ := (2 * C * ((m : ℝ) + k)) ^ k / (k.factorial : ℝ)

private noncomputable def SS (e : ℕ → ℝ) (C δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, m => e m + C * m * δ * (SS e C δ k (m + 1) + SS e C δ k m)

private theorem bb_nonneg (C : ℝ) (hC : 0 < C) (k m : ℕ) : 0 ≤ bb C k m := by
  unfold bb; positivity

private theorem bb_step (C : ℝ) (hC : 0 < C) (k m : ℕ) :
    C * m * (bb C k (m + 1) + bb C k m) / (k + 1) ≤ bb C (k + 1) m := by
  have hmono : bb C k m ≤ bb C k (m + 1) := by
    unfold bb
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast; nlinarith
  have hf : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk : (0 : ℝ) < k.factorial := by positivity
  calc C * m * (bb C k (m + 1) + bb C k m) / (k + 1)
      ≤ C * m * (2 * bb C k (m + 1)) / (k + 1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = (2 * C * m) * (2 * C * ((m : ℝ) + 1 + k)) ^ k / ((k + 1).factorial : ℝ) := by
        unfold bb; rw [hf]; push_cast; field_simp
    _ ≤ (2 * C * ((m : ℝ) + 1 + k)) * (2 * C * ((m : ℝ) + 1 + k)) ^ k
          / ((k + 1).factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
    _ = bb C (k + 1) m := by
        unfold bb; rw [pow_succ]; push_cast; ring_nf

private theorem block (C T δ s t : ℝ) (N : ℕ) (g : ℕ → ℝ → ℝ) (e : ℕ → ℝ)
    (hC : 0 < C) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (htδ : t ≤ s + δ)
    (hcont : ∀ m, 1 ≤ m → m ≤ N → ContinuousOn (g m) (Icc 0 T))
    (hbd : ∀ m, 1 ≤ m → m ≤ N → ∀ u ∈ Icc (0 : ℝ) T, g m u ∈ Icc (0 : ℝ) 2)
    (he0 : ∀ m, 1 ≤ m → m < N → 0 ≤ e m)
    (hstep : ∀ m, 1 ≤ m → m < N → ∀ u ∈ Icc s t,
      g m u ≤ e m + C * m * ∫ v in s..u, (g (m + 1) v + g m v)) :
    ∀ k m, 1 ≤ m → m + k ≤ N →
      0 ≤ SS e C δ k m ∧ ∀ u ∈ Icc s t, g m u ≤ SS e C δ k m + 2 * bb C k m * (u - s) ^ k := by
  have hδ : 0 ≤ δ := by linarith
  intro k
  induction k with
  | zero =>
    intro m hm hmN
    refine ⟨le_rfl, fun u hu => ?_⟩
    have := (hbd m hm (by omega) u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2
    simp [SS, bb]
    linarith
  | succ k ih =>
    intro m hm hmN
    obtain ⟨hS1, hb1⟩ := ih (m + 1) (by omega) (by omega)
    obtain ⟨hS0, hb0⟩ := ih m hm (by omega)
    have he := he0 m hm (by omega)
    refine ⟨?_, fun u hu => ?_⟩
    · simp only [SS]; positivity
    have hsu : s ≤ u := hu.1
    have hII : ∀ j, 1 ≤ j → j ≤ N → IntervalIntegrable (g j) MeasureTheory.volume s u := by
      intro j hj hjN
      refine ContinuousOn.intervalIntegrable ((hcont j hj hjN).mono ?_)
      rw [uIcc_of_le hsu]
      exact Icc_subset_Icc hs (by linarith [hu.2])
    have hint : ∫ v in s..u, (g (m + 1) v + g m v)
        ≤ ∫ v in s..u, ((SS e C δ k (m + 1) + SS e C δ k m)
          + (2 * (bb C k (m + 1) + bb C k m)) * (v - s) ^ k) := by
      apply intervalIntegral.integral_mono_on hsu
      · exact (hII (m + 1) (by omega) (by omega)).add (hII m hm (by omega))
      · exact (intervalIntegrable_const).add
          ((continuous_const.mul ((continuous_id.sub continuous_const).pow k)).intervalIntegrable _ _)
      · intro v hv
        have h1 := hb1 v ⟨hv.1, hv.2.trans hu.2⟩
        have h0 := hb0 v ⟨hv.1, hv.2.trans hu.2⟩
        linarith
    have hcalc : ∫ v in s..u, ((SS e C δ k (m + 1) + SS e C δ k m)
          + (2 * (bb C k (m + 1) + bb C k m)) * (v - s) ^ k)
        = (SS e C δ k (m + 1) + SS e C δ k m) * (u - s)
          + (2 * (bb C k (m + 1) + bb C k m)) * ((u - s) ^ (k + 1) / (k + 1)) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x => x ^ k), integral_pow]
      simp only [smul_eq_mul, sub_self]
      rw [zero_pow (Nat.succ_ne_zero k)]
      ring
    have hstep' := hstep m hm (by omega) u hu
    rw [hcalc] at hint
    have hus : u - s ≤ δ := by linarith [hu.2]
    have hus0 : 0 ≤ u - s := by linarith
    have hA : 0 ≤ SS e C δ k (m + 1) + SS e C δ k m := by linarith
    have hbst := bb_step C hC k m
    have hpow : 0 ≤ (u - s) ^ (k + 1) := pow_nonneg hus0 _
    have hCm : 0 ≤ C * m := by positivity
    have e1 : C * m * ((SS e C δ k (m + 1) + SS e C δ k m) * (u - s))
        ≤ C * m * δ * (SS e C δ k (m + 1) + SS e C δ k m) := by
      have := mul_le_mul_of_nonneg_left hus (mul_nonneg hCm hA)
      nlinarith
    have e2 : C * m * ((2 * (bb C k (m + 1) + bb C k m)) * ((u - s) ^ (k + 1) / (k + 1)))
        ≤ 2 * bb C (k + 1) m * (u - s) ^ (k + 1) := by
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have : C * m * ((2 * (bb C k (m + 1) + bb C k m)) * ((u - s) ^ (k + 1) / (k + 1)))
          = 2 * (C * m * (bb C k (m + 1) + bb C k m) / (k + 1)) * (u - s) ^ (k + 1) := by
        field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right hbst hpow
      nlinarith
    have : g m u ≤ e m + C * m * ((SS e C δ k (m + 1) + SS e C δ k m) * (u - s)
          + (2 * (bb C k (m + 1) + bb C k m)) * ((u - s) ^ (k + 1) / (k + 1))) :=
      hstep'.trans (by have := mul_le_mul_of_nonneg_left hint hCm; linarith)
    simp only [SS]
    nlinarith

private theorem SS_lim (C δ : ℝ) (e : ℕ → ℕ → ℝ)
    (he : ∀ m, 1 ≤ m → Tendsto (fun N => e N m) atTop (nhds 0)) :
    ∀ k m, 1 ≤ m → Tendsto (fun N => SS (e N) C δ k m) atTop (nhds 0) := by
  intro k
  induction k with
  | zero => intro m _; simp [SS]
  | succ k ih =>
    intro m hm
    have := (he m hm).add (((ih (m + 1) (by omega)).add (ih m hm)).const_mul (C * m * δ))
    simpa [SS] using this

private theorem bb_lim (C : ℝ) (hC : 0 < C) (n : ℕ) :
    Tendsto (fun k => 2 * bb C k n * (1 / (8 * C)) ^ k) atTop (nhds 0) := by
  have hq0 : 0 ≤ Real.exp (1 / 2) / 2 := by positivity
  have hq1 : Real.exp (1 / 2) / 2 < 1 := by
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hg := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
    (2 * Real.exp ((n : ℝ) / 2)))
  rw [mul_zero] at hg
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hg
  · have := bb_nonneg C hC k n; positivity
  · have hx : 0 ≤ ((n : ℝ) + k) / 2 := by positivity
    have hexp := Real.pow_div_factorial_le_exp _ hx k
    have hfac : (0 : ℝ) < k.factorial := by positivity
    have e1 : bb C k n * (1 / (8 * C)) ^ k = (1 / 2) ^ k * ((((n : ℝ) + k) / 2) ^ k / k.factorial) := by
      have hid : 2 * C * ((n : ℝ) + k) * (1 / (8 * C)) = (1 / 2) * (((n : ℝ) + k) / 2) := by
        field_simp; ring
      unfold bb
      rw [div_mul_eq_mul_div, ← mul_pow, hid, mul_pow, mul_div_assoc]
    have e2 : Real.exp (((n : ℝ) + k) / 2) = Real.exp ((n : ℝ) / 2) * Real.exp (1 / 2) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [mul_assoc, e1]
    rw [div_pow (Real.exp (1 / 2)) 2 k]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have : (1 / 2 : ℝ) ^ k * ((((n : ℝ) + k) / 2) ^ k / k.factorial)
        ≤ (1 / 2) ^ k * (Real.exp ((n : ℝ) / 2) * Real.exp (1 / 2) ^ k) := by
      rw [← e2]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    calc 2 * ((1 / 2 : ℝ) ^ k * ((((n : ℝ) + k) / 2) ^ k / k.factorial))
        ≤ 2 * ((1 / 2) ^ k * (Real.exp ((n : ℝ) / 2) * Real.exp (1 / 2) ^ k)) := by linarith
      _ = 2 * Real.exp ((n : ℝ) / 2) * (Real.exp (1 / 2) ^ k / 2 ^ k) := by
        rw [one_div_pow]; ring

theorem OMA.solution : type_of% @OMA.S_mo_503927.main := by
  intro C T f hC hcont hbd h0 hineq
  set δ : ℝ := 1 / (8 * C) with hδdef
  have hδ : 0 < δ := by positivity
  have P : ∀ m : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc (0 : ℝ) T, t ≤ m * δ →
      Tendsto (fun N => f N n t) atTop (nhds 0) := by
    intro m
    induction m with
    | zero =>
      intro n hn t ht htm
      have ht0 : t = 0 := by simp at htm; linarith [ht.1]
      subst ht0
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with N hN
      exact (h0 N n hn hN).symm
    | succ m ih =>
      intro n hn t ht htm
      set s : ℝ := m * δ with hsdef
      by_cases hts : t ≤ s
      · exact ih n hn t ht hts
      push Not at hts
      have hs0 : 0 ≤ s := by positivity
      have hT0 : 0 ≤ T := ht.1.trans ht.2
      have htδ : t ≤ s + δ := by push_cast at htm; linarith
      obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ → ℝ, ∀ N m', e N m' =
          C * m' * (∫ v in (0 : ℝ)..s, (f N (m' + 1) v + f N m' v))
            + C * (m' : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - m') * T := ⟨_, fun _ _ => rfl⟩
      have hII : ∀ N j, 1 ≤ j → j ≤ N → ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
          IntervalIntegrable (f N j) MeasureTheory.volume a b := by
        intro N j hj hjN a b ha hab hb
        refine ContinuousOn.intervalIntegrable ((hcont N j hj hjN).mono ?_)
        rw [uIcc_of_le hab]
        exact Icc_subset_Icc ha hb
      have he0 : ∀ N m', 1 ≤ m' → m' < N → 0 ≤ e N m' := by
        intro N m' hm' hmN
        rw [he]
        have hI : 0 ≤ ∫ v in (0 : ℝ)..s, (f N (m' + 1) v + f N m' v) := by
          apply intervalIntegral.integral_nonneg hs0
          intro v hv
          have hvT : v ∈ Icc (0 : ℝ) T := ⟨hv.1, hv.2.trans (by linarith [ht.2])⟩
          linarith [(hbd N (m' + 1) (by omega) (by omega) v hvT).1, (hbd N m' hm' hmN.le v hvT).1]
        have : 0 ≤ C * (m' : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - m') := by positivity
        positivity
      have hstep : ∀ N m', 1 ≤ m' → m' < N → ∀ u ∈ Icc s t,
          f N m' u ≤ e N m' + C * m' * ∫ v in s..u, (f N (m' + 1) v + f N m' v) := by
        intro N m' hm' hmN u hu
        have huT : u ∈ Icc (0 : ℝ) T := ⟨hs0.trans hu.1, hu.2.trans ht.2⟩
        have h1 := hineq N m' hm' hmN u huT
        have hsplit : ∫ v in (0 : ℝ)..u, (f N (m' + 1) v + f N m' v)
            = (∫ v in (0 : ℝ)..s, (f N (m' + 1) v + f N m' v))
              + ∫ v in s..u, (f N (m' + 1) v + f N m' v) := by
          rw [intervalIntegral.integral_add_adjacent_intervals]
          · exact (hII N (m' + 1) (by omega) (by omega) 0 s le_rfl hs0 (by linarith [ht.2])).add
              (hII N m' hm' hmN.le 0 s le_rfl hs0 (by linarith [ht.2]))
          · exact (hII N (m' + 1) (by omega) (by omega) s u hs0 hu.1 huT.2).add
              (hII N m' hm' hmN.le s u hs0 hu.1 huT.2)
        have hc : 0 ≤ C * (m' : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - m') := by positivity
        have h2 : C * (m' : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - m') * u
            ≤ C * (m' : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - m') * T :=
          mul_le_mul_of_nonneg_left huT.2 hc
        rw [hsplit] at h1
        rw [he]
        nlinarith
      have he_lim : ∀ m', 1 ≤ m' → Tendsto (fun N => e N m') atTop (nhds 0) := by
        intro m' hm'
        have hI : Tendsto (fun N => ∫ v in (0 : ℝ)..s, (f N (m' + 1) v + f N m' v))
            atTop (nhds 0) := by
          have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
            (μ := MeasureTheory.volume) (a := 0) (b := s) (l := atTop)
            (F := fun N v => f N (m' + 1) v + f N m' v) (f := fun _ => (0 : ℝ))
            (fun _ => (4 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
          · simpa using this
          · filter_upwards [eventually_ge_atTop (m' + 1)] with N hN
            refine ContinuousOn.aestronglyMeasurable (((hcont N (m' + 1) (by omega) hN).add
              (hcont N m' hm' (by omega))).mono ?_) measurableSet_uIoc
            rw [uIoc_of_le hs0]
            exact fun v hv => ⟨hv.1.le, hv.2.trans (by linarith [ht.2])⟩
          · filter_upwards [eventually_ge_atTop (m' + 1)] with N hN
            refine MeasureTheory.ae_of_all _ (fun v hv => ?_)
            rw [uIoc_of_le hs0] at hv
            have hvT : v ∈ Icc (0 : ℝ) T := ⟨hv.1.le, hv.2.trans (by linarith [ht.2])⟩
            have a1 := hbd N (m' + 1) (by omega) hN v hvT
            have a2 := hbd N m' hm' (by omega) v hvT
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
          · refine MeasureTheory.ae_of_all _ (fun v hv => ?_)
            rw [uIoc_of_le hs0] at hv
            have hvT : v ∈ Icc (0 : ℝ) T := ⟨hv.1.le, hv.2.trans (by linarith [ht.2])⟩
            have := (ih (m' + 1) (by omega) v hvT hv.2).add (ih m' hm' v hvT hv.2)
            simpa using this
        have hsq : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) - m')) atTop atTop := by
          refine Real.tendsto_sqrt_atTop.comp ?_
          have := tendsto_atTop_add_const_right atTop (-(m' : ℝ))
            (tendsto_natCast_atTop_atTop (R := ℝ))
          simpa [sub_eq_add_neg] using this
        have h2 := ((tendsto_const_nhds (x := C * (m' : ℝ) ^ 2)).div_atTop hsq).mul_const T
        have h1 := hI.const_mul (C * m')
        have := h1.add h2
        simp only [mul_zero, zero_mul, add_zero] at this
        refine this.congr fun N => ?_
        rw [he]
      have hblock : ∀ N k, n + k ≤ N →
          f N n t ≤ SS (e N) C δ k n + 2 * bb C k n * (t - s) ^ k := fun N k hk =>
        (block C T δ s t N (f N) (e N) hC hs0 hts.le ht.2 htδ (hcont N) (hbd N) (he0 N)
          (hstep N) k n hn hk).2 t ⟨hts.le, le_rfl⟩
      have hSS := SS_lim C δ e he_lim
      have hbb := bb_lim C hC n
      rw [tendsto_order]
      constructor
      · intro a ha
        filter_upwards [eventually_ge_atTop n] with N hN
        exact lt_of_lt_of_le ha (hbd N n hn hN t ht).1
      · intro ε hε
        obtain ⟨k, hk⟩ := (hbb.eventually (gt_mem_nhds (half_pos hε))).exists
        filter_upwards [eventually_ge_atTop (n + k),
          (hSS k n hn).eventually (gt_mem_nhds (half_pos hε))] with N hN hS
        have hb0 := bb_nonneg C hC k n
        have hts0 : 0 ≤ t - s := by linarith
        have hpow : (t - s) ^ k ≤ δ ^ k := pow_le_pow_left₀ hts0 (by linarith) k
        have := hblock N k hN
        have : 2 * bb C k n * (t - s) ^ k ≤ 2 * bb C k n * δ ^ k :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        linarith
  intro n hn t ht
  obtain ⟨m, hm⟩ := exists_nat_ge (t / δ)
  exact P m n hn t ht (by rwa [div_le_iff₀ hδ] at hm)

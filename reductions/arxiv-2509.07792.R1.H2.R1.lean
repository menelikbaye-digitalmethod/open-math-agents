import OMAReductions.R_arxiv_2509_07792_R1

namespace OMA.R_arxiv_2509_07792_R1_H2_R1

open Complex Filter Asymptotics Topology MeasureTheory

def H1 : Prop :=
  ∀ n : ℕ, ∀ c d : ℝ, 0 < c → c < d → (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ c ∧ ρ.im ≠ d) →
    2 * Real.pi * I * ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ c < ρ.im ∧ ρ.im ≤ d},
        (analyticOrderNatAt riemannZeta ρ : ℂ) * iteratedDeriv n riemannZeta ρ =
      ((∫ x : ℝ in (-1 / 4 : ℝ)..2,
          logDeriv riemannZeta (x + c * I) * iteratedDeriv n riemannZeta (x + c * I)) -
        ∫ x : ℝ in (-1 / 4 : ℝ)..2,
          logDeriv riemannZeta (x + d * I) * iteratedDeriv n riemannZeta (x + d * I)) +
      I * ((∫ y : ℝ in c..d,
          logDeriv riemannZeta (2 + y * I) * iteratedDeriv n riemannZeta (2 + y * I)) -
        ∫ y : ℝ in c..d,
          logDeriv riemannZeta (-1 / 4 + y * I) * iteratedDeriv n riemannZeta (-1 / 4 + y * I))

def H2 : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ y : ℝ,
    ‖logDeriv riemannZeta (2 + y * I) * iteratedDeriv n riemannZeta (2 + y * I)‖ ≤ C

def H3 : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) →
    ‖∫ x : ℝ in (-1 / 4 : ℝ)..2,
        logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I)‖ ≤ ε * T

def H4 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (fun T : ℝ => -(∫ y : ℝ in (2 : ℝ)..T,
        logDeriv riemannZeta (-1 / 4 + y * I) * iteratedDeriv n riemannZeta (-1 / 4 + y * I)) /
          (2 * Real.pi)) ~[atTop]
      (fun T : ℝ => (((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ))

theorem eventually_regular {T : ℝ} (hT : 0 < T) :
    ∀ᶠ T' in 𝓝[>] T, (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T') ∧
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T'} =
        {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} := by
  have hF : (Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1}).Finite :=
    (OMA.R_arxiv_2509_07792_R1.zeroSet_finite (T + 1)).image _
  have hev : ∀ᶠ T' in 𝓝[>] T,
      ∀ γ ∈ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1},
        T < γ → T' < γ := by
    rw [Filter.eventually_all_finite hF]
    intro γ _
    by_cases hγ : T < γ
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hγ)] with T' hT' using fun _ => hT'
    · exact Filter.Eventually.of_forall fun _ h => absurd h hγ
  have hlt : ∀ᶠ T' in 𝓝[>] T, T' < T + 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [hev, hlt, self_mem_nhdsWithin] with T' h1 h2 h3
  have h3' : T < T' := h3
  refine ⟨?_, ?_⟩
  · intro ρ hρ hρT
    have hmem : ρ.im ∈ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1} :=
      ⟨ρ, ⟨hρ, by linarith, by linarith⟩, rfl⟩
    have := h1 ρ.im hmem (by linarith)
    linarith
  · ext ρ
    constructor
    · rintro ⟨hρ, h0, hle⟩
      refine ⟨hρ, h0, ?_⟩
      by_contra hc
      replace hc := not_le.mp hc
      have hmem : ρ.im ∈ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T + 1} :=
        ⟨ρ, ⟨hρ, h0, by linarith⟩, rfl⟩
      have := h1 ρ.im hmem hc
      linarith
    · rintro ⟨hρ, h0, hle⟩
      exact ⟨hρ, h0, by linarith⟩

theorem exists_base : ∃ t₀ : ℝ, 2 < t₀ ∧ t₀ < 3 ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t₀ := by
  have hlt : ∀ᶠ T' in 𝓝[>] (2 : ℝ), T' < 3 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨t₀, ⟨⟨hreg, _⟩, h3⟩, h2⟩ :=
    (((eventually_regular (by norm_num : (0 : ℝ) < 2)).and hlt).and self_mem_nhdsWithin).exists
  exact ⟨t₀, h2, h3, hreg⟩

theorem continuousAt_F (n : ℕ) {s : ℂ} (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (fun s => logDeriv riemannZeta s * iteratedDeriv n riemannZeta s) s := by
  have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := analyticOn_riemannZeta
  have hs : s ∈ ({1}ᶜ : Set ℂ) := h1
  have hd : ContinuousAt (deriv riemannZeta) s := (han.deriv s hs).continuousAt
  have hz' : ContinuousAt riemannZeta s := (han s hs).continuousAt
  have hn : ContinuousAt (iteratedDeriv n riemannZeta) s := by
    rw [iteratedDeriv_eq_iterate]
    exact (han.iterated_deriv n s hs).continuousAt
  have hl : ContinuousAt (logDeriv riemannZeta) s := by
    show ContinuousAt (fun s => deriv riemannZeta s / riemannZeta s) s
    exact hd.div hz' hz
  exact hl.mul hn

theorem zeta_left_ne_zero {y : ℝ} (hy : 0 < y) : riemannZeta (-1 / 4 + y * I) ≠ 0 := by
  intro hz
  have him : (-1 / 4 + y * I : ℂ).im ≠ 0 := by simp; exact hy.ne'
  have := OMA.R_arxiv_2509_07792_R1.zero_re_pos hz him
  norm_num at this

theorem left_ne_one (y : ℝ) : (-1 / 4 + y * I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem ii_left (n : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun y : ℝ =>
      logDeriv riemannZeta (-1 / 4 + y * I) * iteratedDeriv n riemannZeta (-1 / 4 + y * I))
      volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  have hy0 : 0 < y := by
    rcases Set.mem_uIcc.mp hy with h | h <;> linarith [h.1]
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_F n (left_ne_one y) (zeta_left_ne_zero hy0)).comp
    (f := fun y : ℝ => (-1 / 4 + y * I : ℂ)) (by fun_prop)

theorem norm_div_two_pi_le (z : ℂ) : ‖z / (2 * Real.pi)‖ ≤ ‖z‖ := by
  rw [norm_div]
  have h : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [h]
  exact div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])

theorem norm_div_two_pi_I_le (z : ℂ) : ‖z / (2 * Real.pi * I)‖ ≤ ‖z‖ := by
  rw [norm_div]
  have h : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I]
    norm_num
  rw [h]
  exact div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])

theorem self_le_main (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, T ≤ δ * ‖(((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ)‖ := by
  have hpi := Real.pi_pos
  have hlog : Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  filter_upwards [hlog.eventually_ge_atTop (max 1 (2 * Real.pi * (n + 1) / δ)),
    eventually_ge_atTop 0] with T hL hT0
  have hL1 : 1 ≤ Real.log (T / (2 * Real.pi)) := le_trans (le_max_left _ _) hL
  have hL2 : 2 * Real.pi * (n + 1) / δ ≤ Real.log (T / (2 * Real.pi)) :=
    le_trans (le_max_right _ _) hL
  set L := Real.log (T / (2 * Real.pi)) with hLdef
  have hpow : L ≤ L ^ (n + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (n + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs]
  have habs : |(-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) * L ^ (n + 1)| =
      1 / (n + 1 : ℝ) * (T / (2 * Real.pi)) * L ^ (n + 1) := by
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hn1,
      abs_of_nonneg (by positivity : 0 ≤ T / (2 * Real.pi)),
      abs_of_nonneg (pow_nonneg (by linarith) _)]
  rw [habs]
  have key : 2 * Real.pi * (n + 1) ≤ δ * L ^ (n + 1) := by
    have h1 := (div_le_iff₀ hδ).mp hL2
    nlinarith
  have hq : 0 ≤ T / (2 * Real.pi * (n + 1)) := by positivity
  calc T = T / (2 * Real.pi * (n + 1)) * (2 * Real.pi * (n + 1)) := by field_simp
    _ ≤ T / (2 * Real.pi * (n + 1)) * (δ * L ^ (n + 1)) := mul_le_mul_of_nonneg_left key hq
    _ = δ * (1 / (n + 1 : ℝ) * (T / (2 * Real.pi)) * L ^ (n + 1)) := by field_simp

theorem main_continuousAt (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun T : ℝ => ((((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ))) T := by
  have hne : T / (2 * Real.pi) ≠ 0 := by positivity
  have h1 : ContinuousAt (fun T : ℝ => Real.log (T / (2 * Real.pi))) T :=
    (Real.continuousAt_log hne).comp (f := fun T : ℝ => T / (2 * Real.pi)) (by fun_prop)
  have h2 : ContinuousAt (fun T : ℝ => (-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
      Real.log (T / (2 * Real.pi)) ^ (n + 1)) T :=
    (continuousAt_const.mul (by fun_prop)).mul (h1.pow _)
  exact Complex.continuous_ofReal.continuousAt.comp h2

theorem glue (S E M Top R : ℝ → ℂ) (P : ℝ → Prop) (K : ℂ) (t₀ C : ℝ)
    (hreg : ∀ T, 0 < T → ∀ᶠ T' in 𝓝[>] T, P T' ∧ S T' = S T)
    (hid : ∀ T, t₀ < T → P T → S T = E T + K + R T - Top T)
    (hR : ∀ᶠ T in atTop, ‖R T‖ ≤ C * T)
    (hTop : ∀ᶠ T in atTop, P T → ‖Top T‖ ≤ T)
    (hE : E ~[atTop] M)
    (hM : ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop, T ≤ δ * ‖M T‖)
    (hMc : ∀ᶠ T in atTop, ContinuousAt M T) :
    S ~[atTop] M := by
  unfold IsEquivalent at hE ⊢
  rw [isLittleO_iff] at hE ⊢
  intro ε hε
  have hC0 : 0 ≤ |C| := abs_nonneg C
  set δ := ε / 8 / (|C| + 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hregb : ∀ᶠ T in atTop, P T → ‖S T - M T‖ ≤ ε / 4 * ‖M T‖ := by
    filter_upwards [hE (by positivity : 0 < ε / 8), hM δ hδpos, hR, hTop,
      eventually_gt_atTop t₀, eventually_ge_atTop ‖K‖, eventually_ge_atTop 0]
      with T h1 h2 h3 h4 h5 h6 h7 hP
    rw [hid T h5 hP]
    rw [Pi.sub_apply] at h1
    have hRT : ‖R T‖ ≤ |C| * T := h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h7)
    have hTT := h4 hP
    have hsplit : E T + K + R T - Top T - M T = (E T - M T) + K + R T - Top T := by ring
    have hδT : (|C| + 2) * T ≤ ε / 8 * ‖M T‖ := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ |C| + 2)
      rw [hδ] at this
      calc (|C| + 2) * T ≤ (|C| + 2) * (ε / 8 / (|C| + 2) * ‖M T‖) := this
        _ = ε / 8 * ‖M T‖ := by field_simp
    rw [hsplit]
    calc ‖(E T - M T) + K + R T - Top T‖
        ≤ ‖E T - M T‖ + ‖K‖ + ‖R T‖ + ‖Top T‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ ε / 8 * ‖M T‖ + T + |C| * T + T := by gcongr
      _ = ε / 8 * ‖M T‖ + (|C| + 2) * T := by ring
      _ ≤ ε / 4 * ‖M T‖ := by linarith
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((hregb.and hMc).and (hM 1 one_pos))
  filter_upwards [eventually_ge_atTop (max A 1)] with T hT
  have hTA : A ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  obtain ⟨⟨_, hMcT⟩, hMT⟩ := hA T hTA
  have hMpos : 0 < ‖M T‖ := by linarith
  set η := min 1 (ε / 2) * ‖M T‖ with hη
  have hηpos : 0 < η := mul_pos (lt_min one_pos (by positivity)) hMpos
  have hη1 : η ≤ ‖M T‖ := by
    calc η ≤ 1 * ‖M T‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hMpos.le
      _ = ‖M T‖ := one_mul _
  have hη2 : η ≤ ε / 2 * ‖M T‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hMpos.le
  have hcont : ∀ᶠ T' in 𝓝[>] T, ‖M T' - M T‖ < η := by
    have := Metric.tendsto_nhds.mp hMcT η hηpos
    filter_upwards [nhdsWithin_le_nhds this] with T' hT'
    rwa [dist_eq_norm] at hT'
  obtain ⟨T', ⟨⟨hP', hS'⟩, hc'⟩, hT'⟩ :=
    (((hreg T hT0).and hcont).and self_mem_nhdsWithin).exists
  have hTT' : T < T' := hT'
  have hb := (hA T' (by linarith)).1.1 hP'
  rw [Pi.sub_apply, ← hS']
  have hMT' : ‖M T'‖ ≤ ‖M T‖ + η := by
    have := norm_le_insert' (M T') (M T)
    have h2 : ‖M T'‖ ≤ ‖M T‖ + ‖M T' - M T‖ := by
      calc ‖M T'‖ = ‖M T + (M T' - M T)‖ := by rw [add_sub_cancel]
        _ ≤ ‖M T‖ + ‖M T' - M T‖ := norm_add_le _ _
    linarith
  calc ‖S T' - M T‖ ≤ ‖S T' - M T'‖ + ‖M T' - M T‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 4 * ‖M T'‖ + η := by gcongr
    _ ≤ ε / 4 * (‖M T‖ + η) + η := by gcongr
    _ ≤ ε / 4 * (‖M T‖ + ‖M T‖) + ε / 2 * ‖M T‖ := by gcongr
    _ = ε * ‖M T‖ := by ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2509_07792_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨t₀, ht2, ht3, ht₀⟩ := exists_base
  obtain ⟨C, hC⟩ := h2 n
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine glue _ _ _
    (fun T => (∫ x : ℝ in (-1 / 4 : ℝ)..2,
      logDeriv riemannZeta (x + T * I) * iteratedDeriv n riemannZeta (x + T * I)) /
        (2 * Real.pi * I))
    (fun T => (∫ y : ℝ in t₀..T,
      logDeriv riemannZeta (2 + y * I) * iteratedDeriv n riemannZeta (2 + y * I)) /
        (2 * Real.pi))
    (fun T => ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T)
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ t₀},
        (analyticOrderNatAt riemannZeta ρ : ℂ) * iteratedDeriv n riemannZeta ρ) +
      ((∫ x : ℝ in (-1 / 4 : ℝ)..2,
          logDeriv riemannZeta (x + t₀ * I) * iteratedDeriv n riemannZeta (x + t₀ * I)) +
        I * ∫ y : ℝ in (2 : ℝ)..t₀,
          logDeriv riemannZeta (-1 / 4 + y * I) * iteratedDeriv n riemannZeta (-1 / 4 + y * I)) /
        (2 * Real.pi * I))
    t₀ C ?_ ?_ ?_ ?_ (h4 n hn) (fun δ hδ => self_le_main n hδ) ?_
  · intro T hT
    refine (eventually_regular hT).mono fun T' hT' => ⟨hT'.1, ?_⟩
    rw [hT'.2]
  · intro T hT hP
    have hfinT := OMA.R_arxiv_2509_07792_R1.zeroSet_finite T
    have hunion : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T} =
        {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ t₀} ∪
          {ρ : ℂ | riemannZeta ρ = 0 ∧ t₀ < ρ.im ∧ ρ.im ≤ T} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hz, h0, hle⟩
        by_cases hc : ρ.im ≤ t₀
        · exact Or.inl ⟨hz, h0, hc⟩
        · exact Or.inr ⟨hz, not_le.mp hc, hle⟩
      · rintro (⟨hz, h0, hle⟩ | ⟨hz, h0, hle⟩)
        · exact ⟨hz, h0, by linarith⟩
        · exact ⟨hz, by linarith, hle⟩
    have hdisj : Disjoint {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ t₀}
        {ρ : ℂ | riemannZeta ρ = 0 ∧ t₀ < ρ.im ∧ ρ.im ≤ T} := by
      rw [Set.disjoint_left]
      rintro ρ ⟨_, _, h1⟩ ⟨_, h2, _⟩
      linarith
    have hfin1 := OMA.R_arxiv_2509_07792_R1.zeroSet_finite t₀
    have hfin2 : {ρ : ℂ | riemannZeta ρ = 0 ∧ t₀ < ρ.im ∧ ρ.im ≤ T}.Finite :=
      hfinT.subset fun ρ ⟨hz, h0, hle⟩ => ⟨hz, by linarith, hle⟩
    have hH := h1 n t₀ T (by linarith) hT fun ρ hρ => ⟨ht₀ ρ hρ, hP ρ hρ⟩
    have hLf := intervalIntegral.integral_interval_sub_left (ii_left n (u := 2) (v := T)
      (by norm_num) (by linarith)) (ii_left n (u := 2) (v := t₀) (by norm_num) (by linarith))
    rw [← hLf] at hH
    have h2πI : (2 * Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
    have hH' := congrArg (fun z => z / (2 * Real.pi * I)) hH
    rw [mul_div_cancel_left₀ _ h2πI] at hH'
    rw [hunion, finsum_mem_union hdisj hfin1 hfin2, hH']
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop t₀] with T hT
    refine (norm_div_two_pi_le _).trans ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hC y).trans ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · filter_upwards [h3 n 1 one_pos] with T hT hP
    exact (norm_div_two_pi_I_le _).trans ((hT hP).trans (by rw [one_mul]))
  · filter_upwards [eventually_gt_atTop 0] with T hT using main_continuousAt n hT

end OMA.R_arxiv_2509_07792_R1_H2_R1

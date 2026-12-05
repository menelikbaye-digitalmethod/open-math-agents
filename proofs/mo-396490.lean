import OMAStatements.S_mo_396490

/-!
# Uniform distribution of `log(log((n!)!))`

Following Gerry Myerson's suggestion on MathOverflow 396490, we use the logarithmic
phase underlying the van der Corput treatment of `n log n`. Stirling's formula and the
factorial recurrence give `x (n + h) - x n = h * log n + o(1)` for each fixed `h`.
The van der Corput inequality and the mean of the logarithmic phase are adapted from
`oeis-a364789`.
-/

open Finset Filter Topology

namespace OMA.Mo396490

private noncomputable def avg (u : ℕ → ℂ) (N : ℕ) : ℂ := (∑ n ∈ range N, u n) / N

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

private lemma phase_zero : phase 0 = 1 := by simp [phase]

private lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma conj_phase (x : ℝ) : (starRingEnd ℂ) (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

/-! ### Van der Corput differencing -/

private lemma shift_sum (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N h : ℕ) :
    ‖∑ n ∈ range N, u (n + h) - ∑ n ∈ range N, u n‖ ≤ 2 * h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : ∑ n ∈ range N, u (n + (h + 1)) - ∑ n ∈ range N, u (n + h) =
        u (N + h) - u h := by
      have := Finset.sum_range_sub (fun n => u (n + h)) N
      rw [zero_add] at this
      rw [← this, ← sum_sub_distrib]
      exact sum_congr rfl fun n _ => by rw [show n + 1 + h = n + (h + 1) by ring]
    have e2 : ∑ n ∈ range N, u (n + (h + 1)) - ∑ n ∈ range N, u n =
        (u (N + h) - u h) + (∑ n ∈ range N, u (n + h) - ∑ n ∈ range N, u n) := by
      rw [← e]
      ring
    rw [e2]
    have h1 := norm_sub_le (u (N + h)) (u h)
    have h2 := hu (N + h)
    have h3 := hu h
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

private noncomputable def corr (u : ℕ → ℂ) (h n : ℕ) : ℂ := u (n + h) * (starRingEnd ℂ) (u n)

private lemma corr_norm (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (h n : ℕ) : ‖corr u h n‖ ≤ 1 := by
  unfold corr
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_one₀ (hu _) (norm_nonneg _) (hu _)

private lemma pair_sum (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N H a b : ℕ)
    (ha : a < H) (hb : b < H) :
    ‖∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b))‖ ≤
      ‖∑ n ∈ range N, corr u (max a b - min a b) n‖ + 2 * H := by
  have key : ∀ a b : ℕ, b ≤ a → a < H →
      ‖∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b))‖ ≤
        ‖∑ n ∈ range N, corr u (a - b) n‖ + 2 * H := by
    intro a b hba ha
    have e : ∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b)) =
        ∑ n ∈ range N, corr u (a - b) (n + b) := by
      refine sum_congr rfl fun n _ => ?_
      unfold corr
      rw [show n + b + (a - b) = n + a by omega]
    have h1 := shift_sum (corr u (a - b)) (corr_norm u hu _) N b
    rw [e]
    have h2 := norm_add_le
      (∑ n ∈ range N, corr u (a - b) (n + b) - ∑ n ∈ range N, corr u (a - b) n)
      (∑ n ∈ range N, corr u (a - b) n)
    rw [sub_add_cancel] at h2
    have h3 : (b : ℝ) ≤ H := by exact_mod_cast (by omega : b ≤ H)
    linarith
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact key a b h ha
  · rw [max_eq_right h, min_eq_left h]
    have := key b a h hb
    have e : ∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b)) =
        (starRingEnd ℂ) (∑ n ∈ range N, u (n + b) * (starRingEnd ℂ) (u (n + a))) := by
      rw [map_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [e, RCLike.norm_conj]
    exact this

/-- The van der Corput inequality from averaging over shifts and applying Cauchy–Schwarz. -/
private lemma vdc (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N H : ℕ) :
    (H : ℝ) ^ 2 * (‖∑ n ∈ range N, u n‖) ^ 2 ≤
      2 * (N * (H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ +
        2 * (H : ℝ) ^ 3)) + 8 * (H : ℝ) ^ 4 := by
  set S := ∑ n ∈ range N, u n with hS
  set D := ∑ n ∈ range N, ∑ h ∈ range H, u (n + h) with hD
  have h1 : ‖(H : ℂ) * S - D‖ ≤ 2 * (H : ℝ) ^ 2 := by
    have e : (H : ℂ) * S - D = ∑ h ∈ range H, (S - ∑ n ∈ range N, u (n + h)) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hD, sum_comm]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ h ∈ range H, (2 * (H : ℝ)) := by
          refine sum_le_sum fun h hh => ?_
          rw [norm_sub_rev]
          refine (shift_sum u hu N h).trans ?_
          have : (h : ℝ) ≤ H := by exact_mod_cast (mem_range.1 hh).le
          linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have h2 : ‖D‖ ^ 2 ≤ N * ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ))
      (fun n => ‖∑ h ∈ range H, u (n + h)‖)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) this
  have h3 : ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 ≤
      H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ + 2 * (H : ℝ) ^ 3 := by
    have e : ((∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ range H, ∑ b ∈ range H, ∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b)) := by
      push_cast
      have : ∀ n ∈ range N, ((‖∑ h ∈ range H, u (n + h)‖ : ℂ)) ^ 2 =
          ∑ a ∈ range H, ∑ b ∈ range H, u (n + a) * (starRingEnd ℂ) (u (n + b)) := by
        intro n _
        rw [← Complex.mul_conj', map_sum, sum_mul_sum]
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun a _ => sum_comm
    have e2 : ∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 =
        ‖((∑ n ∈ range N, ‖∑ h ∈ range H, u (n + h)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    rw [e2, e]
    have hc0 : ‖∑ n ∈ range N, corr u 0 n‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => corr_norm u hu 0 n
        _ = N := by simp
    set C : ℕ → ℝ := fun h => ‖∑ n ∈ range N, corr u h n‖ with hC
    have hC0 : ∀ h, 0 ≤ C h := fun h => norm_nonneg _
    have row : ∀ a ∈ range H, ∑ b ∈ range H, C (max a b - min a b) ≤ N + 2 * ∑ h ∈ Ico 1 H, C h := by
      intro a ha
      rw [mem_range] at ha
      have s1 : range H = range a ∪ ({a} ∪ Ico (a + 1) H) := by
        ext x
        simp only [mem_range, mem_union, mem_singleton, mem_Ico]
        omega
      have hd₁ : Disjoint (range a) ({a} ∪ Ico (a + 1) H) := by
        rw [disjoint_left]
        intro x h1 h2
        simp only [mem_range, mem_union, mem_singleton, mem_Ico] at h1 h2
        omega
      have hd₂ : Disjoint {a} (Ico (a + 1) H) := by
        rw [disjoint_left]
        intro x h1 h2
        simp only [mem_singleton, mem_Ico] at h1 h2
        omega
      rw [s1, sum_union hd₁, sum_union hd₂, sum_singleton]
      have p1 : ∑ b ∈ range a, C (max a b - min a b) ≤ ∑ h ∈ Ico 1 H, C h := by
        have : ∑ b ∈ range a, C (max a b - min a b) =
            ∑ h ∈ (range a).image (fun b => a - b), C h := by
          rw [sum_image (by
            intro x hx y hy hxy
            simp only [coe_range, Set.mem_Iio] at hx hy
            simp only at hxy
            omega)]
          refine sum_congr rfl fun b hb => ?_
          rw [mem_range] at hb
          rw [max_eq_left hb.le, min_eq_right hb.le]
        rw [this]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => hC0 h
        intro h hh
        simp only [mem_image, mem_range, mem_Ico] at hh ⊢
        omega
      have p2 : ∑ b ∈ Ico (a + 1) H, C (max a b - min a b) ≤ ∑ h ∈ Ico 1 H, C h := by
        have : ∑ b ∈ Ico (a + 1) H, C (max a b - min a b) =
            ∑ h ∈ (Ico (a + 1) H).image (fun b => b - a), C h := by
          rw [sum_image (by
            intro x hx y hy hxy
            simp only [coe_Ico, Set.mem_Ico] at hx hy
            simp only at hxy
            omega)]
          refine sum_congr rfl fun b hb => ?_
          rw [mem_Ico] at hb
          rw [max_eq_right (by omega), min_eq_left (by omega)]
        rw [this]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => hC0 h
        intro h hh
        simp only [mem_image, mem_Ico] at hh ⊢
        omega
      have p0 : C (max a a - min a a) ≤ N := by
        rw [max_self, min_self, Nat.sub_self]
        exact hc0
      linarith
    calc _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, ‖∑ n ∈ range N, u (n + a) * (starRingEnd ℂ) (u (n + b))‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, (C (max a b - min a b) + 2 * H) :=
          sum_le_sum fun a ha => sum_le_sum fun b hb =>
            pair_sum u hu N H a b (mem_range.1 ha) (mem_range.1 hb)
      _ = ∑ a ∈ range H, (∑ b ∈ range H, C (max a b - min a b) + 2 * H * H) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ range H, (N + 2 * ∑ h ∈ Ico 1 H, C h + 2 * H * H) :=
          sum_le_sum fun a ha => by
            have := row a ha
            linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hHr : (0 : ℝ) ≤ H := by positivity
  have h4 : (H : ℝ) * ‖S‖ ≤ ‖D‖ + 2 * (H : ℝ) ^ 2 := by
    have : ‖(H : ℂ) * S‖ ≤ ‖(H : ℂ) * S - D‖ + ‖D‖ := by
      have := norm_add_le ((H : ℂ) * S - D) D
      rwa [sub_add_cancel] at this
    rw [norm_mul, Complex.norm_natCast] at this
    linarith
  have h5 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ 2 * ‖D‖ ^ 2 + 8 * (H : ℝ) ^ 4 := by
    have h6 : ((H : ℝ) * ‖S‖) ^ 2 ≤ (‖D‖ + 2 * (H : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg (‖D‖ - 2 * (H : ℝ) ^ 2)]
  have h7 : ‖D‖ ^ 2 ≤ N * (H * N + 2 * H * ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ +
      2 * (H : ℝ) ^ 3) := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  linarith

/-- A Cesàro-null bound on the lag correlations gives cancellation in the original average. -/
private theorem vdc_lim (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (δ : ℕ → ℝ)
    (hδ : ∀ h, 1 ≤ h → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ‖avg (corr u h) N‖ ≤ δ h + ε)
    (hsum : Tendsto (fun H : ℕ => (∑ h ∈ Ico 1 H, δ h) / H) atTop (𝓝 0)) :
    Tendsto (avg u) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have e1 := hsum.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 32 by positivity))
  obtain ⟨H, hH1, hH2, hH3⟩ := (e1.and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (32 / ε ^ 2 + 1)).and
      (eventually_ge_atTop 1))).exists
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH3
  rw [div_lt_iff₀ hHr] at hH1
  have hall : ∀ᶠ N : ℕ in atTop, ∀ h ∈ Ico 1 H, ‖avg (corr u h) N‖ ≤ δ h + ε ^ 2 / 32 := by
    rw [Filter.eventually_all_finset]
    intro h hh
    exact hδ h (mem_Ico.1 hh).1 _ (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hall.and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (64 * (H : ℝ) ^ 2 / ε ^ 2 + 64 * H / ε ^ 2 + 1)))
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0 : ℝ) < N := by
    have : 0 ≤ 64 * (H : ℝ) ^ 2 / ε ^ 2 + 64 * H / ε ^ 2 := by positivity
    linarith
  rw [dist_zero_right]
  have hv := vdc u hu N H
  have hcs : ∑ h ∈ Ico 1 H, ‖∑ n ∈ range N, corr u h n‖ ≤ N * (ε ^ 2 / 32 * H + ε ^ 2 / 32 * H) := by
    calc _ ≤ ∑ h ∈ Ico 1 H, (N : ℝ) * (δ h + ε ^ 2 / 32) := by
          refine sum_le_sum fun h hh => ?_
          have := h1 h hh
          unfold avg at this
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNr] at this
          linarith
      _ = N * (∑ h ∈ Ico 1 H, δ h + (Ico 1 H).card * (ε ^ 2 / 32)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hNr.le
          have : ((Ico 1 H).card : ℝ) ≤ H := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
          have : ((Ico 1 H).card : ℝ) * (ε ^ 2 / 32) ≤ H * (ε ^ 2 / 32) :=
            mul_le_mul_of_nonneg_right this (by positivity)
          linarith
  unfold avg
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hNr]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have hHε : 32 ≤ ε ^ 2 * H := by
    have : 32 / ε ^ 2 ≤ (H : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hN1 : 64 * (H : ℝ) ^ 2 ≤ ε ^ 2 * N := by
    have a1 : 0 ≤ 64 * (H : ℝ) / ε ^ 2 := by positivity
    have : 64 * (H : ℝ) ^ 2 / ε ^ 2 ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hN2 : 64 * (H : ℝ) ≤ ε ^ 2 * N := by
    have a1 : 0 ≤ 64 * (H : ℝ) ^ 2 / ε ^ 2 := by positivity
    have : 64 * (H : ℝ) / ε ^ 2 ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hH2' : (1 : ℝ) ≤ H := by exact_mod_cast hH3
  set P := ‖∑ n ∈ range N, u n‖
  have hb : (H : ℝ) ^ 2 * P ^ 2 ≤
      2 * (N * (H * N + 2 * H * (N * (ε ^ 2 / 32 * H + ε ^ 2 / 32 * H)) +
        2 * (H : ℝ) ^ 3)) + 8 * (H : ℝ) ^ 4 := by
    refine hv.trans ?_
    gcongr
  have t1 : 2 * ((N : ℝ) * (H * N)) ≤ (H : ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 16 := by
    have : 0 ≤ (H : ℝ) * (N : ℝ) ^ 2 := by positivity
    nlinarith
  have t2 : 2 * ((N : ℝ) * (2 * H * (N * (ε ^ 2 / 32 * H + ε ^ 2 / 32 * H)))) =
      (H : ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 4 := by ring
  have t3 : 2 * ((N : ℝ) * (2 * (H : ℝ) ^ 3)) ≤ (H : ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 16 := by
    have : 0 ≤ (H : ℝ) ^ 2 * (N : ℝ) := by positivity
    nlinarith
  have hN3 : (1 : ℝ) ≤ N := by
    have : 0 ≤ 64 * (H : ℝ) ^ 2 / ε ^ 2 + 64 * H / ε ^ 2 := by positivity
    linarith
  have t4 : 8 * (H : ℝ) ^ 4 ≤ (H : ℝ) ^ 2 * (ε ^ 2 * N ^ 2) / 8 := by
    have a1 : 64 * (H : ℝ) ^ 2 ≤ ε ^ 2 * N ^ 2 := by
      have : ε ^ 2 * (N : ℝ) ≤ ε ^ 2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have : 0 ≤ (H : ℝ) ^ 2 := by positivity
    nlinarith
  have hpos : 0 < (H : ℝ) ^ 2 * (ε ^ 2 * N ^ 2) := by positivity
  have hfin : (H : ℝ) ^ 2 * P ^ 2 < (H : ℝ) ^ 2 * (ε * N) ^ 2 := by rw [mul_pow]; nlinarith
  exact lt_of_mul_lt_mul_left hfin (by positivity)

/-! ### The logarithmic phase -/

private lemma mul_log_one_add_inv_tendsto_one :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + 1 / n)) atTop (𝓝 1) :=
  (Real.tendsto_mul_log_one_add_div_atTop 1).comp tendsto_natCast_atTop_atTop

private lemma log_one_add_inv_tendsto_zero :
    Tendsto (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h
  have := (Real.continuousAt_log one_ne_zero).tendsto.comp h
  rw [Real.log_one] at this
  exact this

private lemma phase_difference_limit (γ : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (phase (γ * Real.log (1 + 1 / n)) - 1))
      atTop (𝓝 (γ * Complex.I)) := by
  have hd : HasDerivAt phase ((1 : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) (1 * Complex.I) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const _
    have h2 := h1.cexp
    have e : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I) = 1 * Complex.I := by simp
    rw [e] at h2
    exact h2
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp [phase]
  have hsl := hd.tendsto_slope_zero
  have hy : Tendsto (fun n : ℕ => γ * Real.log (1 + 1 / (n : ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := log_one_add_inv_tendsto_zero.const_mul γ
      rwa [mul_zero] at this
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      have : 0 < Real.log (1 + 1 / (n : ℝ)) := Real.log_pos (by
        have : 0 < 1 / (n : ℝ) := by positivity
        linarith)
      exact mul_ne_zero h0 this.ne'
  have h1 := hsl.comp hy
  have h2 : Tendsto (fun n : ℕ => (((n : ℝ) * Real.log (1 + 1 / n) : ℝ) : ℂ) * γ)
      atTop (𝓝 (((1 : ℝ) : ℂ) * γ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp mul_log_one_add_inv_tendsto_one).mul_const _
  have h3 := h2.mul h1
  have e : ((1 : ℝ) : ℂ) * γ * (1 * Complex.I) = γ * Complex.I := by
    push_cast
    ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [hy.eventually self_mem_nhdsWithin] with n hn
  simp only [Function.comp, zero_add, Complex.real_smul]
  have hne : (γ * Real.log (1 + 1 / (n : ℝ)) : ℝ) ≠ 0 := hn
  have hneC : ((γ * Real.log (1 + 1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [phase_zero]
  generalize phase (γ * Real.log (1 + 1 / (n : ℝ))) - 1 = w
  have : (((n : ℝ) * Real.log (1 + 1 / n) : ℝ) : ℂ) * γ =
      (n : ℂ) * ((γ * Real.log (1 + 1 / (n : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, Complex.ofReal_inv, mul_assoc, ← mul_assoc _ _ w, mul_inv_cancel₀ hneC, one_mul]

/-- The mean of the logarithmic phase is bounded using the successive differences of
`n * exp (i * γ * log n) / (1 + i * γ)`. -/
private lemma log_avg (γ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ‖avg (fun n => phase (γ * Real.log n)) N‖ ≤ 1 / ‖(1 : ℂ) + γ * Complex.I‖ + ε := by
  intro ε hε
  have hne : (1 : ℂ) + γ * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  set G : ℕ → ℂ := fun n => (n : ℂ) * phase (γ * Real.log n) / (1 + γ * Complex.I) with hG
  have hdiff : Tendsto (fun n : ℕ => phase (γ * Real.log n) - (G (n + 1) - G n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℂ) * (phase (γ * Real.log (1 + 1 / n)) - 1) +
        phase (γ * Real.log (1 + 1 / n))) / (1 + γ * Complex.I))
        atTop (𝓝 ((γ * Complex.I + 1) / (1 + γ * Complex.I))) := by
      refine ((phase_difference_limit γ).add ?_).div_const _
      have h2 : Tendsto (fun n : ℕ => γ * Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
        have := log_one_add_inv_tendsto_zero.const_mul γ
        rwa [mul_zero] at this
      have h3 := (continuous_phase.tendsto 0).comp h2
      rw [phase_zero] at h3
      exact h3
    rw [add_comm (γ * Complex.I) 1, div_self hne] at h1
    have h4 := h1.const_sub (1 : ℂ)
    rw [sub_self] at h4
    rw [tendsto_zero_iff_norm_tendsto_zero] at h4 ⊢
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : Real.log ((n + 1 : ℕ) : ℝ) = Real.log n + Real.log (1 + 1 / n) := by
      rw [← Real.log_mul hnr.ne' (by positivity)]
      congr 1
      push_cast
      field_simp
    have e2 : phase (γ * Real.log n) - (G (n + 1) - G n) = phase (γ * Real.log n) *
        (1 - ((n : ℂ) * (phase (γ * Real.log (1 + 1 / n)) - 1) +
          phase (γ * Real.log (1 + 1 / n))) / (1 + γ * Complex.I)) := by
      rw [hG]
      simp only
      rw [e1, mul_add, phase_add]
      push_cast
      field_simp
      ring
    rw [e2, norm_mul, norm_phase, one_mul]
  have hces := hdiff.cesaro_smul
  rw [tendsto_zero_iff_norm_tendsto_zero] at hces
  filter_upwards [hces.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with N hN hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNr.ne'
  have e : avg (fun n => phase (γ * Real.log n)) N =
      ((N : ℝ)⁻¹ • ∑ i ∈ range N, (phase (γ * Real.log i) - (G (i + 1) - G i))) + G N / N := by
    rw [sum_sub_distrib, Finset.sum_range_sub]
    unfold avg
    have : G 0 = 0 := by rw [hG]; simp
    rw [this, Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : ‖G N / N‖ = 1 / ‖(1 : ℂ) + γ * Complex.I‖ := by
    rw [hG]
    simp only
    rw [norm_div, norm_div, norm_mul, norm_phase, Complex.norm_natCast, mul_one]
    field_simp
  rw [this]
  linarith

/-! ### The factorial phase -/

open OMA.S_mo_396490 (x)

private noncomputable def logFactorial (n : ℕ) : ℝ := Real.log (n.factorial : ℝ)

private lemma log_nat_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Stirling's lower bound and `n! ≤ n^n` squeeze the logarithmic ratio. -/
private lemma log_factorial_ratio :
    Tendsto (fun n : ℕ => logFactorial n / ((n : ℝ) * Real.log n)) atTop (𝓝 1) := by
  have hlower : Tendsto (fun n : ℕ => 1 - (Real.log (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [Pi.inv_apply, sub_zero] using
      log_nat_tendsto_atTop.inv_tendsto_atTop.const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have hlog := Real.log_pos hn'
    have hden : 0 < (n : ℝ) * Real.log n := by positivity
    have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    rw [le_div_iff₀ hden, show (1 - (Real.log (n : ℝ))⁻¹) * (n * Real.log n) =
        n * Real.log n - n by field_simp]
    unfold logFactorial
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have hlog := Real.log_pos hn'
    rw [div_le_iff₀ (by positivity), one_mul, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

private lemma log_sub_tendsto_zero_of_ratio {u v : ℕ → ℝ}
    (h : Tendsto (fun n => u n / v n) atTop (𝓝 1)) :
    Tendsto (fun n => Real.log (u n) - Real.log (v n)) atTop (𝓝 0) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
  have hu : u n ≠ 0 := by intro he; simp [he] at hn
  have hv : v n ≠ 0 := by intro he; simp [he] at hn
  exact Real.log_div hu hv

private lemma log_log_factorial_error :
    Tendsto (fun n : ℕ => Real.log (logFactorial n) -
      (Real.log n + Real.log (Real.log n))) atTop (𝓝 0) := by
  refine (log_sub_tendsto_zero_of_ratio log_factorial_ratio).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hn'
  simp only [Real.log_mul (show (n : ℝ) ≠ 0 by positivity) hlog.ne']

private lemma log_shift (h : ℕ) :
    Tendsto (fun n : ℕ => Real.log ((n + h : ℕ) : ℝ) - Real.log n) atTop (𝓝 0) := by
  apply log_sub_tendsto_zero_of_ratio
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (h : ℝ)).const_add (1 : ℝ)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  push_cast
  rw [add_div, div_self (show (n : ℝ) ≠ 0 by positivity)]

private lemma log_log_shift (h : ℕ) :
    Tendsto (fun n : ℕ => Real.log (Real.log ((n + h : ℕ) : ℝ)) -
      Real.log (Real.log n)) atTop (𝓝 0) := by
  apply log_sub_tendsto_zero_of_ratio
  have ht := ((log_shift h).mul log_nat_tendsto_atTop.inv_tendsto_atTop).const_add (1 : ℝ)
  rw [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hn'
  simp only [Pi.inv_apply]
  field_simp
  ring

private lemma logFactorial_succ (n : ℕ) :
    logFactorial (n + 1) = Real.log ((n + 1 : ℕ) : ℝ) + logFactorial n := by
  simp only [logFactorial, Nat.factorial_succ, Nat.cast_mul]
  exact Real.log_mul (by positivity) (by positivity)

private lemma log_factorial_difference (h : ℕ) :
    Tendsto (fun n : ℕ => logFactorial (n + h) - logFactorial n -
      (h : ℝ) * Real.log n) atTop (𝓝 0) := by
  induction h with
  | zero => simp
  | succ h ih =>
    refine (by simpa only [zero_add] using (log_shift (h + 1)).add ih :
      Tendsto _ _ _).congr fun n => ?_
    rw [show n + (h + 1) = (n + h) + 1 by omega, logFactorial_succ]
    push_cast
    ring

private lemma tendsto_shift_sub {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) (h : ℕ) :
    Tendsto (fun n => f (n + h) - f n) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, sub_self] using (hf.comp (tendsto_add_atTop_nat h)).sub hf

private lemma factorial_phase_difference (h : ℕ) :
    Tendsto (fun n : ℕ => x (n + h) - x n - (h : ℝ) * Real.log n) atTop (𝓝 0) := by
  have houter : Tendsto (fun n : ℕ => x n -
      (logFactorial n + Real.log (logFactorial n))) atTop (𝓝 0) :=
    log_log_factorial_error.comp factorial_tendsto_atTop
  have htotal := (((tendsto_shift_sub houter h).add
    (tendsto_shift_sub log_log_factorial_error h)).add (log_factorial_difference h)).add
    ((log_shift h).add (log_log_shift h))
  simp only [add_zero] at htotal
  refine htotal.congr fun n => ?_
  ring

/-! ### Cancellation of the Fourier averages -/

private lemma phase_sub_tendsto_zero {f g : ℕ → ℝ}
    (h : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    Tendsto (fun n => phase (f n) - phase (g n)) atTop (𝓝 0) := by
  have hl := ((continuous_phase.tendsto 0).comp h).sub_const (phase 0)
  simp only [Function.comp_apply, sub_self] at hl
  rw [tendsto_zero_iff_norm_tendsto_zero] at hl ⊢
  refine hl.congr fun n => ?_
  have heq : (phase (f n - g n) - 1) * phase (g n) = phase (f n) - phase (g n) := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [phase_zero, ← heq, norm_mul, norm_phase, mul_one]

private lemma avg_sub_tendsto_zero {u v : ℕ → ℂ}
    (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) :
    Tendsto (fun N => avg u N - avg v N) atTop (𝓝 0) := by
  refine h.cesaro_smul.congr fun N => ?_
  simp only [avg, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    sum_sub_distrib, ← div_eq_inv_mul, sub_div]

private lemma weyl_sum (A : ℝ) (hA : A ≠ 0) :
    Tendsto (avg (fun n => phase (A * x n))) atTop (𝓝 0) := by
  let u : ℕ → ℂ := fun n => phase (A * x n)
  have hu : ∀ n, ‖u n‖ ≤ 1 := fun n => (norm_phase _).le
  refine vdc_lim u hu (fun h => (1 / |A|) * (1 / (h : ℝ))) ?_ ?_
  · intro h hh ε hε
    let γ : ℝ := A * h
    let v : ℕ → ℂ := fun n => phase (γ * Real.log n)
    have hcorr (n : ℕ) : corr u h n = phase (A * (x (n + h) - x n)) := by
      simp only [corr, u, conj_phase, ← phase_add]
      rw [mul_sub, sub_eq_add_neg]
    have hdiff : Tendsto (fun n => corr u h n - v n) atTop (𝓝 0) := by
      simp only [hcorr, v]
      apply phase_sub_tendsto_zero
      have hl := (factorial_phase_difference h).const_mul A
      rw [mul_zero] at hl
      exact hl.congr fun n => by dsimp [γ]; ring
    have havg := (avg_sub_tendsto_zero hdiff).norm
    rw [norm_zero] at havg
    have hγ : |γ| = |A| * (h : ℝ) := by
      change |A * (h : ℝ)| = _
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (h : ℝ) by positivity)]
    have hhr : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have hinv : 1 / ‖(1 : ℂ) + γ * Complex.I‖ ≤ (1 / |A|) * (1 / (h : ℝ)) := by
      rw [one_div_mul_one_div, ← hγ]
      apply one_div_le_one_div_of_le (by rw [hγ]; exact mul_pos (abs_pos.2 hA) hhr)
      simpa using Complex.abs_im_le_norm ((1 : ℂ) + γ * Complex.I)
    filter_upwards [havg.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)),
      log_avg γ (ε / 2) (by positivity)] with N hclose hlog
    calc
      ‖avg (corr u h) N‖ = ‖(avg (corr u h) N - avg v N) + avg v N‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖avg (corr u h) N - avg v N‖ + ‖avg v N‖ := norm_add_le _ _
      _ ≤ _ := by change ‖avg v N‖ ≤ _ at hlog; linarith
  · have hδ : Tendsto (fun h : ℕ => (1 / |A|) * (1 / (h : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / |A|)
    refine hδ.cesaro.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hH]
    simp [div_eq_inv_mul]

/-! ### Weyl's criterion on the circle

The empirical measures and the interval argument are adapted from `mo-233214`.
-/

open MeasureTheory

private noncomputable def circlePoint (t : ℝ) : UnitAddCircle := (t : UnitAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private noncomputable def circleVolume : ProbabilityMeasure UnitAddCircle :=
  ⟨volume, inferInstance⟩

private noncomputable def empiricalMeasure (u : ℕ → ℝ) (N : ℕ) : Measure UnitAddCircle :=
  if N = 0 then volume else
    (N : ENNReal)⁻¹ • ∑ n ∈ range N, Measure.dirac (circlePoint (u n))

private instance (u : ℕ → ℝ) (N : ℕ) : IsProbabilityMeasure (empiricalMeasure u N) where
  measure_univ := by
    unfold empiricalMeasure
    split_ifs with hN
    · exact UnitAddCircle.measure_univ
    · rw [Measure.smul_apply, Measure.finsetSum_apply]
      simp only [measure_univ, sum_const, card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top _)

private noncomputable def empirical (u : ℕ → ℝ) (N : ℕ) : ProbabilityMeasure UnitAddCircle :=
  ⟨empiricalMeasure u N, inferInstance⟩

private lemma integral_empirical (u : ℕ → ℝ) {N : ℕ} (hN : N ≠ 0)
    (f : C(UnitAddCircle, ℂ)) :
    (∫ t, f t ∂(empirical u N : Measure UnitAddCircle)) =
      avg (fun n => f (circlePoint (u n))) N := by
  change (∫ t, f t ∂(empiricalMeasure u N)) = _
  rw [empiricalMeasure, if_neg hN, integral_smul_measure, integral_finsetSum_measure]
  · simp [avg, integral_dirac, Complex.real_smul, div_eq_inv_mul]
  · intro n _
    exact integrable_dirac (by simp)

private lemma integral_fourier_ne_zero (k : ℤ) (hk : k ≠ 0) :
    (∫ t : UnitAddCircle, (fourier k t : ℂ)) = 0 :=
  integral_eq_zero_of_add_right_eq_neg (g := circlePoint (1 / 2 / k))
    fun t => fourier_add_half_inv_index hk one_pos t

private lemma fourier_circlePoint (k : ℤ) (t : ℝ) :
    (fourier k (circlePoint t) : ℂ) = phase (2 * Real.pi * k * t) := by
  rw [circlePoint, fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  ring

private lemma empirical_tendsto (u : ℕ → ℝ)
    (hu : ∀ k : ℤ, k ≠ 0 →
      Tendsto (avg (fun n => phase (2 * Real.pi * k * u n))) atTop (𝓝 0)) :
    Tendsto (empirical u) atTop (𝓝 circleVolume) := by
  have hfourier (k : ℤ) :
      Tendsto (fun N => ∫ t : UnitAddCircle, (fourier k t : ℂ)
        ∂(empirical u N : Measure UnitAddCircle)) atTop (𝓝 (∫ t : UnitAddCircle, fourier k t)) := by
    by_cases hk : k = 0
    · subst k
      simp
    · rw [integral_fourier_ne_zero k hk]
      refine (hu k hk).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      rw [integral_empirical u hN.ne']
      simp only [fourier_circlePoint]
  have hspan (f : C(UnitAddCircle, ℂ))
      (hf : f ∈ Submodule.span ℂ (Set.range (fourier : ℤ → C(UnitAddCircle, ℂ)))) :
      Tendsto (fun N => ∫ t, f t ∂(empirical u N : Measure UnitAddCircle)) atTop (𝓝 (∫ t, f t)) := by
    have hint (g : C(UnitAddCircle, ℂ)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
        Integrable g μ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact hfourier k
    | zero => simp
    | add f g hf hg hlf hlg =>
      simpa only [ContinuousMap.add_apply, integral_add (hint f _) (hint g _)] using hlf.add hlg
    | smul c f hf hlf =>
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using hlf.const_mul c
  let toMap := BoundedContinuousFunction.toContinuousMapStarₐ (α := UnitAddCircle) (β := ℂ) ℂ
  let A := (fourierSubalgebra (T := 1)).comap toMap
  have hA : A.map toMap = fourierSubalgebra := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨ContinuousMap.equivBoundedOfCompact _ _ f, hf, rfl⟩
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℂ (A := A) ?_ ?_ ?_
  · exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
      fun ε _ => ⟨Set.univ, isCompact_univ, by simp⟩
  · rw [hA]
    exact fourierSubalgebra_separatesPoints
  · intro f hf
    have hmem : toMap f ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule := hf
    rw [fourierSubalgebra_coe] at hmem
    exact hspan _ hmem

private lemma circlePoint_eq {s t : ℝ} : circlePoint s = circlePoint t ↔ ∃ z : ℤ, s - t = z := by
  unfold circlePoint
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [← hz]; simp⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz]; simp⟩

private lemma mem_arc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (t : ℝ) :
    circlePoint t ∈ circlePoint '' Set.Ico a b ↔ a ≤ Int.fract t ∧ Int.fract t < b := by
  constructor
  · rintro ⟨q, hq, hqt⟩
    obtain ⟨z, hz⟩ := circlePoint_eq.1 hqt
    have hfract : Int.fract t = q := by
      rw [Int.fract_eq_iff]
      exact ⟨ha.trans hq.1, hq.2.trans_le hb, ⟨-z, by push_cast; linarith⟩⟩
    rwa [hfract]
  · rintro ⟨h₁, h₂⟩
    refine ⟨Int.fract t, ⟨h₁, h₂⟩, circlePoint_eq.2 ⟨-⌊t⌋, ?_⟩⟩
    rw [Int.fract]
    push_cast
    ring

private lemma volume_closed_arc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    volume (circlePoint '' Set.Icc a b) ≤ ENNReal.ofReal (b - a) := by
  have hK : IsCompact (circlePoint '' Set.Icc a b) :=
    isCompact_Icc.image (AddCircle.continuous_mk' 1)
  rw [AddCircle.add_projection_respects_measure (T := 1) (b - 1) hK.isClosed.measurableSet,
    ← Real.volume_Icc]
  refine measure_mono ?_
  rintro t ⟨⟨q, hq, hqt⟩, ht₁, ht₂⟩
  obtain ⟨z, hz⟩ := circlePoint_eq.1 (show circlePoint q = circlePoint t from hqt)
  have hz₁ : (z : ℝ) < 1 := by linarith [hq.2]
  have hz₂ : (-1 : ℝ) ≤ z := by linarith [hq.1]
  have hz₁' : z < 1 := by exact_mod_cast hz₁
  have hz₂' : -1 ≤ z := by exact_mod_cast hz₂
  rcases (show z = 0 ∨ z = -1 by omega) with rfl | rfl
  · have : t = q := by push_cast at hz; linarith
    rwa [this]
  · push_cast at hz
    have : t = b := by linarith [hq.1]
    rw [this]
    exact ⟨hq.1.trans hq.2, le_rfl⟩

private lemma open_arc (a b : ℝ) : IsOpen (circlePoint '' Set.Ioo a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

private lemma volume_open_arc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ENNReal.ofReal (b - a) ≤ volume (circlePoint '' Set.Ioo a b) := by
  rw [AddCircle.add_projection_respects_measure (T := 1) (b - 1) (open_arc a b).measurableSet,
    ← Real.volume_Ioo]
  refine measure_mono ?_
  intro t ht
  exact ⟨⟨t, ht, rfl⟩, by linarith [ht.1], by linarith [ht.2]⟩

private lemma arc_facts {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    volume (circlePoint '' Set.Ico a b) = ENNReal.ofReal (b - a) ∧
      volume (frontier (circlePoint '' Set.Ico a b)) = 0 := by
  have hK : IsCompact (circlePoint '' Set.Icc a b) :=
    isCompact_Icc.image (AddCircle.continuous_mk' 1)
  have h₁ : circlePoint '' Set.Ioo a b ⊆ circlePoint '' Set.Ico a b :=
    Set.image_mono Set.Ioo_subset_Ico_self
  have h₂ : circlePoint '' Set.Ico a b ⊆ circlePoint '' Set.Icc a b :=
    Set.image_mono Set.Ico_subset_Icc_self
  refine ⟨le_antisymm ((measure_mono h₂).trans (volume_closed_arc ha hb))
    ((volume_open_arc ha hb).trans (measure_mono h₁)), ?_⟩
  have hfrontier : frontier (circlePoint '' Set.Ico a b) ⊆
      circlePoint '' Set.Icc a b \ circlePoint '' Set.Ioo a b := by
    unfold frontier
    exact Set.sdiff_subset_sdiff (closure_minimal h₂ hK.isClosed)
      (interior_maximal h₁ (open_arc a b))
  refine measure_mono_null hfrontier ?_
  rw [measure_sdiff (h₁.trans h₂) (open_arc a b).measurableSet.nullMeasurableSet
    (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le ((volume_closed_arc ha hb).trans (volume_open_arc ha hb))

private lemma empirical_apply_arc (u : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {N : ℕ} (hN : N ≠ 0) :
    ((empirical u N : Measure UnitAddCircle) (circlePoint '' Set.Ico a b)).toReal =
      (OMA.S_mo_396490.countIn u a b N : ℝ) / (N : ℝ) := by
  classical
  change ((empiricalMeasure u N) (circlePoint '' Set.Ico a b)).toReal = _
  rw [empiricalMeasure, if_neg hN, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_natCast]
  unfold OMA.S_mo_396490.countIn
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext n
  simp only [mem_filter, mem_arc ha hb]

private lemma uniformlyDistributed_of_weyl (u : ℕ → ℝ)
    (hu : ∀ k : ℤ, k ≠ 0 →
      Tendsto (avg (fun n => phase (2 * Real.pi * k * u n))) atTop (𝓝 0)) :
    OMA.S_mo_396490.UniformlyDistributedModOne u := by
  intro a b ha hab hb
  obtain ⟨hvolume, hfrontier⟩ := arc_facts ha hb
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (empirical_tendsto u hu) hfrontier
  have hlimit := (ENNReal.tendsto_toReal (measure_ne_top
    (volume : Measure UnitAddCircle) (circlePoint '' Set.Ico a b))).comp hport
  change Tendsto (fun N => ((empirical u N : Measure UnitAddCircle)
    (circlePoint '' Set.Ico a b)).toReal) atTop
    (𝓝 ((volume (circlePoint '' Set.Ico a b)).toReal)) at hlimit
  rw [hvolume, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact empirical_apply_arc u ha hb hN.ne'

end OMA.Mo396490

theorem OMA.solution : type_of% @OMA.S_mo_396490.main := by
  apply OMA.Mo396490.uniformlyDistributed_of_weyl
  intro k hk
  exact OMA.Mo396490.weyl_sum _ (by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hk')

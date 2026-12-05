import OMAStatements.S_oeis_a331761

namespace A331761

open Finset

/-- Number of multiples of `p` in `1..n`. -/
def cnt (p n : ℕ) : ℕ := ∑ i ∈ Icc 1 n, if p ∣ i then 1 else 0

theorem cnt_eq (p n : ℕ) : cnt p n = n / p := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    unfold cnt at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.succ_div]

/-- `U n d` is the sum of `n + 1 - i` over the multiples `i ≤ n` of `2 d`. -/
def U (n d : ℕ) : ℕ := ∑ i ∈ Icc 1 n, if 2 * d ∣ i then n + 1 - i else 0

theorem U_succ (n d : ℕ) : U (n + 1) d = U n d + (n + 1) / (2 * d) := by
  unfold U
  rw [Finset.sum_Icc_succ_top (by omega)]
  have h1 : ∑ i ∈ Icc 1 n, (if 2 * d ∣ i then n + 1 + 1 - i else 0)
      = ∑ i ∈ Icc 1 n, (if 2 * d ∣ i then n + 1 - i else 0) + cnt (2 * d) n := by
    unfold cnt
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := (Finset.mem_Icc.mp hi).2
    split_ifs <;> omega
  rw [h1, cnt_eq, Nat.succ_div]
  have h2 : n + 1 + 1 - (n + 1) = 1 := by omega
  rw [h2, add_assoc]

theorem U_bounds (n d : ℕ) (hd : 1 ≤ d) :
    (n : ℝ) * ((n : ℝ) + 1) / (4 * (d : ℝ)) - (n : ℝ) ≤ (U n d : ℝ) ∧
    (U n d : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) / (4 * (d : ℝ)) := by
  have hD : (1:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [U_succ]
    push_cast
    have hq1 : (((n + 1) / (2 * d) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / (2 * (d : ℝ)) := by
      have h : (((n + 1) / (2 * d) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) :=
        Nat.cast_div_le
      push_cast at h
      exact h
    have hq2 : ((n : ℝ) + 1) / (2 * (d : ℝ)) - 1 < (((n + 1) / (2 * d) : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := n + 1) (b := 2 * d) (by omega)
      have h' : ((n : ℝ) + 1)
          < (((n + 1) / (2 * d) : ℕ) : ℝ) * (2 * (d : ℝ)) + 2 * (d : ℝ) := by
        exact_mod_cast h
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      linarith
    obtain ⟨l, u⟩ := ih
    have e : ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) / (4 * (d : ℝ))
        = (n : ℝ) * ((n : ℝ) + 1) / (4 * (d : ℝ)) + ((n : ℝ) + 1) / (2 * (d : ℝ)) := by
      field_simp
      ring
    rw [e]
    constructor
    · linarith
    · linarith

theorem moebius_sum (h : ℕ) :
    ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℤ) = if h = 1 then 1 else 0 := by
  have h0 := congrArg (fun f : ArithmeticFunction ℤ => f h)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h0
  exact h0

theorem key (n i j : ℕ) (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) :
    ∑ d ∈ Icc 1 n, (if 2 * d ∣ i ∧ 2 * d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0)
      = if Nat.gcd i j = 2 then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hg0 : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgn : Nat.gcd i j ≤ n := le_trans (Nat.gcd_le_left _ (by omega)) hi'.2
  by_cases h2 : 2 ∣ Nat.gcd i j
  · obtain ⟨h, hh⟩ := h2
    have hfil : (Icc 1 n).filter (fun d => 2 * d ∣ i ∧ 2 * d ∣ j) = h.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      rw [← Nat.dvd_gcd_iff, hh]
      constructor
      · rintro ⟨⟨hd1, hd2⟩, hdvd⟩
        exact ⟨(Nat.mul_dvd_mul_iff_left (by norm_num)).mp hdvd, by omega⟩
      · rintro ⟨hdvd, hne⟩
        have hdle : d ≤ h := Nat.le_of_dvd (by omega) hdvd
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), by omega⟩, Nat.mul_dvd_mul_left 2 hdvd⟩
    rw [hfil, moebius_sum]
    have hiff : (Nat.gcd i j = 2) ↔ (h = 1) := by omega
    simp only [hiff]
  · have hfil : (Icc 1 n).filter (fun d => 2 * d ∣ i ∧ 2 * d ∣ j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro d _ hdvd
      apply h2
      exact Dvd.dvd.trans (Dvd.intro _ rfl) (Nat.dvd_gcd hdvd.1 hdvd.2)
    rw [hfil, Finset.sum_empty]
    have hne : Nat.gcd i j ≠ 2 := by
      intro h
      apply h2
      rw [h]
    rw [if_neg hne]

/-- Möbius inversion for sums over pairs with greatest common divisor 2. -/
theorem gcd_two_sum (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, (if Nat.gcd i j = 2 then f i * f j else 0)
      = ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℤ)
          * (∑ i ∈ Icc 1 n, if 2 * d ∣ i then f i else 0) ^ 2 := by
  have step : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      (if Nat.gcd i j = 2 then f i * f j else 0)
        = ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℤ)
            * ((if 2 * d ∣ i then f i else 0) * (if 2 * d ∣ j then f j else 0)) := by
    intro i hi j hj
    have hk := key n i j hi hj
    have hterm : ∀ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℤ)
        * ((if 2 * d ∣ i then f i else 0) * (if 2 * d ∣ j then f j else 0))
        = (if 2 * d ∣ i ∧ 2 * d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0)
          * (f i * f j) := by
      intro d _
      by_cases h1 : 2 * d ∣ i <;> by_cases h2 : 2 * d ∣ j <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => step i hi j hj))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem a_eq (n : ℕ) :
    (OMA.S_oeis_a331761.a n : ℝ)
      = ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℝ) * (U n d : ℝ) ^ 2 := by
  have h := gcd_two_sum n (fun i => ((n + 1 - i : ℕ) : ℤ))
  have hz : (OMA.S_oeis_a331761.a n : ℤ)
      = ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℤ) * (U n d : ℤ) ^ 2 := by
    unfold OMA.S_oeis_a331761.a U
    push_cast
    exact h
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hz
  push_cast at hr
  exact hr

theorem U_sq_bound (n d : ℕ) (hd : 1 ≤ d) :
    |(U n d : ℝ) ^ 2 - (n : ℝ) ^ 4 / (16 * (d : ℝ) ^ 2)|
      ≤ (n : ℝ) ^ 3 / (2 * (d : ℝ)) + (n : ℝ) ^ 2 := by
  obtain ⟨l, u⟩ := U_bounds n d hd
  have hD : (1:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (n : ℝ) ^ 2 / (4 * (d : ℝ)) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have e : (n : ℝ) * ((n : ℝ) + 1) / (4 * (d : ℝ)) = t + (n : ℝ) / (4 * (d : ℝ)) := by
    rw [ht]
    field_simp
  have h4 : (n : ℝ) / (4 * (d : ℝ)) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h5 : 0 ≤ (n : ℝ) / (4 * (d : ℝ)) := by positivity
  rw [e] at l u
  have h1 : |(U n d : ℝ) - t| ≤ (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hU0 : (0:ℝ) ≤ (U n d : ℝ) := Nat.cast_nonneg _
  have h2 : |(U n d : ℝ) + t| ≤ (n : ℝ) + 2 * t := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have e2 : (U n d : ℝ) ^ 2 - (n : ℝ) ^ 4 / (16 * (d : ℝ) ^ 2)
      = ((U n d : ℝ) - t) * ((U n d : ℝ) + t) := by
    rw [ht]
    field_simp
    ring
  rw [e2, abs_mul]
  calc |(U n d : ℝ) - t| * |(U n d : ℝ) + t| ≤ (n : ℝ) * ((n : ℝ) + 2 * t) :=
        mul_le_mul h1 h2 (abs_nonneg _) hN
    _ = (n : ℝ) ^ 3 / (2 * (d : ℝ)) + (n : ℝ) ^ 2 := by
        rw [ht]
        field_simp
        ring

theorem main_error (n : ℕ) :
    |(OMA.S_oeis_a331761.a n : ℝ)
        - (n : ℝ) ^ 4 / 16 * ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2|
      ≤ (n : ℝ) ^ 3 / 2 * ∑ d ∈ Icc 1 n, (1:ℝ) / (d : ℝ) + (n : ℝ) ^ 3 := by
  rw [a_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Icc 1 n,
      |(ArithmeticFunction.moebius d : ℝ) * (U n d : ℝ) ^ 2
          - (n : ℝ) ^ 4 / 16 * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)|
        ≤ (n : ℝ) ^ 3 / 2 * ((1:ℝ) / (d : ℝ)) + (n : ℝ) ^ 2 := by
    intro d hd
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hD : (1:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast h
    have e : (ArithmeticFunction.moebius d : ℝ) * (U n d : ℝ) ^ 2
          - (n : ℝ) ^ 4 / 16 * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
        = (ArithmeticFunction.moebius d : ℝ)
          * ((U n d : ℝ) ^ 2 - (n : ℝ) ^ 4 / (16 * (d : ℝ) ^ 2)) := by
      field_simp
    rw [e, abs_mul]
    have hb := U_sq_bound n d hd1
    have e3 : (n : ℝ) ^ 3 / 2 * ((1:ℝ) / (d : ℝ)) = (n : ℝ) ^ 3 / (2 * (d : ℝ)) := by
      field_simp
    rw [e3]
    calc |(ArithmeticFunction.moebius d : ℝ)|
          * |(U n d : ℝ) ^ 2 - (n : ℝ) ^ 4 / (16 * (d : ℝ) ^ 2)|
        ≤ 1 * ((n : ℝ) ^ 3 / (2 * (d : ℝ)) + (n : ℝ) ^ 2) :=
          mul_le_mul hmu hb (abs_nonneg _) zero_le_one
      _ = (n : ℝ) ^ 3 / (2 * (d : ℝ)) + (n : ℝ) ^ 2 := one_mul _
  calc |∑ d ∈ Icc 1 n, ((ArithmeticFunction.moebius d : ℝ) * (U n d : ℝ) ^ 2
          - (n : ℝ) ^ 4 / 16 * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2))|
      ≤ ∑ d ∈ Icc 1 n, |(ArithmeticFunction.moebius d : ℝ) * (U n d : ℝ) ^ 2
          - (n : ℝ) ^ 4 / 16 * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 n, ((n : ℝ) ^ 3 / 2 * ((1:ℝ) / (d : ℝ)) + (n : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ 3 / 2 * ∑ d ∈ Icc 1 n, (1:ℝ) / (d : ℝ) + (n : ℝ) ^ 3 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        ring

theorem harmonic_bound (n : ℕ) :
    ∑ d ∈ Icc 1 n, (1:ℝ) / (d : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

theorem moebius_hasSum :
    HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      (6 / Real.pi ^ 2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h1
  have hsum := (ArithmeticFunction.LSeriesSummable_moebius_iff (s := 2)).mpr hs
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2
      = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    have h2 : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2
        = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2]
    push_cast
    rw [inv_div]
  have hC : HasSum (LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2)
      (LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2) :=
    hsum.LSeriesHasSum
  rw [hL] at hC
  have hre := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hfun : ∀ n : ℕ,
      (LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 n).re
        = (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Complex.cpow_two]
      have e : ((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ) ^ 2
          = (((ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.ofReal_re]
  have hfun' : (fun n : ℕ =>
      (LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 n).re)
        = fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := funext hfun
  rw [hfun'] at hre
  exact hre

theorem sum_Icc_eq_range (g : ℕ → ℝ) (h0 : g 0 = 0) (n : ℕ) :
    ∑ d ∈ Icc 1 n, g d = ∑ i ∈ range (n + 1), g i := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (n + 1)]

theorem moebius_partial :
    Filter.Tendsto
      (fun n : ℕ => ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  have h := moebius_hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  refine h.congr (fun n => ?_)
  rw [Function.comp_apply]
  exact (sum_Icc_eq_range _ (by simp) n).symm

theorem ratio_tendsto :
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a331761.a n : ℝ) / (n : ℝ) ^ 4)
      Filter.atTop (nhds (3 / (8 * Real.pi ^ 2))) := by
  -- the error term tends to zero
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ => (3 / 2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have heps : Filter.Tendsto
      (fun n : ℕ => (3 / 2 : ℝ) / (n : ℝ) + 1 / 2 * (Real.log (n : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have := hinv.add (hlog.const_mul (1 / 2))
    simpa using this
  have hdelta : Filter.Tendsto
      (fun n : ℕ => (OMA.S_oeis_a331761.a n : ℝ) / (n : ℝ) ^ 4
        - 1 / 16 * ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' _ heps
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hN : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN4 : (0:ℝ) < (n : ℝ) ^ 4 := by positivity
    have herr := main_error n
    have hharm := harmonic_bound n
    have hN3 : (0:ℝ) ≤ (n : ℝ) ^ 3 / 2 := by positivity
    have hb : (n : ℝ) ^ 3 / 2 * ∑ d ∈ Icc 1 n, (1:ℝ) / (d : ℝ) + (n : ℝ) ^ 3
        ≤ (n : ℝ) ^ 3 / 2 * (1 + Real.log (n : ℝ)) + (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hharm hN3
      linarith
    have e1 : (OMA.S_oeis_a331761.a n : ℝ) / (n : ℝ) ^ 4
        - 1 / 16 * ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
        = ((OMA.S_oeis_a331761.a n : ℝ)
          - (n : ℝ) ^ 4 / 16
            * ∑ d ∈ Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) / (n : ℝ) ^ 4 := by
      field_simp
    rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos hN4, div_le_iff₀ hN4]
    have e2 : ((3 / 2 : ℝ) / (n : ℝ) + 1 / 2 * (Real.log (n : ℝ) / (n : ℝ))) * (n : ℝ) ^ 4
        = (n : ℝ) ^ 3 / 2 * (1 + Real.log (n : ℝ)) + (n : ℝ) ^ 3 := by
      field_simp
      ring
    rw [e2]
    linarith
  have hmain := (moebius_partial.const_mul (1 / 16 : ℝ))
  have hsum := hdelta.add hmain
  have e3 : (0:ℝ) + 1 / 16 * (6 / Real.pi ^ 2) = 3 / (8 * Real.pi ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [e3] at hsum
  refine hsum.congr (fun n => ?_)
  ring

end A331761

theorem OMA.solution : type_of% @OMA.S_oeis_a331761.main := by
  refine ⟨3 / 8, by norm_num, by norm_num, ?_⟩
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := A331761.ratio_tendsto.mul_const (8 * Real.pi ^ 2 / 3)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : 3 / (8 * Real.pi ^ 2) * (8 * Real.pi ^ 2 / 3) = 1 := by
    field_simp
  rw [e] at h
  refine h.congr (fun n => ?_)
  simp only [Pi.div_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

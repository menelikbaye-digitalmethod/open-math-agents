import OMAStatements.S_mo_319758

open scoped Topology
open Set Filter MeasureTheory

namespace OMA.S_mo_319758

private theorem lower_pos (n : ℕ) : 0 < lower n := by unfold lower; positivity

private theorem ordered (n : ℕ) : lower n < upper n := by
  unfold upper
  linarith [lower_pos n]

private theorem separated {m n : ℕ} (hmn : m < n) :
    upper n < lower m := by
  have hp : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (m + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have he : (1 / 4 : ℝ) ^ (m + 2) = (1 / 4 : ℝ) ^ (m + 1) * (1 / 4) := pow_succ _ _
  rw [he] at hp
  unfold upper lower
  have hn := lower_pos m
  unfold lower at hn
  linarith

private theorem domain_bound : domain ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  have hu : upper n ≤ 1/2 := by
    have h : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at h
    unfold upper lower
    linarith
  exact ⟨(lower_pos n).trans hn.1, hn.2.trans_le (hu.trans (by norm_num))⟩

private theorem endpoint_out (n : ℕ) :
    lower n ∉ domain ∧ upper n ∉ domain := by
  have h (x : ℝ) (hx : x = lower n ∨ x = upper n) : x ∉ domain := by
    intro hm
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hm
    obtain hlt | rfl | hgt := lt_trichotomy m n
    · have hsep := separated hlt
      obtain rfl | rfl := hx <;> linarith [ordered n, hm.1]
    · obtain rfl | rfl := hx
      · exact lt_irrefl _ hm.1
      · exact lt_irrefl _ hm.2
    · have hsep := separated hgt
      obtain rfl | rfl := hx <;> linarith [ordered n, hm.2]
  exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩

private theorem mass_bound (n : ℕ) (f : ℝ → ℝ) (hf : test f) (hb : ∀ x, |f x| ≤ 1) :
    |current n f| ≤ 1 := by
  have hab := ordered n
  have hp : 0 < upper n - lower n := sub_pos.mpr hab
  have hfcont := hf.1.continuous.abs
  have hi :
      (∫ x in lower n..upper n, |f x|) ≤ ∫ _ in lower n..upper n, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hab.le (hfcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _ => hb x)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
  rw [current, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (upper n - lower n)⁻¹ * (∫ x in lower n..upper n, |f x|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hab.le)
        (inv_nonneg.mpr hp.le)
    _ ≤ (upper n - lower n)⁻¹ * (upper n - lower n) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)
    _ = 1 := inv_mul_cancel₀ hp.ne'

private theorem boundary_zero (n : ℕ) (f : ℝ → ℝ) (hf : test f) :
    current n (deriv f) = 0 := by
  have hd := hf.1.differentiable (by simp)
  have hc : Continuous (deriv f) := hf.1.continuous_deriv (by simp)
  have ha : f (lower n) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (endpoint_out n).1 (hf.2.2 h))
  have hb : f (upper n) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (endpoint_out n).2 (hf.2.2 h))
  have hh : ∫ x in lower n..upper n, deriv f x = f (upper n) - f (lower n) :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x)
      (hc.intervalIntegrable _ _)
  rw [current, hh, ha, hb, sub_zero, mul_zero]

private theorem upper_tendsto : Tendsto upper atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |(1 / 4 : ℝ)| < 1 by norm_num)
  change Tendsto (fun n : ℕ => 2 * (1 / 4 : ℝ) ^ (n + 1)) atTop (𝓝 0)
  simpa [pow_succ, mul_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul
    (h.mul (tendsto_const_nhds (x := (1/4 : ℝ))))

private theorem weak_zero (f : ℝ → ℝ) (hf : test f) : ∀ᶠ n in atTop, current n f = 0 := by
  have h0 : (0 : ℝ) ∉ tsupport f := by
    intro h
    exact (lt_irrefl _ ((domain_bound (hf.2.2 h)).1))
  have hN : (tsupport f)ᶜ ∈ 𝓝 (0 : ℝ) := (isClosed_tsupport f).isOpen_compl.mem_nhds h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hlt : ∀ᶠ n in atTop, upper n < ε := upper_tendsto.eventually_lt_const hε
  filter_upwards [hlt] with n hn
  have hzero : (∫ x in lower n..upper n, f x) = ∫ _ in lower n..upper n, (0 : ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (ordered n).le] at hx
      have hxp : 0 ≤ x := (lower_pos n).le.trans hx.1
      have hmem : x ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hxp]
        exact hx.2.trans_lt hn
      exact image_eq_zero_of_notMem_tsupport (hball hmem)
  rw [current, hzero, intervalIntegral.integral_zero, mul_zero]

private theorem cutoff_bound (n : ℕ) : (1/2 : ℝ) ≤ flat n := by
  let a := lower n
  let b := upper n
  have hlt : a < b := ordered n
  let c := (a+b)/2
  let δ := b-a
  let B : ContDiffBump c := ⟨δ/4, 3*δ/8, by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have htest : test B := by
    refine ⟨B.contDiff, B.hasCompactSupport, ?_⟩
    rw [B.tsupport_eq]
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    have h := Metric.mem_closedBall.mp hx
    rw [Real.dist_eq, abs_le] at h
    change -(3*δ/8) ≤ x-c ∧ x-c ≤ 3*δ/8 at h
    change a < x ∧ x < b
    dsimp [δ, c] at h
    constructor <;> linarith [h.1, h.2]
  have hbound (x : ℝ) : |B x| ≤ 1 := by
    rw [abs_of_nonneg B.nonneg]
    exact B.le_one
  have hconv :
      (∫ x in (c-δ/4)..(c+δ/4), B x) = δ/2 := by
    calc
      _ = ∫ _ in (c-δ/4)..(c+δ/4), (1 : ℝ) :=
        intervalIntegral.integral_congr fun x hx => by
          apply B.one_of_mem_closedBall
          rw [uIcc_of_le (by dsimp [δ]; linarith)] at hx
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          change -(δ/4) ≤ x-c ∧ x-c ≤ δ/4
          constructor <;> linarith [hx.1, hx.2]
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring
  have hwhole : δ/2 ≤ ∫ x in a..b, B x := by
    rw [← hconv]
    refine intervalIntegral.integral_mono_interval ?_ ?_ ?_
      (ae_of_all _ B.nonneg') (B.continuous.intervalIntegrable _ _) <;>
      dsimp [δ, c] <;> linarith
  have ht : (1/2 : ℝ) ≤ current n B := by
    change (1/2 : ℝ) ≤ δ⁻¹ * (∫ x in a..b, B x)
    have hp : 0 < δ := sub_pos.mpr hlt
    rw [← div_eq_inv_mul, le_div_iff₀ hp]
    linarith
  have hbelow : current n B ≤ flat n := by
    unfold flat
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro y ⟨f, hf, hb, rfl⟩
      exact (le_abs_self _).trans (mass_bound n f hf hb)
    · exact ⟨B, htest, hbound, rfl⟩
  exact ht.trans hbelow

end OMA.S_mo_319758

open OMA.S_mo_319758

theorem OMA.solution : type_of% @OMA.S_mo_319758.main := by
  refine ⟨isOpen_iUnion (fun _ => isOpen_Ioo), domain_bound, mass_bound, boundary_zero,
    weak_zero, cutoff_bound, fun h => ?_⟩
  have hh : ∀ᶠ n in atTop, flat n < (1/2 : ℝ) := h.eventually_lt_const (by norm_num)
  obtain ⟨n, hn⟩ := hh.exists
  exact (not_lt_of_ge (cutoff_bound n)) hn

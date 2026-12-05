import OMAReductions.R_OeisA195441_conjecture_R2

/-!
# Reduction of Dusart's Chebyshev theta bound to integer upper and lower bounds

We reduce `OMA.R_OeisA195441_conjecture_R2.H2` from real arguments `x ≥ 3594641`
to two separate, denominator-cleared bounds over natural numbers `n ≥ 3594641`:
an upper bound on `Chebyshev.theta n - n` (`H1`) and a lower bound on
`Chebyshev.theta n - (n + 1)` (`H2`), using `Chebyshev.theta_eq_theta_coe_floor`
and elementary monotonicity properties of `t ↦ t / (5 * (Real.log t)^2)` and
`t ↦ t - t / (5 * (Real.log t)^2)` on `[8, ∞)`.
-/

namespace OMA.R_OeisA195441_conjecture_R2_H2_R1

private theorem two_le_log {x : ℝ} (hx : 8 ≤ x) : 2 ≤ Real.log x := by
  calc (2 : ℝ) ≤ 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log ((2 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log x := Real.log_le_log (by norm_num) (by norm_num; linarith)

private theorem div_log_sq_mono {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
    a / (5 * (Real.log a) ^ 2) ≤ b / (5 * (Real.log b) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hla : 2 ≤ Real.log a := two_le_log ha
  have hlb : 2 ≤ Real.log b := two_le_log (ha.trans hab)
  let u : ℝ := Real.sqrt (b / a)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr ((one_le_div ha0).mpr hab)
  have husq : u ^ 2 = b / a := Real.sq_sqrt (by positivity)
  have hba : b = a * u ^ 2 := by
    rw [husq, mul_div_cancel₀ b ha0.ne']
  have hlog_b : Real.log b = Real.log a + 2 * Real.log u := by
    conv_lhs => rw [hba]
    rw [Real.log_mul ha0.ne' (by positivity), Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hkey : Real.log b ≤ u * Real.log a := by
    have hnonneg : 0 ≤ (u - 1) * (Real.log a - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hsq : (Real.log b) ^ 2 ≤ (u * Real.log a) ^ 2 := by
    have : 0 ≤ Real.log b := by linarith
    gcongr
  have hcross : a * (Real.log b) ^ 2 ≤ b * (Real.log a) ^ 2 := by
    calc a * (Real.log b) ^ 2
      _ ≤ a * (u * Real.log a) ^ 2 := by gcongr
      _ = (a * u ^ 2) * (Real.log a) ^ 2 := by ring
      _ = b * (Real.log a) ^ 2 := by rw [← hba]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

private theorem sub_div_log_sq_mono {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
    a - a / (5 * (Real.log a) ^ 2) ≤ b - b / (5 * (Real.log b) ^ 2) := by
  have hla : 2 ≤ Real.log a := two_le_log ha
  have hlb : 2 ≤ Real.log b := two_le_log (ha.trans hab)
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) (by linarith)
  have hden : 1 ≤ 5 * (Real.log a) ^ 2 := by nlinarith
  have hb0 : 0 ≤ b := by linarith
  have hdiv : b / (5 * (Real.log b) ^ 2) ≤ b / (5 * (Real.log a) ^ 2) := by
    gcongr
  have hdiff : (b - a) / (5 * (Real.log a) ^ 2) ≤ b - a := div_le_self (by linarith) hden
  rw [sub_div] at hdiff
  linarith

/-- Upper bound for Chebyshev's theta function on natural numbers `n ≥ 3594641` with cleared denominators. -/
def H1 : Prop :=
  ∀ n : ℕ, 3594641 ≤ n → 5 * (Real.log (n : ℝ)) ^ 2 * (Chebyshev.theta n - n) ≤ n

/-- Lower bound for Chebyshev's theta function on `[n, n+1)` for natural numbers `n ≥ 3594641` with cleared denominators. -/
def H2 : Prop :=
  ∀ n : ℕ, 3594641 ≤ n →
    5 * (Real.log ((n : ℝ) + 1)) ^ 2 * (((n : ℝ) + 1) - Chebyshev.theta n) ≤ (n : ℝ) + 1

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R2.H2 := by
  intro h_upper h_lower x hx
  let n : ℕ := ⌊x⌋₊
  have hn : 3594641 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn8 : (8 : ℝ) ≤ n := by
    have : (8 : ℝ) ≤ 3594641 := by norm_num
    exact this.trans (by exact_mod_cast hn)
  have htheta : Chebyshev.theta x = Chebyshev.theta n := Chebyshev.theta_eq_theta_coe_floor x
  have hlog_n : 2 ≤ Real.log (n : ℝ) := two_le_log hn8
  have hlog_n1 : 2 ≤ Real.log ((n : ℝ) + 1) := two_le_log (by linarith)
  have hub : Chebyshev.theta x - x ≤ x / (5 * (Real.log x) ^ 2) := by
    have h1 : Chebyshev.theta n - n ≤ (n : ℝ) / (5 * (Real.log (n : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [h_upper n hn]
    have h2 : (n : ℝ) / (5 * (Real.log (n : ℝ)) ^ 2) ≤ x / (5 * (Real.log x) ^ 2) :=
      div_log_sq_mono hn8 hnx
    rw [htheta]
    linarith
  have hlb : -(x / (5 * (Real.log x) ^ 2)) ≤ Chebyshev.theta x - x := by
    have h1 : ((n : ℝ) + 1) - Chebyshev.theta n ≤ ((n : ℝ) + 1) / (5 * (Real.log ((n : ℝ) + 1)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [h_lower n hn]
    have hx8 : (8 : ℝ) ≤ x := hn8.trans hnx
    have h2 : x - x / (5 * (Real.log x) ^ 2) ≤
        ((n : ℝ) + 1) - ((n : ℝ) + 1) / (5 * (Real.log ((n : ℝ) + 1)) ^ 2) :=
      sub_div_log_sq_mono hx8 hxn1.le
    rw [htheta]
    linarith
  exact abs_le.mpr ⟨hlb, hub⟩

end OMA.R_OeisA195441_conjecture_R2_H2_R1

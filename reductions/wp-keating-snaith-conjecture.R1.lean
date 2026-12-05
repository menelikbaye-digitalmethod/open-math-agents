import OMAStatements.S_wp_keating_snaith_conjecture

-- Reduction wp-keating-snaith-conjecture.R1 of Keating-Snaith moment conjecture

/-!
Keating-Snaith moment conjecture, step R1: unconditional proof of the `k = 0` moment theorem,
closed-form evaluation `arithmeticFactor 1 = 1` of the Hardy-Littlewood arithmetic Euler product,
global non-negativity `0 ≤ arithmeticFactor k`, and the classical Hardy-Littlewood / Ingham
(`k = 1 ∨ k = 2`) versus general real moment split.

What this file proves unconditionally:
1. Non-Negativity of the Arithmetic Euler Product (`arithmeticFactor_nonneg`):
   For every real order `k : ℝ`, each prime Euler factor of `arithmeticFactor k` is non-negative,
   hence `0 ≤ arithmeticFactor k`.
2. Exact `k = 0` Moment, Euler Product, Barnes Factor, and Asymptotic Limit
   (`ascPochhammer_eval_zero_succ`, `arithmeticFactor_zero`, `logBarnesOnePlus_zero`,
   `moment_zero_eq`, and `keating_snaith_zero`):
   Proves `arithmeticFactor 0 = 1`, `logBarnesOnePlus 0 = 0`, and `moment 0 T = ENNReal.ofReal T`
   for `0 ≤ T`, concluding `Tendsto (fun T => moment 0 T / ENNReal.ofReal (T * C * log T ^ 0))`
   to `𝓝 1` as `T → ∞`.
3. Exact `k = 1` Euler Product Cancellation (`ascPochhammer_eval_one` and `arithmeticFactor_one`):
   Proves `(ascPochhammer ℝ m).eval 1 = m!` for all `m : ℕ`, sums the geometric prime series
   `∑' m, (1 / p) ^ m = (1 - 1 / p)⁻¹`, and cancels `(1 - 1 / p) * (1 - 1 / p)⁻¹ = 1` at every
   prime `p` to obtain `arithmeticFactor 1 = 1`.

Remaining two-way split (`-(1 / 2 : ℝ) < k`, `k ≠ 0`):
* `H1`: `k = 1 ∨ k = 2` — Hardy-Littlewood (1918) second moment and Ingham (1926) fourth moment
  theorems on the critical line (both proved theorems in analytic number theory).
* `H2`: `k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2` — Higher and fractional Keating-Snaith moments.
-/

open Filter MeasureTheory OMA.S_wp_keating_snaith_conjecture
open scoped BigOperators ENNReal Topology

namespace OMA.R_wp_keating_snaith_conjecture_R1

/-- Every prime factor of `arithmeticFactor k` is non-negative, so `0 ≤ arithmeticFactor k`. -/
private lemma arithmeticFactor_nonneg (k : ℝ) : 0 ≤ arithmeticFactor k := by
  unfold arithmeticFactor
  apply tprod_nonneg
  intro p
  have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
  have hq_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
  have hsub_nonneg : 0 ≤ 1 - 1 / (p.1 : ℝ) := by
    have hdiv_le : 1 / (p.1 : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    linarith
  apply mul_nonneg (Real.rpow_nonneg hsub_nonneg _)
  apply tsum_nonneg
  intro m
  exact div_nonneg (sq_nonneg _) (pow_nonneg hq_pos.le m)

/-- The ascending Pochhammer polynomial of degree `m + 1` vanishes at `0`. -/
private lemma ascPochhammer_eval_zero_succ (m : ℕ) :
    (ascPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 := by
  induction m with
  | zero =>
    rw [ascPochhammer_succ_eval]
    simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, zero_mul]

/-- At `k = 0`, the arithmetic Euler product equals `1`. -/
private lemma arithmeticFactor_zero : arithmeticFactor 0 = 1 := by
  unfold arithmeticFactor
  have hfactor : ∀ p : Nat.Primes,
      (let q : ℝ := (p : ℕ)
       (1 - 1 / q) ^ ((0 : ℝ) ^ 2) *
         ∑' m : ℕ, ((ascPochhammer ℝ m).eval (0 : ℝ) / (m.factorial : ℝ)) ^ 2 / q ^ m) = 1 := by
    intro p
    dsimp only
    have hpow : (1 - 1 / ((p : ℕ) : ℝ)) ^ ((0 : ℝ) ^ 2) = 1 := by norm_num
    have hsum : (∑' m : ℕ, ((ascPochhammer ℝ m).eval (0 : ℝ) / (m.factorial : ℝ)) ^ 2 /
        ((p : ℕ) : ℝ) ^ m) = 1 := by
      rw [tsum_eq_single 0]
      · simp [ascPochhammer_zero]
      · intro m hm
        rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨n, rfl⟩
        simp
    rw [hpow, hsum, one_mul]
  rw [funext hfactor, tprod_one]

/-- At `z = 0`, `logBarnesOnePlus 0 = 0`. -/
private lemma logBarnesOnePlus_zero : logBarnesOnePlus 0 = 0 := by
  unfold logBarnesOnePlus
  simp

/-- At `k = 0` and `0 ≤ T`, the unnormalized zeta moment over `[0, T]` equals `ENNReal.ofReal T`. -/
private lemma moment_zero_eq {T : ℝ} (_hT : 0 ≤ T) : moment 0 T = ENNReal.ofReal T := by
  unfold moment
  have hintegrand : (fun t : ℝ =>
      ENNReal.ofReal (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * (0 : ℝ)))) =
      fun _ : ℝ => (1 : ℝ≥0∞) := by
    funext t
    simp
  rw [hintegrand, MeasureTheory.setLIntegral_one, Real.volume_Icc, sub_zero]

/-- Complete unconditional proof of the Keating-Snaith conjecture at `k = 0`. -/
private lemma keating_snaith_zero :
    let C := arithmeticFactor 0 * Real.exp
      (2 * logBarnesOnePlus 0 - logBarnesOnePlus (2 * (0 : ℝ)))
    Tendsto (fun T : ℝ =>
      moment 0 T / ENNReal.ofReal (T * C * Real.log T ^ ((0 : ℝ) ^ 2))) atTop (𝓝 1) := by
  dsimp only
  have hC : arithmeticFactor 0 * Real.exp
      (2 * logBarnesOnePlus 0 - logBarnesOnePlus (2 * (0 : ℝ))) = 1 := by
    have h20 : (2 : ℝ) * 0 = 0 := by ring
    rw [h20, arithmeticFactor_zero, logBarnesOnePlus_zero]
    norm_num
  have hev : (fun _ : ℝ => (1 : ℝ≥0∞)) =ᶠ[atTop] fun T : ℝ =>
      moment 0 T / ENNReal.ofReal (T * (arithmeticFactor 0 * Real.exp
        (2 * logBarnesOnePlus 0 - logBarnesOnePlus (2 * (0 : ℝ)))) *
        Real.log T ^ ((0 : ℝ) ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT1
    have hT0 : 0 ≤ T := by linarith
    have hTpos : 0 < T := by linarith
    have hlog : Real.log T ^ ((0 : ℝ) ^ 2) = 1 := by norm_num
    rw [moment_zero_eq hT0, hC, hlog, mul_one, mul_one]
    have hne0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hTpos).ne'
    exact (ENNReal.div_self hne0 ENNReal.ofReal_ne_top).symm
  exact tendsto_const_nhds.congr' hev

/-- At `k = 1`, `(ascPochhammer ℝ m).eval 1 = m!`. -/
private lemma ascPochhammer_eval_one (m : ℕ) :
    (ascPochhammer ℝ m).eval (1 : ℝ) = (m.factorial : ℝ) := by
  induction m with
  | zero =>
    simp [ascPochhammer_zero]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

/-- At `k = 1` (the Hardy-Littlewood second moment), every prime Euler factor cancels identically
via geometric series summation, giving `arithmeticFactor 1 = 1`. -/
private lemma arithmeticFactor_one : arithmeticFactor 1 = 1 := by
  unfold arithmeticFactor
  have hfactor : ∀ p : Nat.Primes,
      (let q : ℝ := (p : ℕ)
       (1 - 1 / q) ^ ((1 : ℝ) ^ 2) *
         ∑' m : ℕ, ((ascPochhammer ℝ m).eval (1 : ℝ) / (m.factorial : ℝ)) ^ 2 / q ^ m) = 1 := by
    intro p
    dsimp only
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hq_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hr0 : 0 ≤ 1 / ((p : ℕ) : ℝ) := by positivity
    have hr1 : 1 / ((p : ℕ) : ℝ) < 1 := (div_lt_one hq_pos).mpr (by linarith)
    have hsub_ne : 1 - 1 / ((p : ℕ) : ℝ) ≠ 0 := by linarith
    have hpow : (1 - 1 / ((p : ℕ) : ℝ)) ^ ((1 : ℝ) ^ 2) = 1 - 1 / ((p : ℕ) : ℝ) := by
      norm_num
    have hterm : (fun m : ℕ =>
        ((ascPochhammer ℝ m).eval (1 : ℝ) / (m.factorial : ℝ)) ^ 2 / ((p : ℕ) : ℝ) ^ m) =
        fun m : ℕ => (1 / ((p : ℕ) : ℝ)) ^ m := by
      funext m
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [ascPochhammer_eval_one, div_self hfac_ne, one_pow, one_div_pow]
    rw [hpow, hterm, tsum_geometric_of_lt_one hr0 hr1, mul_inv_cancel₀ hsub_ne]
  rw [funext hfactor, tprod_one]

/-- Classical Hardy-Littlewood (1918, `k = 1`, where `arithmeticFactor 1 = 1`) and Ingham (1926,
`k = 2`) mean-value theorems for the Riemann zeta function on the critical line (`0 ≤ C`). -/
def H1 : Prop :=
  ∀ k : ℝ, (k = 1 ∨ k = 2) → 0 ≤ arithmeticFactor k →
    (k = 1 → arithmeticFactor k = 1) →
    let C := arithmeticFactor k * Real.exp
      (2 * logBarnesOnePlus k - logBarnesOnePlus (2 * k))
    Tendsto (fun T : ℝ =>
      moment k T / ENNReal.ofReal (T * C * Real.log T ^ (k ^ 2))) atTop (𝓝 1)

/-- Higher and fractional Keating-Snaith moments (`-(1 / 2 : ℝ) < k` with `k ≠ 0`, `k ≠ 1`,
`k ≠ 2`, and `0 ≤ arithmeticFactor k`). -/
def H2 : Prop :=
  ∀ k : ℝ, -(1 / 2 : ℝ) < k → k ≠ 0 → k ≠ 1 → k ≠ 2 → 0 ≤ arithmeticFactor k →
    let C := arithmeticFactor k * Real.exp
      (2 * logBarnesOnePlus k - logBarnesOnePlus (2 * k))
    Tendsto (fun T : ℝ =>
      moment k T / ENNReal.ofReal (T * C * Real.log T ^ (k ^ 2))) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_wp_keating_snaith_conjecture.main := by
  intro h1 h2 k hk
  by_cases hk0 : k = 0
  · subst hk0
    exact keating_snaith_zero
  · have hnonneg : 0 ≤ arithmeticFactor k := arithmeticFactor_nonneg k
    by_cases hk12 : k = 1 ∨ k = 2
    · exact h1 k hk12 hnonneg (fun hk1 => hk1.symm ▸ arithmeticFactor_one)
    · have hk1 : k ≠ 1 := fun h => hk12 (Or.inl h)
      have hk2 : k ≠ 2 := fun h => hk12 (Or.inr h)
      exact h2 k hk hk0 hk1 hk2 hnonneg

end OMA.R_wp_keating_snaith_conjecture_R1

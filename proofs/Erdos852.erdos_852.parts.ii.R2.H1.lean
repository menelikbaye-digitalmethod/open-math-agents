import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of `Erdos852.erdos_852.parts.ii.R2.H1`

We bridge the integer binary-logarithm bound `j * H ≤ Nat.log 2 x` to the real bound
`H ≤ ε * Real.log x`. Given `ε > 0`, we pick `j = ⌈4 / ε⌉₊ + 1` and for `x ≥ max 3 X`
set `m = ⌈x⌉₊`, noting `2 ^ Nat.log 2 m ≤ m < x + 1 ≤ x ^ 2` and `1 / 2 ≤ Real.log 2`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R2.H1 := by
  intro hcore ε hε
  let j : ℕ := ⌈4 / ε⌉₊ + 1
  have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
  have hj_ge : 4 / ε ≤ (j : ℝ) := by
    have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil (4 / ε)
    have h2 : (⌈4 / ε⌉₊ : ℝ) ≤ (j : ℝ) := by
      dsimp only [j]
      push_cast
      linarith
    exact h1.trans h2
  obtain ⟨X, hX⟩ := hcore j hj1
  refine eventually_atTop.mpr ⟨max 3 (X : ℝ), fun x hx n hnx H hrun => ?_⟩
  have hx3 : 3 ≤ x := (le_max_left 3 (X : ℝ)).trans hx
  have hxX : (X : ℝ) ≤ x := (le_max_right 3 (X : ℝ)).trans hx
  let m : ℕ := ⌈x⌉₊
  have hx_le_m : x ≤ (m : ℝ) := Nat.le_ceil x
  have hXm : X ≤ m := by
    exact_mod_cast hxX.trans hx_le_m
  have hnm : n < m := by
    exact_mod_cast hnx.trans_le hx_le_m
  have hcore_bound : j * H ≤ Nat.log 2 m := hX m hXm n hnm H hrun
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hx_le_m
    linarith
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hm0
  have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm_le_sq : (m : ℝ) ≤ x ^ 2 := by nlinarith
  have hlog_pow : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (x ^ 2) :=
    Real.log_le_log (by positivity) (hpow.trans hm_le_sq)
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  simp only [Nat.cast_ofNat] at hlog_pow
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_bound : (Nat.log 2 m : ℝ) ≤ 4 * Real.log x := by
    have hmul : (Nat.log 2 m : ℝ) * (1 / 2) ≤ (Nat.log 2 m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith
  have hjH_real : (j : ℝ) * (H : ℝ) ≤ (Nat.log 2 m : ℝ) := by
    exact_mod_cast hcore_bound
  have h4H : (4 / ε) * (H : ℝ) ≤ 4 * Real.log x :=
    (mul_le_mul_of_nonneg_right hj_ge (Nat.cast_nonneg H)).trans (hjH_real.trans hlog_bound)
  have hmul := mul_le_mul_of_nonneg_left h4H hε.le
  rw [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at hmul
  have hrhs : ε * (4 * Real.log x) = 4 * (ε * Real.log x) := by ring
  rw [hrhs] at hmul
  linarith

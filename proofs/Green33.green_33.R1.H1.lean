import OMAReductions.R_Green33_green_33_R1
import Mathlib

open Filter
open scoped Pointwise

theorem OMA.solution : OMA.R_Green33_green_33_R1.H1 := by
  intro h2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rw [frequently_atTop]
  intro a
  obtain ⟨q, hq, A, hA, hb⟩ := h2 (k + 1) (Nat.succ_pos k) (a : ℕ)
  refine ⟨q, PNat.coe_le_coe _ _ |>.mp hq, A, hA, ?_⟩
  have hq0 : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hbR : ((k : ℝ) + 1) * |(A.card : ℝ) ^ 2 - 2 * ((q : ℕ) : ℝ)| ≤ ((q : ℕ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hb
    push_cast at this
    exact this
  set c : ℝ := (A.card : ℝ) with hc
  set qr : ℝ := ((q : ℕ) : ℝ) with hqr
  set x : ℝ := c / Real.sqrt qr with hx
  set s : ℝ := Real.sqrt 2 with hs
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx2 : x ^ 2 = c ^ 2 / qr := by rw [hx, div_pow, Real.sq_sqrt hq0.le]
  have hprod : (x - s) * (x + s) = (c ^ 2 - 2 * qr) / qr := by
    rw [show (x - s) * (x + s) = x ^ 2 - s ^ 2 by ring, hx2, hs2, sub_div, mul_div_assoc,
      div_self hq0.ne', mul_one]
  have key : |x - s| * (x + s) = |c ^ 2 - 2 * qr| / qr := by
    have hxs : 0 ≤ x + s := by linarith
    rw [← abs_of_nonneg hxs, ← abs_mul, hprod, abs_div, abs_of_pos hq0]
  have hbound : |c ^ 2 - 2 * qr| / qr ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hq0 (by positivity)]
    linarith
  have habs : 0 ≤ |x - s| := abs_nonneg _
  have h1 : |x - s| ≤ |x - s| * (x + s) := by
    have : 1 ≤ x + s := by linarith
    nlinarith
  calc |x - s| ≤ |x - s| * (x + s) := h1
    _ = |c ^ 2 - 2 * qr| / qr := key
    _ ≤ 1 / ((k : ℝ) + 1) := hbound
    _ < ε := hk

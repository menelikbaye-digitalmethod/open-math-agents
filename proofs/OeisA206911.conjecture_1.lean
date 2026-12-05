import FormalConjectures.OEIS.«206911»

/-! Bounds for successive harmonic ranks via decreasing normalized exponentials. -/

-- SPDX-License-Identifier: Apache-2.0
-- Original proof: Genbox; preceding shorter proof: joshuadc11.

open OeisA206911 Real

theorem OMA.solution : type_of% @OeisA206911.conjecture_1 := by
  intro n hn
  by_cases hsmall : n < 5
  · interval_cases n <;> norm_num [diff, a_1, a_2, a_3, a_4, a_5]
  let E (k : ℕ) := exp (harmonic k : ℝ)
  have upper {j k : ℕ} (hj : 0 < j) (h : j ≤ k) : E k / k ≤ E j / j := by
    have hk := hj.trans_le h
    simpa only [E, eulerMascheroniSeq', if_neg hj.ne', if_neg hk.ne', exp_sub,
      exp_log (Nat.cast_pos.mpr hj), exp_log (Nat.cast_pos.mpr hk)] using
      exp_le_exp.mpr (strictAnti_eulerMascheroniSeq'.antitone h)
  have base : E 5 ≤ 10 := by
    have ha := a_5
    change 5 + (⌊E 5 - 1⌋).toNat = 13 at ha
    have hf : ⌊E 5 - 1⌋ ≤ 8 := by omega
    have h := (sub_lt_iff_lt_add).mp (Int.floor_le_iff.mp hf)
    norm_num at h
    exact h.le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr : E n / n ≤ 2 :=
    (upper (by decide : 0 < 5) (by omega : 5 ≤ n)).trans (by linarith only [base])
  have hhi : E (n + 1) ≤ E n + 2 := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < ↑(n + 1))).mp (upper hn (Nat.le_succ n))
    rw [Nat.cast_add_one, mul_add, div_mul_cancel₀ _ hn'.ne', mul_one] at h
    linarith
  have low (k : ℕ) : (k : ℝ) + 1 ≤ E k := by
    rw [← exp_log (by positivity : (0 : ℝ) < k + 1)]
    exact exp_le_exp.mpr (by simpa only [Nat.cast_add_one] using log_add_one_le_harmonic k)
  have hlo : E n + 1 ≤ E (n + 1) := by
    have h := mul_le_mul (low n) (show ((n : ℝ) + 1)⁻¹ ≤ exp ((n + 1 : ℝ)⁻¹) - 1 by
      linarith [add_one_le_exp ((n + 1 : ℝ)⁻¹)]) (by positivity) (by linarith [low n])
    rw [mul_inv_cancel₀ (by positivity)] at h
    have step : E (n + 1) = E n * exp ((n + 1 : ℝ)⁻¹) := by
      simp [E, harmonic_succ, exp_add]
    nlinarith only [h, step]
  have fl : ⌊E n - 1⌋ + 1 ≤ ⌊E (n + 1) - 1⌋ :=
    Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (E n - 1)])
  have fu : ⌊E (n + 1) - 1⌋ ≤ ⌊E n - 1⌋ + 2 :=
    Int.floor_le_iff.mpr (by push_cast; linarith [Int.lt_floor_add_one (E n - 1)])
  have fn (k : ℕ) : 0 ≤ ⌊E k - 1⌋ :=
    Int.floor_nonneg.mpr (by linarith [low k, Nat.cast_nonneg (α := ℝ) k])
  dsimp only [E] at fl fu fn
  unfold diff a; push_cast
  rw [Int.toNat_of_nonneg (fn (n + 1)), Int.toNat_of_nonneg (fn n)]
  omega

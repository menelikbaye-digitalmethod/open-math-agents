import OMAStatements.S_oeis_a338020

open OMA.S_oeis_a338020 Real

theorem B (n : ℕ) (hn : 1 ≤ n) : π * (2 * n - 1) - 1 ≤ a n ∧ a n < π * (2 * n - 1) + 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : (0 : ℝ) ≤ (n - 1) ^ 2 * π := by positivity
  have e : a n = (Finset.Ioo ⌊((n : ℝ) - 1) ^ 2 * π⌋₊ ⌈(n : ℝ) ^ 2 * π⌉₊).card := by
    rw [a, ← Set.ncard_coe_finset]; congr; ext
    rw [Finset.mem_val, Finset.mem_Ioo, lt_sqrt (by linarith), sqrt_lt' (by linarith), lt_div_iff₀ pi_pos,
      div_lt_iff₀ pi_pos, Nat.floor_lt hv, Nat.lt_ceil]
    exact ⟨And.right, fun h => ⟨by exact_mod_cast hv.trans_lt h.1, h⟩⟩
  have := Nat.floor_le hv
  have := Nat.lt_floor_add_one ((n - 1) ^ 2 * π)
  have := Nat.le_ceil ((n : ℝ) ^ 2 * π)
  have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ n ^ 2 * π)
  have : ⌊((n : ℝ) - 1) ^ 2 * π⌋₊ < ⌈(n : ℝ) ^ 2 * π⌉₊ := (Nat.floor_lt hv).2 (by nlinarith [pi_pos])
  rw [e, Nat.card_Ioo, Nat.sub_sub, Nat.cast_sub this]
  push_cast
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a338020.main := by
  intro k hk
  have := pi_gt_three
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨_, _⟩ := B k (by omega)
  obtain ⟨_, _⟩ := B (k + 1) (by omega)
  obtain ⟨_, _⟩ := B (k + 2) (by omega)
  push_cast at *
  have h : (0 : ℝ) < a k ∧ (a k : ℝ) < a (k + 1) ∧ (a (k + 1) : ℝ) < a (k + 2) ∧
      (a (k + 2) : ℝ) < a k + a (k + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  norm_cast at h
  omega

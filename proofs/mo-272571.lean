import OMAStatements.S_mo_272571
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_272571.main := by
  intro B ρ z hB hρ _ hz0 hz1 hroot
  have hz : 0 < z := by
    by_contra! h
    have hz' : z = 0 := le_antisymm h hz0
    simp [hz', zero_pow (Nat.succ_ne_zero B)] at hroot
    linarith
  let S (n : ℕ) := ∑ i ∈ range n, z ^ i
  let T (n : ℕ) := ∑ i ∈ range n, (i : ℝ) * z ^ i
  let P (n : ℕ) := ((n : ℝ) - 1) * S n - 3 * T n + (n : ℝ) * (2 * n + 1) * z ^ n
  have hS (n : ℕ) : S (n + 1) = S n + z ^ n := sum_range_succ _ _
  have hT (n : ℕ) : T (n + 1) = T n + (n : ℝ) * z ^ n := sum_range_succ _ _
  have hSshift (n : ℕ) : S (n + 1) = 1 + z * S n := by
    change (∑ i ∈ range (n + 1), z ^ i) = 1 + z * ∑ i ∈ range n, z ^ i
    rw [sum_range_succ', mul_sum, add_comm 1]
    simp only [pow_succ', pow_zero]
  have hTshift (n : ℕ) : T (n + 1) = z * (T n + S n) := by
    change (∑ i ∈ range (n + 1), (i : ℝ) * z ^ i) =
      z * ((∑ i ∈ range n, (i : ℝ) * z ^ i) + ∑ i ∈ range n, z ^ i)
    rw [sum_range_succ', ← sum_add_distrib, mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro i _
    push_cast
    rw [pow_succ]
    ring
  have hpair (n : ℕ) : 2 * (z * S n) ≤ (n : ℝ) * (1 + z ^ (n + 1)) := by
    have hshift : z * S n = ∑ i ∈ range n, z ^ (i + 1) := by
      simp only [S, mul_sum, pow_succ' z]
    have hreflect : (∑ i ∈ range n, z ^ (n - i)) = ∑ i ∈ range n, z ^ (i + 1) := by
      calc
        _ = ∑ i ∈ range n, z ^ ((n - 1 - i) + 1) := by
          apply sum_congr rfl
          intro i hi
          have hi' := mem_range.mp hi
          congr 1
          omega
        _ = _ := sum_range_reflect (fun i => z ^ (i + 1)) n
    rw [hshift, two_mul]
    nth_rw 2 [← hreflect]
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ range n, (1 + z ^ (n + 1)) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have hsplit : i + 1 + (n - i) = n + 1 := by omega
        have hprod := mul_nonneg
          (sub_nonneg.mpr (pow_le_one₀ (n := i + 1) hz0 hz1.le))
          (sub_nonneg.mpr (pow_le_one₀ (n := n - i) hz0 hz1.le))
        have hpow := pow_add z (i + 1) (n - i)
        rw [hsplit] at hpow
        nlinarith only [hprod, hpow]
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  have hP (n : ℕ) : 0 ≤ P n ∧ (0 < n → 0 < P n) := by
    induction n with
    | zero => simp [P, S, T]
    | succ n ih =>
      have hrec : P (n + 1) = z * P n + (n : ℝ) - 2 * (z * S n) +
          (4 * (n : ℝ) + 3) * z ^ (n + 1) := by
        simp only [P, hSshift, hTshift, Nat.cast_add, Nat.cast_one, pow_succ z n]
        ring
      have hzP := mul_nonneg hz0 ih.1
      have hgood : 0 < (3 * (n : ℝ) + 3) * z ^ (n + 1) := by positivity
      have hp := hpair n
      have hpos : 0 < P (n + 1) := by nlinarith only [hrec, hzP, hgood, hp]
      exact ⟨hpos.le, fun _ => hpos⟩
  have hweight (n : ℕ) : (1 - z) * T n = z * S n - (n : ℝ) * z ^ n := by
    induction n with
    | zero => simp [S, T]
    | succ n ih =>
      rw [hT, hS, Nat.cast_succ, pow_succ z n]
      linear_combination ih
  have hsum : S (B + 1) = ρ + 1 := by
    have hprod : S (B + 1) * (1 - z) = 1 - z ^ (B + 1) := geom_sum_mul_neg z _
    have heq : S (B + 1) * (1 - z) = (ρ + 1) * (1 - z) := by
      linear_combination hprod - hroot
    exact mul_right_cancel₀ (sub_ne_zero.mpr hz1.ne.symm) heq
  have hfactor :
      ((B : ℝ) + 1) * (2 * (B : ℝ) + 1) * z ^ B -
        ((B : ℝ) + 2) * (ρ + 1) * z -
        2 * ((B : ℝ) + 1) * ((B : ℝ) - 1) * ((ρ + 1) * z - ρ) +
        ((B : ℝ) - 1) * (ρ + 1) = (1 - z) * P B := by
    have hpow : (ρ + 1) * z - ρ = z ^ (B + 1) := by linarith only [hroot]
    rw [hpow, ← hsum, hS, pow_succ]
    dsimp only [P]
    linear_combination 3 * hweight B
  rw [hfactor]
  exact mul_pos (sub_pos.mpr hz1) ((hP B).2 hB)

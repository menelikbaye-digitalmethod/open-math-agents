import OMAReductions.R_Erdos686_erdos_686_variants_square_R2
import Mathlib

-- Step Erdos686.erdos_686.variants.square.R2.H1: hypothesis H1 of reduction Erdos686.erdos_686.variants.square.R2
-- Credit: @ehsanmok

theorem OMA.e686_prodIcc_eq (n k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (n + i) = k.factorial * (n + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    ring

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R2.H1 := by
  intro h N hN hsq
  obtain ⟨s, rfl⟩ := hsq
  have hs : 2 ≤ s := by
    by_contra hc
    interval_cases s <;> omega
  obtain ⟨k, a, b, hk, hka, hab, hc⟩ := h s hs
  refine ⟨k, hk, a - k, b - k, by omega, ?_⟩
  have e1 := OMA.e686_prodIcc_eq (a - k) k
  have e2 := OMA.e686_prodIcc_eq (b - k) k
  rw [show a - k + k = a by omega] at e1
  rw [show b - k + k = b by omega] at e2
  have hpos : 0 < a.choose k := Nat.choose_pos hka
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have q1 : (∏ i ∈ Finset.Icc 1 k, (((a - k : ℕ) : ℚ) + (i : ℚ))) = (k.factorial : ℚ) * (a.choose k : ℚ) := by
    exact_mod_cast e1
  have q2 : (∏ i ∈ Finset.Icc 1 k, (((b - k : ℕ) : ℚ) + (i : ℚ))) = (k.factorial : ℚ) * (b.choose k : ℚ) := by
    exact_mod_cast e2
  have hC : (a.choose k : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hF : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  push_cast [q1, q2, hc]
  rw [mul_div_mul_left _ _ hF, mul_div_assoc, div_self hC]
  ring

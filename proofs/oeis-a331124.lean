import OMAStatements.S_oeis_a331124
import Mathlib.Tactic

/-! Disproof: along indices n -> 4n+7 a four-term lower-bound frame for `calls` grows by 257 per three steps while n^(4/3) grows by 256, so no constant C works. -/

open OMA.S_oeis_a331124

lemma c (n : ℕ) : calls (2*n+3) = 1+calls (n+1)+calls (n+2) ∧
    calls (2*n+4) = 1+calls (n+1)+calls (n+2)+calls (n+3) := by
  rw [calls, calls.eq_1 (2*n+4)]
  grind

def F (n p q r s : ℕ) := p ≤ calls (n+1) ∧ q ≤ calls (n+2) ∧ r ≤ calls (n+3) ∧ s ≤ calls (n+4)

lemma A {n p q r s : ℕ} (h : F n p q r s) :
    F (4*n+7) (2*p+3*q+2*r) (p+2*q+2*r) (p+3*q+3*r+s) (2*q+2*r+s) := by
  grind [F, c n, c (n+1), c (2*n+2), c (2*n+3), c (2*n+4)]

lemma W (k : ℕ) : ∃ n, k ≤ n ∧ n+3 ≤ 8*(4^3)^k ∧ F n (8*257^k) (6*257^k) (9*257^k) (5*257^k) := by
  induction k with
  | zero => exact ⟨5, by grind [F, calls]⟩
  | succ k ih =>
    obtain ⟨n,a,b,h⟩ := ih
    have := A (A (A h))
    exact ⟨4*(4*(4*n+7)+7)+7, by simp only [F,pow_succ] at *; omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331124.main) := by
  rintro ⟨C,hC,N,h⟩
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1:ℝ) < 257/4^4)
  obtain ⟨n,a,b,c,-⟩ := W (N+m)
  have hi := h (n+1) (by omega)
  have e := hm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left m N))
  rify at b c hi
  rw [pow_right_comm] at b
  rw [div_pow, pow_right_comm, lt_div_iff₀ (by positivity)] at e
  have mono := Real.rpow_le_rpow (by positivity) (by linarith : (n:ℝ)+1 ≤ (2*4^(N+m))^3) (by norm_num : (0:ℝ)≤4/3)
  rw [←Real.rpow_natCast_mul (by positivity)] at mono
  norm_num at mono
  linarith [mul_le_mul_of_nonneg_left mono hC.le]

import OMAReductions.R_oeis_a248183_R1
import Mathlib

-- Credit: @eltociear
-- The tail telescopes: tail k = 1/(2(k+1)(k+2)), so the condition is n² < 2(k+1)(k+2). With
-- s = isqrt(2n²+4) and p = (s-1)/2 we have s ≤ 2p+2, hence (2p+3)² ≥ (s+1)² > 2n²+4, i.e.
-- 8(p+1)(p+2) = 2(2p+3)² - 2 > 4n²; and n ≥ 2 gives s ≥ 3, so p ≥ 1.

namespace EltQ_oeis_a248183_R1_H1

open OMA.S_oeis_a248183

theorem tail_eq : ∀ k : ℕ, tail k = 1 / (2 * ((k : ℚ) + 1) * ((k : ℚ) + 2))
  | 0 => by simp [tail]; norm_num
  | k + 1 => by
    have ih := tail_eq k
    unfold tail at ih ⊢
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    push_cast
    field_simp
    ring

theorem tail_lt_iff (k n : ℕ) (hn : 0 < n) :
    tail k < 1 / (n : ℚ) ^ 2 ↔ n ^ 2 < 2 * (k + 1) * (k + 2) := by
  rw [tail_eq, div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem sq_bounds (n : ℕ) :
    2 * proposal n + 1 ≤ Nat.sqrt (2 * n ^ 2 + 4) ∧ Nat.sqrt (2 * n ^ 2 + 4) ≤ 2 * proposal n + 2 ∧
    Nat.sqrt (2 * n ^ 2 + 4) * Nat.sqrt (2 * n ^ 2 + 4) ≤ 2 * n ^ 2 + 4 ∧
    2 * n ^ 2 + 4 < (Nat.sqrt (2 * n ^ 2 + 4) + 1) * (Nat.sqrt (2 * n ^ 2 + 4) + 1) := by
  have h1 := Nat.sqrt_le (2 * n ^ 2 + 4)
  have h2 := Nat.lt_succ_sqrt (2 * n ^ 2 + 4)
  have h3 : 1 ≤ Nat.sqrt (2 * n ^ 2 + 4) := Nat.le_sqrt.mpr (by nlinarith)
  unfold proposal
  refine ⟨by omega, by omega, h1, h2⟩

theorem key : ∀ n : ℕ, 1 < n → (proposal n) ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℚ)^2} := by
  intro n hn
  obtain ⟨b1, b2, b3, b4⟩ := sq_bounds n
  have h3 : 3 ≤ Nat.sqrt (2 * n ^ 2 + 4) := Nat.le_sqrt.mpr (by nlinarith)
  refine ⟨by omega, (tail_lt_iff _ _ (by omega)).mpr ?_⟩
  set s := Nat.sqrt (2 * n ^ 2 + 4)
  set p := proposal n
  have : s + 1 ≤ 2 * p + 3 := by omega
  have : (s + 1) * (s + 1) ≤ (2 * p + 3) * (2 * p + 3) := Nat.mul_le_mul this this
  nlinarith

end EltQ_oeis_a248183_R1_H1

theorem OMA.solution : OMA.R_oeis_a248183_R1.H1 := EltQ_oeis_a248183_R1_H1.key

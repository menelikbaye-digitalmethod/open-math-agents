import OMAReductions.R_oeis_a248183_R1
import Mathlib

-- Credit: @eltociear
-- The tail telescopes: tail k = 1/(2(k+1)(k+2)), so m is in the set iff n² < 2(m+1)(m+2). With
-- s = isqrt(2n²+4) and p = (s-1)/2 we have 2p+1 ≤ s, so 8p(p+1) = 2(2p+1)² - 2 ≤ 2s² - 2 ≤ 4n² + 6,
-- i.e. 2p(p+1) ≤ n² + 1; equality is impossible mod 4 (2p(p+1) ≡ 0, n²+1 ≢ 0), so 2p(p+1) ≤ n².
-- If m < p then 2(m+1)(m+2) ≤ 2p(p+1) ≤ n², contradiction.

namespace EltQ_oeis_a248183_R1_H2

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

theorem key : ∀ n : ℕ, 1 < n → ∀ m ∈ {k : ℕ | 0 < k ∧ tail k < 1/(n : ℚ)^2}, (proposal n) ≤ m := by
  intro n hn m ⟨_, hm⟩
  have hm' := (tail_lt_iff m n (by omega)).mp hm
  have hn4 : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> ring_nf <;> omega
  have hp2 : ∀ q : ℕ, 2 * q * (q + 1) % 4 = 0 := by
    intro q
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self q
    have : 2 * q * (q + 1) = 2 * (q * (q + 1)) := by ring
    omega
  obtain ⟨b1, b2, b3, b4⟩ := sq_bounds n
  have hA : (2 * proposal n + 1) * (2 * proposal n + 1) ≤
      Nat.sqrt (2 * n ^ 2 + 4) * Nat.sqrt (2 * n ^ 2 + 4) := Nat.mul_le_mul b1 b1
  have hB : 2 * proposal n * (proposal n + 1) ≤ n ^ 2 + 1 := by nlinarith
  have hC := hp2 (proposal n)
  have hD : 2 * proposal n * (proposal n + 1) ≤ n ^ 2 := by omega
  by_contra hlt
  push Not at hlt
  have hE : (m + 1) * (m + 2) ≤ proposal n * (proposal n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : 2 * (m + 1) * (m + 2) = 2 * ((m + 1) * (m + 2)) := by ring
  have e2 : 2 * proposal n * (proposal n + 1) = 2 * (proposal n * (proposal n + 1)) := by ring
  omega

end EltQ_oeis_a248183_R1_H2

theorem OMA.solution : OMA.R_oeis_a248183_R1.H2 := EltQ_oeis_a248183_R1_H2.key

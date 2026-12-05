import OMAStatements.S_oeis_a321002
import Mathlib

/-!
Proof of the formula of OEIS A321002: the sum of A175046(i) over 2^n ≤ i < 2^(n+1) is 3 for n = 0
and 20·6^(n-1) - 2^(n-1) for n ≥ 1.

Method: writing i = 2j + b (j ≥ 1), lengthening runs gives A175046(2j + b) = b + 2·A175046(j) when b
equals the last bit of j and 3b + 4·A175046(j) otherwise. Pairing 2j with 2j + 1, the block sums
satisfy T(n + 1) = 6·T(n) + 2^(n+1) for n ≥ 1, with T(0) = 3 and T(1) = 19.
-/

namespace OMA.Helpers_a321002

open Finset OMA.S_oeis_a321002

theorem V_step (j b : ℕ) (hj : 1 ≤ j) (hb : b < 2) :
    A175046 (2 * j + b) = if b = j % 2 then b + 2 * A175046 j else 3 * b + 4 * A175046 j := by
  unfold A175046
  have h1 : Nat.digits 2 (2 * j + b) = b :: Nat.digits 2 j := by
    rw [Nat.digits_def' (by norm_num) (by omega), show (2 * j + b) % 2 = b by omega,
      show (2 * j + b) / 2 = j by omega]
  have h2 : Nat.digits 2 j = (j % 2) :: Nat.digits 2 (j / 2) := Nat.digits_def' (by norm_num) (by omega)
  rw [h1, h2, extRuns]
  split_ifs <;> simp [Nat.ofDigits_cons] <;> ring

theorem pair_sum (f : ℕ → ℕ) (a : ℕ) : ∀ k : ℕ,
    ∑ i ∈ Ico (2 * a) (2 * (a + k)), f i = ∑ j ∈ Ico a (a + k), (f (2 * j) + f (2 * j + 1)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (a + (k + 1)) = (2 * (a + k) + 1) + 1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, show a + (k + 1) = (a + k) + 1 by ring, sum_Ico_succ_top (by omega)]
    ring

theorem block_split (n : ℕ) :
    ∑ i ∈ Ico (2 ^ (n + 1)) (2 ^ (n + 2)), A175046 i =
      ∑ j ∈ Ico (2 ^ n) (2 ^ (n + 1)), (A175046 (2 * j) + A175046 (2 * j + 1)) := by
  have := pair_sum A175046 (2 ^ n) (2 ^ n)
  rw [show 2 * 2 ^ n = 2 ^ (n + 1) by ring, show 2 * (2 ^ n + 2 ^ n) = 2 ^ (n + 2) by ring,
    show 2 ^ n + 2 ^ n = 2 ^ (n + 1) by ring] at this
  exact this

theorem T_succ (n : ℕ) :
    ∑ i ∈ Ico (2 ^ (n + 1)) (2 ^ (n + 2)), A175046 i =
      6 * ∑ j ∈ Ico (2 ^ n) (2 ^ (n + 1)), A175046 j +
        ∑ j ∈ Ico (2 ^ n) (2 ^ (n + 1)), (if j % 2 = 0 then 3 else 1) := by
  rw [block_split, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_Ico] at hj
  have hj1 : 1 ≤ j := le_trans (Nat.one_le_two_pow) hj.1
  have e0 := V_step j 0 hj1 (by norm_num)
  have e1 := V_step j 1 hj1 (by norm_num)
  simp only [add_zero, mul_zero, zero_add] at e0 e1
  rw [e0, e1]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> ring

theorem parity_sum (n : ℕ) :
    ∑ j ∈ Ico (2 ^ (n + 1)) (2 ^ (n + 2)), (if j % 2 = 0 then 3 else 1) = 2 ^ (n + 2) := by
  have := pair_sum (fun j => if j % 2 = 0 then 3 else 1) (2 ^ n) (2 ^ n)
  rw [show 2 * 2 ^ n = 2 ^ (n + 1) by ring, show 2 * (2 ^ n + 2 ^ n) = 2 ^ (n + 2) by ring,
    show 2 ^ n + 2 ^ n = 2 ^ (n + 1) by ring] at this
  rw [this]
  have e : ∀ j, (if 2 * j % 2 = 0 then 3 else 1) + (if (2 * j + 1) % 2 = 0 then 3 else 1) = 4 := by
    intro j; rw [if_pos (by omega), if_neg (by omega)]
  simp only [e, sum_const, Nat.card_Ico, smul_eq_mul]
  rw [show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by rw [pow_succ]; omega, show 2 ^ (n + 2) = 2 ^ n * 4 by ring]

end OMA.Helpers_a321002

open OMA.Helpers_a321002 in
theorem OMA.solution : type_of% @OMA.S_oeis_a321002.main := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, T_succ, ← ih]
    rcases n with _ | m
    · decide
    · rw [parity_sum]
      unfold OMA.S_oeis_a321002.a
      simp only [show m + 1 + 1 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_false,
        show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
      have h1 : 2 ^ m ≤ 20 * 6 ^ m := by
        calc 2 ^ m ≤ 6 ^ m := Nat.pow_le_pow_left (by norm_num) m
          _ ≤ 20 * 6 ^ m := by omega
      have h2 : 2 ^ (m + 1) ≤ 20 * 6 ^ (m + 1) := by
        calc 2 ^ (m + 1) ≤ 6 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) _
          _ ≤ 20 * 6 ^ (m + 1) := by omega
      zify [h1, h2]
      ring

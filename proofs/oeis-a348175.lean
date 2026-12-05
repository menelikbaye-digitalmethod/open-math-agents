import OMAStatements.S_oeis_a348175
import Mathlib

-- Problem: A348175: Irregular table T(n, k) = T(n-1, k/2) for even k, 3*T(n-1, (k-1)/2) + 2^(n-1) for odd k.
-- Upstream: formal-conjectures statements/oeis-a348175.lean:0 (declaration OMA.S_oeis_a348175.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! A030109(2^n + k) is the n-bit reversal rv n k of k, with rv (n+1) k = rv n (k/2) + (k mod 2)*2^n.
A119733(2^n + m) = 2^n + 3*A119733(m) for m < 2^n, since the leading bit adds one to the weight.
With these two facts the table recurrence and the formula agree row by row. -/

namespace OMA.P_oeis_a348175

open OMA.S_oeis_a348175

/-- Reversal of the n low bits of k. -/
private def rv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => rv n (k / 2) + (k % 2) * 2 ^ n

private lemma rv_lt (n k : ℕ) : rv n k < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [rv]
  | succ n ih =>
    have h1 := ih (k / 2)
    have h2 : k % 2 ≤ 1 := by omega
    have h3 : k % 2 * 2 ^ n ≤ 2 ^ n := by
      calc k % 2 * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ h2
        _ = 2 ^ n := one_mul _
    show rv n (k / 2) + k % 2 * 2 ^ n < 2 ^ (n + 1)
    rw [pow_succ]
    omega

private lemma digits_step (n k : ℕ) :
    Nat.digits 2 (2 ^ (n + 1) + k) = (k % 2) :: Nat.digits 2 (2 ^ n + k / 2) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [Nat.digits_def' (by norm_num) (by positivity)]
  congr 1
  · omega
  · congr 1
    omega

private lemma digits_len (n j : ℕ) (hj : j < 2 ^ n) : (Nat.digits 2 (2 ^ n + j)).length = n + 1 := by
  rw [Nat.digits_len 2 _ (by norm_num) (by positivity)]
  congr 1
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]
    omega

private lemma rev_val (n j : ℕ) (hj : j < 2 ^ n) :
    Nat.ofDigits 2 (Nat.digits 2 (2 ^ n + j)).reverse = 2 * rv n j + 1 := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simp at hj; omega
    subst this
    rw [show 2 ^ 0 + 0 = 1 by norm_num, Nat.digits_def' (by norm_num) (by norm_num)]
    simp [rv, Nat.ofDigits]
  | succ n ih =>
    have hj2 : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
    rw [digits_step, List.reverse_cons, Nat.ofDigits_append, ih (j / 2) hj2, List.length_reverse,
      digits_len n (j / 2) hj2]
    simp only [rv, Nat.ofDigits, Nat.cast_id, mul_zero, add_zero]
    rw [pow_succ]
    ring

private lemma A030109_val (n j : ℕ) (hj : j < 2 ^ n) : A030109 (2 ^ n + j) = rv n j := by
  rw [A030109, rev_val n j hj]
  omega

private lemma wt_step (k : ℕ) : (Nat.digits 2 k).sum = k % 2 + (Nat.digits 2 (k / 2)).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.digits_def' (by norm_num) hk, List.sum_cons]

private lemma wt_top (n j : ℕ) (hj : j < 2 ^ n) :
    (Nat.digits 2 (2 ^ n + j)).sum = (Nat.digits 2 j).sum + 1 := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simp at hj; omega
    subst this
    rw [wt_step]
    norm_num
  | succ n ih =>
    have hj2 : j / 2 < 2 ^ n := by rw [pow_succ] at hj; omega
    rw [digits_step, List.sum_cons, ih (j / 2) hj2, wt_step j]
    omega

private lemma A_zero : A119733 0 = 0 := by
  rw [A119733, dif_pos rfl]

private lemma A_even (m : ℕ) : A119733 (2 * m) = 2 * A119733 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mul_zero, A_zero]
  · rw [A119733, dif_neg (by omega), if_pos (by omega), show 2 * m / 2 = m by omega]

private lemma A_odd (m : ℕ) : A119733 (2 * m + 1) = 2 * A119733 m + 3 ^ (Nat.digits 2 m).sum := by
  rw [A119733, dif_neg (by omega), if_neg (by omega), show (2 * m + 1 - 1) / 2 = m by omega]

private lemma A_top (n m : ℕ) (hm : m < 2 ^ n) : A119733 (2 ^ n + m) = 2 ^ n + 3 * A119733 m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simp at hm; omega
    subst this
    have h1 := A_odd 0
    rw [mul_zero, zero_add, A_zero] at h1
    rw [show 2 ^ 0 + 0 = 1 by norm_num, h1, A_zero]
    simp
  | succ n ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have hj : j < 2 ^ n := by rw [pow_succ] at hm; omega
      rw [show 2 ^ (n + 1) + 2 * j = 2 * (2 ^ n + j) by rw [pow_succ]; ring, A_even, ih j hj, A_even]
      ring
    · have hj : j < 2 ^ n := by rw [pow_succ] at hm; omega
      rw [show 2 ^ (n + 1) + (2 * j + 1) = 2 * (2 ^ n + j) + 1 by rw [pow_succ]; ring, A_odd, ih j hj,
        wt_top n j hj, A_odd]
      ring

end OMA.P_oeis_a348175

open OMA.P_oeis_a348175 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348175.main := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simp at hk; omega
    subst this
    rw [A030109_val 0 0 (by norm_num)]
    show 0 = OMA.S_oeis_a348175.A119733 0
    rw [A_zero]
  | succ n ih =>
    intro k hk
    rw [A030109_val (n + 1) k hk]
    have hk2 : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    have e := ih (k / 2) hk2
    rw [A030109_val n (k / 2) hk2] at e
    show (if k % 2 = 0 then OMA.S_oeis_a348175.T n (k / 2)
        else 3 * OMA.S_oeis_a348175.T n ((k - 1) / 2) + 2 ^ n) =
      OMA.S_oeis_a348175.A119733 (rv n (k / 2) + (k % 2) * 2 ^ n)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [if_pos h, h, zero_mul, add_zero, e]
    · rw [if_neg (by omega), h, one_mul, show (k - 1) / 2 = k / 2 by omega, e, add_comm (rv n (k / 2)),
        A_top n _ (rv_lt n (k / 2))]
      ring

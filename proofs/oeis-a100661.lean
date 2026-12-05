import OMAStatements.S_oeis_a100661
import Mathlib

-- Problem: OEIS A100661 (Arndt's conjecture): the least k such that n + k has at most k ones in
-- binary equals the number of 1 bits of A108918(n).
-- Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2)
--
-- Proof: write a(n) for the least such k. If n + 1 = 2^(L+1) then a(n) = 1, the weight of 2^L.
-- Otherwise n = 2^L + j with j + 1 < 2^L, and a(2^L + j) = a(j + 1) + 1: for k = i + 1 the number
-- 2^L + j + k = 2^L + (j + 1 + i) has weight 1 + wt(j + 1 + i) as long as j + 1 + i < 2^L, and
-- a(j + 1) <= 2^L - (j + 1) because wt(2^L) = 1. Since A108918(j + 1) < 2^L, adding 2^L adds one bit.

namespace OMA.A100661Proof

open OMA.S_oeis_a100661

theorem wt_zero : wt 0 = 0 := by
  simp [wt]

theorem wt_bit0 (n : ℕ) : wt (2 * n) = wt n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · unfold wt
    rw [Nat.digits_def' (b := 2) (n := 2 * n) (by norm_num) (by omega)]
    have h1 : 2 * n % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    rw [h1, h2, List.sum_cons]
    omega

theorem wt_bit1 (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  unfold wt
  rw [Nat.digits_def' (b := 2) (n := 2 * n + 1) (by norm_num) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, List.sum_cons]
  omega

theorem wt_pos : ∀ n : ℕ, 0 < n → 0 < wt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · rw [wt_bit0]
      exact ih q (by omega) (by omega)
    · rw [wt_bit1]
      omega

theorem wt_pow_add : ∀ m x : ℕ, x < 2 ^ m → wt (2 ^ m + x) = wt x + 1 := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    have h := wt_bit1 0
    simpa using h
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · have hq : q < 2 ^ m := by omega
      have e : 2 ^ (m + 1) + 2 * q = 2 * (2 ^ m + q) := by
        rw [pow_succ]
        omega
      rw [e, wt_bit0, wt_bit0, ih q hq]
    · have hq : q < 2 ^ m := by omega
      have e : 2 ^ (m + 1) + (2 * q + 1) = 2 * (2 ^ m + q) + 1 := by
        rw [pow_succ]
        omega
      rw [e, wt_bit1, wt_bit1, ih q hq]

theorem wt_pow (m : ℕ) : wt (2 ^ m) = 1 := by
  have h := wt_pow_add m 0 (Nat.two_pow_pos m)
  rw [Nat.add_zero, wt_zero] at h
  exact h

theorem a_eq (n k : ℕ) (h1 : wt (n + k) ≤ k) (h2 : ∀ i, i < k → ¬ wt (n + i) ≤ i) : a n = k := by
  have hle : a n ≤ k := Nat.sInf_le (s := {k : ℕ | wt (n + k) ≤ k}) h1
  have hmem : wt (n + a n) ≤ a n := Nat.sInf_mem (s := {k : ℕ | wt (n + k) ≤ k}) ⟨k, h1⟩
  rcases Nat.lt_or_ge (a n) k with hlt | hge
  · exact absurd hmem (h2 _ hlt)
  · omega

theorem a_step (L j : ℕ) (hj : j + 1 < 2 ^ L) : a (2 ^ L + j) = a (j + 1) + 1 := by
  have e0 : j + 1 + (2 ^ L - (j + 1)) = 2 ^ L := by omega
  have hk0 : wt (j + 1 + (2 ^ L - (j + 1))) ≤ 2 ^ L - (j + 1) := by
    rw [e0, wt_pow]
    omega
  have hspec : wt (j + 1 + a (j + 1)) ≤ a (j + 1) := Nat.sInf_mem (s := {k : ℕ | wt (j + 1 + k) ≤ k}) ⟨_, hk0⟩
  have hub : a (j + 1) ≤ 2 ^ L - (j + 1) := Nat.sInf_le (s := {k : ℕ | wt (j + 1 + k) ≤ k}) hk0
  have hmin : ∀ i, i < a (j + 1) → ¬ wt (j + 1 + i) ≤ i := by
    intro i hi h
    have h' : a (j + 1) ≤ i := Nat.sInf_le (s := {k : ℕ | wt (j + 1 + k) ≤ k}) h
    omega
  apply a_eq
  · rcases Nat.lt_or_ge (j + 1 + a (j + 1)) (2 ^ L) with hlt | hge
    · have e : 2 ^ L + j + (a (j + 1) + 1) = 2 ^ L + (j + 1 + a (j + 1)) := by omega
      rw [e, wt_pow_add L _ hlt]
      omega
    · have e : 2 ^ L + j + (a (j + 1) + 1) = 2 ^ (L + 1) := by
        rw [pow_succ]
        omega
      rw [e, wt_pow]
      omega
  · intro i hi hw
    rcases Nat.eq_zero_or_pos i with hi0 | hpos
    · subst hi0
      have hp := wt_pos (2 ^ L + j + 0) (by omega)
      omega
    · have hi' : i - 1 < a (j + 1) := by omega
      have e : 2 ^ L + j + i = 2 ^ L + (j + 1 + (i - 1)) := by omega
      have hb : j + 1 + (i - 1) < 2 ^ L := by omega
      rw [e, wt_pow_add L _ hb] at hw
      exact hmin (i - 1) hi' (by omega)

theorem A_lt : ∀ n m : ℕ, n < 2 ^ m → A108918 n < 2 ^ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm
    rw [A108918]
    split_ifs with h0 h2
    · exact Nat.two_pow_pos m
    · exact Nat.pow_lt_pow_right (by norm_num) (Nat.log_lt_of_lt_pow h0 hm)
    · have hle := Nat.pow_log_le_self 2 h0
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hL : Nat.log 2 n < m := Nat.log_lt_of_lt_pow h0 hm
      have hp : 2 ^ (Nat.log 2 n + 1) = 2 ^ Nat.log 2 n * 2 := pow_succ 2 (Nat.log 2 n)
      have h4 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hL
      rw [hp] at hlt h2 h4
      have h3 := ih (n - 2 ^ Nat.log 2 n + 1) (by omega) (Nat.log 2 n) (by omega)
      omega

theorem key : ∀ n : ℕ, 1 ≤ n → a n = wt (A108918 n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h0 : n ≠ 0 := by omega
    have hle := Nat.pow_log_le_self 2 h0
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hp : 2 ^ (Nat.log 2 n + 1) = 2 ^ Nat.log 2 n * 2 := pow_succ 2 (Nat.log 2 n)
    rw [A108918, dif_neg h0]
    split_ifs with h2
    · rw [wt_pow]
      apply a_eq
      · have h3 : wt (n + 1) = 1 := by rw [h2, wt_pow]
        omega
      · intro i hi hw
        have hi0 : i = 0 := by omega
        subst hi0
        have hp0 := wt_pos (n + 0) (by omega)
        omega
    · rw [hp] at hlt h2
      have hn' : n - 2 ^ Nat.log 2 n + 1 < 2 ^ Nat.log 2 n := by omega
      have hs := a_step (Nat.log 2 n) (n - 2 ^ Nat.log 2 n) hn'
      have e : 2 ^ Nat.log 2 n + (n - 2 ^ Nat.log 2 n) = n := by omega
      rw [e] at hs
      have hih := ih (n - 2 ^ Nat.log 2 n + 1) (by omega) (by omega)
      have hb := A_lt (n - 2 ^ Nat.log 2 n + 1) (Nat.log 2 n) hn'
      rw [hs, hih, Nat.add_comm (A108918 _) _, wt_pow_add _ _ hb]

end OMA.A100661Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a100661.main :=
  OMA.A100661Proof.key

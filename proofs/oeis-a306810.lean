import OMAStatements.S_oeis_a306810
import Mathlib
open Finset

open OMA.S_oeis_a306810

namespace P306810

def T (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * f k

lemma pascal (f : ℕ → ℤ) (n : ℕ) : T f (n + 1) = T f n + T (fun k => f (k + 1)) n := by
  simp only [T]
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
  have h : ∑ x ∈ range (n + 1), (n.choose x.succ : ℤ) * f (x + 1) + f 0 =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * f k := by
    rw [sum_range_succ, sum_range_succ' (fun k => (n.choose k : ℤ) * f k)]
    simp
  rw [← h]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  ring

lemma T_neg (f : ℕ → ℤ) (n : ℕ) : T (fun k => -f k) n = -T f n := by
  simp [T, sum_neg_distrib]

def A : ℕ → ℕ → ℤ
  | 0, n => a n
  | j + 1, n => A j (n + 1) + A j n

lemma A_eq : ∀ j n, A j n = (-1) ^ n * T (fun k => (-1) ^ k * (b (k + j) : ℤ)) n
  | 0, n => by
    simp only [A, a, T, add_zero, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add]; ring
  | j + 1, n => by
    rw [A, A_eq j, A_eq j, pascal]
    have : (fun k => (-1 : ℤ) ^ (k + 1) * (b (k + 1 + j) : ℤ)) =
        fun k => -((-1) ^ k * (b (k + (j + 1)) : ℤ)) := by
      funext k; rw [show k + 1 + j = k + (j + 1) by omega, pow_succ]; ring
    rw [this, T_neg, pow_succ]
    ring

lemma bd (k : ℕ) : (b (k + 6) : ℤ) - 2 * b (k + 3) + b k = if k = 0 then 1 else 0 := by
  rcases k with _ | j
  · simp [b]
  · have : b (j + 1 + 6) + b (j + 1) = 2 * b (j + 1 + 3) := by
      simp only [b]
      split_ifs <;> omega
    simp only [Nat.add_one_ne_zero, if_false]
    have h2 := congrArg (fun x : ℕ => (x : ℤ)) this
    push_cast at h2
    linear_combination h2

lemma key (n : ℕ) : A 6 n - 2 * A 3 n + A 0 n = (-1) ^ n := by
  rw [A_eq, A_eq, A_eq]
  simp only [T, add_zero]
  rw [← mul_assoc, mul_comm 2 ((-1 : ℤ) ^ n), mul_assoc, ← mul_sub, ← mul_add, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  have : ∀ k ∈ range (n + 1),
      (n.choose k : ℤ) * ((-1) ^ k * (b (k + 6) : ℤ)) - 2 * ((n.choose k : ℤ) * ((-1) ^ k * (b (k + 3) : ℤ)))
        + (n.choose k : ℤ) * ((-1) ^ k * (b k : ℤ)) = if k = 0 then 1 else 0 := by
    intro k _
    have h := bd k
    split_ifs at h ⊢ with hk
    · subst hk; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero]; linear_combination h
    · linear_combination (n.choose k : ℤ) * (-1) ^ k * h
  rw [sum_congr rfl this, sum_ite_eq']
  simp

end P306810

theorem OMA.solution : type_of% @OMA.S_oeis_a306810.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h0 := P306810.key m
  have h1 := P306810.key (m + 1)
  simp only [P306810.A] at h0 h1
  simp only [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
  rw [pow_succ] at h1
  ring_nf at h0 h1 ⊢
  linear_combination h1 + h0

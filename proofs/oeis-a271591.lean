import OMAStatements.S_oeis_a271591
import Mathlib

/-!
Proof of the run-length statement for A271591 (second most significant bit of tribonacci numbers).

Outline: for n ≥ 9 the ratio T(n+1)/T(n) lies in [1.838, 1.841] (induction on the recurrence).
If 2 * 2^k ≤ T(n) < 3 * 2^k then a(n) = 0 and if 3 * 2^k ≤ T(n) < 4 * 2^k then a(n) = 1.
At a run start i ≥ 10 take P = 2^k with 2P ≤ T(i-1) < 4P and propagate the brackets of
T(i), ..., T(i+5) in units of P with the ratio bounds. The run starts 6 and 9 are computed.
-/

namespace A271591P

open OMA.S_oeis_a271591

theorem T_rec (n : ℕ) : T (n + 3) = T (n + 2) + T (n + 1) + T n := by
  rw [T]

theorem ratio : ∀ n : ℕ, 9 ≤ n →
    (1838 * T n ≤ 1000 * T (n + 1) ∧ 1000 * T (n + 1) ≤ 1841 * T n) ∧
    (1838 * T (n + 1) ≤ 1000 * T (n + 2) ∧ 1000 * T (n + 2) ≤ 1841 * T (n + 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := T_rec n
    have h' := T_rec (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h h' ih ⊢
    refine ⟨ih.2, ?_, ?_⟩ <;> omega

theorem T_ge : ∀ n : ℕ, 1 ≤ T (n + 2) ∧ 1 ≤ T (n + 3) ∧ 2 ≤ T (n + 4) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have h := T_rec (n + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h ih ⊢
    refine ⟨ih.2.1, ?_, ?_⟩ <;> omega

theorem a_eq (k n d : ℕ) (h1 : d * 2 ^ k ≤ T n) (h2 : T n < (d + 1) * 2 ^ k)
    (hd : 2 ≤ d ∧ d ≤ 3 := by omega) : a n = d - 2 := by
  rw [a, Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_succ]; nlinarith) (by rw [pow_succ, pow_succ]; nlinarith),
    Nat.add_sub_cancel, Nat.div_eq_of_lt_le h1 h2]
  omega

theorem a_lt (n : ℕ) : a n < 2 := Nat.mod_lt _ (by norm_num)

theorem bracket (x : ℕ) (hx : 2 ≤ x) : ∃ k : ℕ, 2 * 2 ^ k ≤ x ∧ x < 4 * 2 ^ k := by
  have h1 : 0 < Nat.log 2 x := Nat.log_pos (by norm_num) hx
  obtain ⟨l, hl⟩ : ∃ l, Nat.log 2 x = l + 1 := ⟨Nat.log 2 x - 1, by omega⟩
  have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have h3 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  rw [hl] at h2 h3
  rw [pow_succ] at h2
  rw [pow_succ, pow_succ] at h3
  exact ⟨l, by omega, by omega⟩

theorem small : a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 1 ∧ a 7 = 1 ∧ a 8 = 1 ∧ a 9 = 0 ∧ a 10 = 0 ∧
    a 11 = 0 ∧ a 12 = 0 ∧ a 13 = 1 := by
  decide

theorem big (m : ℕ) (hm : 9 ≤ m) (hne : a m ≠ a (m + 1)) :
    ∃ L : ℕ, (∀ j : ℕ, j < L → a (m + 1 + j) = a (m + 1)) ∧ a (m + 1 + L) ≠ a (m + 1) ∧
      ((a (m + 1) = 0 ∧ (L = 4 ∨ L = 5)) ∨ (a (m + 1) = 1 ∧ (L = 3 ∨ L = 4))) := by
  have r0 := (ratio m hm).1
  have r1 := (ratio (m + 1) (by omega)).1
  have r2 := (ratio (m + 2) (by omega)).1
  have r3 := (ratio (m + 3) (by omega)).1
  have r4 := (ratio (m + 4) (by omega)).1
  have r5 := (ratio (m + 5) (by omega)).1
  have hT : 2 ≤ T m := by
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 4 := ⟨m - 4, by omega⟩
    exact (T_ge c).2.2
  obtain ⟨k, hk1, hk2⟩ := bracket (T m) hT
  have e1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have e2 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
  have e3 : (2 : ℕ) ^ (k + 3) = 8 * 2 ^ k := by ring
  have e4 : (2 : ℕ) ^ (k + 4) = 16 * 2 ^ k := by ring
  have e5 : (2 : ℕ) ^ (k + 5) = 32 * 2 ^ k := by ring
  have z := fun j n => a_eq (k + j) n 2
  have o := fun j n => a_eq (k + j) n 3
  simp only [Nat.add_assoc, Nat.reduceAdd] at r1 r2 r3 r4 r5
  have l0 := a_lt m
  have l1 := a_lt (m + 1)
  rcases lt_or_ge (T m) (3 * 2 ^ k) with h | h
  · -- a m = 0, a run of ones starts at m + 1
    have am := a_eq k m 2 hk1 h
    have a1 : a (m + 1) = 1 := by omega
    have b1 : T (m + 1) < 4 * 2 ^ k := by
      by_contra hc
      have := z 1 (m + 1) (by omega) (by omega)
      omega
    have a2 : a (m + 2) = 1 := o 1 (m + 2) (by omega) (by omega)
    have a3 : a (m + 3) = 1 := o 2 (m + 3) (by omega) (by omega)
    rcases lt_or_ge (T (m + 4)) (24 * 2 ^ k) with h4 | h4
    · have a4 : a (m + 4) = 0 := z 3 (m + 4) (by omega) (by omega)
      refine ⟨3, ?_, by rw [a1]; show a (m + 4) ≠ 1; omega, Or.inr ⟨a1, Or.inl rfl⟩⟩
      intro j hj
      interval_cases j <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega
    · have a4 : a (m + 4) = 1 := o 3 (m + 4) (by omega) (by omega)
      have a5 : a (m + 5) = 0 := z 4 (m + 5) (by omega) (by omega)
      refine ⟨4, ?_, by rw [a1]; show a (m + 5) ≠ 1; omega, Or.inr ⟨a1, Or.inr rfl⟩⟩
      intro j hj
      interval_cases j <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega
  · -- a m = 1, a run of zeros starts at m + 1
    have am := a_eq k m 3 h hk2
    have a1 : a (m + 1) = 0 := by omega
    have b1 : T (m + 1) < 6 * 2 ^ k := by
      by_contra hc
      have := o 1 (m + 1) (by omega) (by omega)
      omega
    have a2 : a (m + 2) = 0 := z 2 (m + 2) (by omega) (by omega)
    have a3 : a (m + 3) = 0 := z 3 (m + 3) (by omega) (by omega)
    have a4 : a (m + 4) = 0 := z 4 (m + 4) (by omega) (by omega)
    rcases lt_or_ge (T (m + 5)) (64 * 2 ^ k) with h5 | h5
    · have a5 : a (m + 5) = 1 := o 4 (m + 5) (by omega) (by omega)
      refine ⟨4, ?_, by rw [a1]; show a (m + 5) ≠ 0; omega, Or.inl ⟨a1, Or.inl rfl⟩⟩
      intro j hj
      interval_cases j <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega
    · have a5 : a (m + 5) = 0 := z 5 (m + 5) (by omega) (by omega)
      have a6 : a (m + 6) = 1 := o 5 (m + 6) (by omega) (by omega)
      refine ⟨5, ?_, by rw [a1]; show a (m + 6) ≠ 0; omega, Or.inl ⟨a1, Or.inr rfl⟩⟩
      intro j hj
      interval_cases j <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega

end A271591P

theorem OMA.solution : type_of% @OMA.S_oeis_a271591.main := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := A271591P.small
  refine ⟨s4, s5, s6, ?_⟩
  intro i hi hne
  rcases Nat.lt_or_ge i 10 with h | h
  · interval_cases i <;> norm_num at hne ⊢
    · refine ⟨3, ?_, by norm_num; omega, Or.inr ⟨s6, Or.inl rfl⟩⟩
      intro j hj
      interval_cases j <;> norm_num <;> omega
    · omega
    · omega
    · refine ⟨4, ?_, by norm_num; omega, Or.inl ⟨s9, Or.inl rfl⟩⟩
      intro j hj
      interval_cases j <;> norm_num <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact A271591P.big m (by omega) hne

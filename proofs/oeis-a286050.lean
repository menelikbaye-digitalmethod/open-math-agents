import OMAStatements.S_oeis_a286050
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Digits.Defs

open OMA.S_oeis_a286050

theorem scanPair (k : ℕ) (h : 2 ∣ pos (2*k)) :
    ((w (2*k) = 0 ∧ w (2*k+1) = 1) ∨ (w (2*k) = 1 ∧ w (2*k+1) = 0)) ∧ 2 ∣ pos (2*k+2) := by
  obtain ⟨j, hj⟩ := h
  have : (tm (2*j) = 0 ∧ tm (2*j+1) = 1) ∨ (tm (2*j) = 1 ∧ tm (2*j+1) = 0) := by
    rcases j with _ | j <;> simp [tm, Nat.mul_add_div] <;> omega
  rcases this with h | h <;> simp [w, pos, hj, h] <;> split <;> omega

theorem pairsCount (k : ℕ) : 2 ∣ pos (2*k) ∧ Nat.count (w · = 0) (2*k) = k := by
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    rcases scanPair k ih.1 with ⟨h | h, p⟩ <;> simp [mul_add_one, Nat.count_succ, ih, h, p]

theorem OMA.solution : type_of% @OMA.S_oeis_a286050.main := by
  rintro (_ | k) h
  · omega
  have := Nat.nth_count (p := (w · = 0)) (n := 2*k)
  have := Nat.nth_count (p := (w · = 0)) (n := 2*k+1)
  obtain ⟨d, c⟩ := pairsCount k
  rcases (scanPair k d).1 with h | h <;> simp_all [a, Nat.count_succ] <;> omega

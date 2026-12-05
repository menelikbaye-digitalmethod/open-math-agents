import OMAStatements.S_oeis_a001278
import Mathlib

namespace OMA.S_oeis_a001278

def v (m b : ℕ) : ℤ := avoid (m + b) b

lemma v_succ (m b : ℕ) : v m (b + 1) = v (m + 1) b - v m b := by
  unfold v
  have h1 : m + (b + 1) = (m + b) + 1 := by omega
  have h2 : m + 1 + b = (m + b) + 1 := by omega
  rw [h1, h2]
  simp [avoid]

lemma v_zero (m : ℕ) : v m 0 = (m.factorial : ℤ) := by
  simp [v, avoid]

lemma v_Q (b : ℕ) : ∀ m : ℕ, v (m + 1) (b + 1) = ((m : ℤ) + b + 2) * v m (b + 1) + (b + 1) * v m b := by
  induction b with
  | zero =>
    intro m
    have h1 : v m 1 = v (m + 1) 0 - v m 0 := v_succ m 0
    have h2 : v (m + 1) 1 = v (m + 2) 0 - v (m + 1) 0 := v_succ (m + 1) 0
    have h4 : v (m + 1) 0 = ((m : ℤ) + 1) * v m 0 := by
      rw [v_zero, v_zero, Nat.factorial_succ]; push_cast; ring
    have h5 : v (m + 2) 0 = ((m : ℤ) + 2) * v (m + 1) 0 := by
      rw [v_zero, v_zero, show m + 2 = (m + 1) + 1 by rfl, Nat.factorial_succ]; push_cast; ring
    simp only [Nat.cast_zero, add_zero, zero_add]
    linear_combination h2 - ((m : ℤ) + 2) * h1 + h5 - h4
  | succ b ih =>
    intro m
    have e1 := v_succ m (b + 1)
    have e2 := v_succ (m + 1) (b + 1)
    have e3 := v_succ m b
    have i1 := ih m
    have i2 := ih (m + 1)
    push_cast at *
    linear_combination e2 - (↑m + ↑b + 3) * e1 + i2 - (↑b + 1) * e3 - i1

def uu (r : ℕ) : ℤ := avoid r (r - 1)

lemma uu_eq (b : ℕ) : uu (b + 1) = v 1 b := by
  unfold uu v
  rw [show b + 1 - 1 = b from rfl, Nat.add_comm 1 b]

lemma hu (r : ℕ) : uu (r + 2) = ((r : ℤ) + 1) * uu (r + 1) + r * uu r := by
  cases r with
  | zero => simp [uu, avoid]
  | succ b =>
    have h1 : v 1 (b + 2) = v 2 (b + 1) - v 1 (b + 1) := v_succ 1 (b + 1)
    have h2 : v 2 (b + 1) = (((1 : ℕ) : ℤ) + b + 2) * v 1 (b + 1) + (b + 1) * v 1 b := v_Q b 1
    have e3 : uu (b + 3) = v 1 (b + 2) := uu_eq (b + 2)
    have e2 : uu (b + 2) = v 1 (b + 1) := uu_eq (b + 1)
    have e1 : uu (b + 1) = v 1 b := uu_eq b
    show uu (b + 3) = (((b + 1 : ℕ) : ℤ) + 1) * uu (b + 2) + ((b + 1 : ℕ) : ℤ) * uu (b + 1)
    rw [e3, e2, e1]
    push_cast at *
    linear_combination h1 + h2

lemma two_choose (r : ℕ) : 2 * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination ih

lemma a_second (n : ℕ) : a (n + 2) - 2 * a (n + 1) + a n = f n := by
  have h1 : a (n + 2) = a (n + 1) + pre (n + 1) := by simp [a, Finset.sum_range_succ]
  have h2 : a (n + 1) = a n + pre n := by simp [a, Finset.sum_range_succ]
  have h3 : pre (n + 1) = pre n + f n := by simp [pre, Finset.sum_range_succ]
  linarith

lemma hf (r : ℕ) : 2 * f r = (r : ℤ) * ((r : ℤ) - 1) * uu r := by
  unfold f uu
  linear_combination (avoid r (r - 1)) * two_choose r

end OMA.S_oeis_a001278

open OMA.S_oeis_a001278

theorem OMA.solution : type_of% @OMA.S_oeis_a001278.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have d0 := a_second m
  have d1 := a_second (m + 1)
  have d2 := a_second (m + 2)
  have d3 := a_second (m + 3)
  have d4 := a_second (m + 4)
  have hf0 := hf m
  have hf1 := hf (m + 1)
  have hf2 := hf (m + 2)
  have hf3 := hf (m + 3)
  have hf4 := hf (m + 4)
  have u0 := hu m
  have u1 := hu (m + 1)
  have u2 := hu (m + 2)
  simp only [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl, show m + 6 - 3 = m + 3 from rfl,
    show m + 6 - 4 = m + 2 from rfl, show m + 6 - 5 = m + 1 from rfl, show m + 6 - 6 = m from rfl]
  push_cast at *
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  linear_combination 2 * (d4 - ((m : ℤ) + 7) * d3 + ((m : ℤ) - 3) * d2 + (5 * (m : ℤ) + 11) * d1 + (3 * (m : ℤ) + 6) * d0)
    + (hf4 - ((m : ℤ) + 7) * hf3 + ((m : ℤ) - 3) * hf2 + (5 * (m : ℤ) + 11) * hf1 + (3 * (m : ℤ) + 6) * hf0)
    + (-3 * (m : ℤ) ^ 2 - 3 * m + 6) * u0 + (-2 * (m : ℤ) ^ 2 - 8 * m - 6) * u1 + ((m : ℤ) ^ 2 + 7 * m + 12) * u2

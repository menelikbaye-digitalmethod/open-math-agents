import OMAStatements.S_oeis_a001280
import Mathlib

/-!
Credit: @bnb9001. The lemmas v_succ, v_zero, v_Q, uu_eq and hu about the avoid array are adapted
from @Genbox's proof of the sibling sequence A001279 (PR 42503). The telescoping certificate
for the order-5 recurrence below is new.
-/

namespace OMA.S_oeis_a001280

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

lemma six_choose (r : ℕ) : 6 * (r.choose 3 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 := two_choose r
    rw [Nat.choose_succ_succ]
    push_cast
    linear_combination ih + 3 * h2

lemma tf_choose (r : ℕ) :
    24 * (r.choose 4 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h3 := six_choose r
    rw [Nat.choose_succ_succ]
    push_cast
    linear_combination ih + 4 * h3

lemma a_fourth (n : ℕ) :
    a (n + 4) - 4 * a (n + 3) + 6 * a (n + 2) - 4 * a (n + 1) + a n = f n := by
  have e4 : ∀ k, layers 4 (k + 1) = layers 4 k + layers 3 k := fun k => by
    simp [layers, Finset.sum_range_succ]
  have e3 : ∀ k, layers 3 (k + 1) = layers 3 k + layers 2 k := fun k => by
    simp [layers, Finset.sum_range_succ]
  have e2 : ∀ k, layers 2 (k + 1) = layers 2 k + layers 1 k := fun k => by
    simp [layers, Finset.sum_range_succ]
  have e1 : ∀ k, layers 1 (k + 1) = layers 1 k + f k := fun k => by
    simp [layers, Finset.sum_range_succ]
  have := e4 (n + 3); have := e4 (n + 2); have := e4 (n + 1); have := e4 n
  have := e3 (n + 2); have := e3 (n + 1); have := e3 n
  have := e2 (n + 1); have := e2 n; have := e1 n
  unfold a
  linarith

lemma hf (r : ℕ) : 24 * f r = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) * uu r := by
  unfold f uu
  linear_combination (avoid r (r - 1)) * tf_choose r

def T (m : ℕ) : ℤ :=
  ((((m + 5 : ℕ) : ℤ) - 8) * (((m + 5 : ℕ) : ℤ) - 9)) * a (m + 5) +
    (-(((m + 5 : ℕ) : ℤ) - 9) * (((m + 5 : ℕ) : ℤ) ^ 2 - 6 * ((m + 5 : ℕ) : ℤ) - 2)) * a (m + 4) +
    (2 * ((m + 5 : ℕ) : ℤ) ^ 3 - 33 * ((m + 5 : ℕ) : ℤ) ^ 2 + 143 * ((m + 5 : ℕ) : ℤ) - 118) * a (m + 3) +
    (5 * ((m + 5 : ℕ) : ℤ) ^ 2 - 27 * ((m + 5 : ℕ) : ℤ) + 16) * a (m + 2) +
    (-2 * (((m + 5 : ℕ) : ℤ) - 5) * (((m + 5 : ℕ) : ℤ) - 3) * (((m + 5 : ℕ) : ℤ) - 4)) * a (m + 1) +
    ((((m + 5 : ℕ) : ℤ) - 5) * (((m + 5 : ℕ) : ℤ) - 3) * (((m + 5 : ℕ) : ℤ) - 4)) * a m

lemma T_zero : T 0 = 0 := by
  decide +kernel

lemma T_step (m : ℕ) : T (m + 1) = T m := by
  have d0 := a_fourth m
  have d1 := a_fourth (m + 1)
  have d2 := a_fourth (m + 2)
  have hf0 := hf m
  have hf1 := hf (m + 1)
  have hf2 := hf (m + 2)
  have u0 := hu m
  unfold T
  push_cast at *
  refine mul_left_cancel₀ (by norm_num : (24 : ℤ) ≠ 0) ?_
  linear_combination 24 * ((-(m : ℤ) * (m + 1) * (m + 2)) * d0 + (-((m : ℤ) - 3) * (m + 1) * (m + 2)) * d1
      + (((m : ℤ) - 3) * ((m : ℤ) - 2)) * d2)
    + (-(m : ℤ) * (m + 1) * (m + 2)) * hf0 + (-((m : ℤ) - 3) * (m + 1) * (m + 2)) * hf1
    + (((m : ℤ) - 3) * ((m : ℤ) - 2)) * hf2
    + ((m : ℤ) * ((m : ℤ) - 3) * ((m : ℤ) - 2) * ((m : ℤ) - 1) * (m + 1) * (m + 2)) * u0

lemma T_all (m : ℕ) : T m = 0 := by
  induction m with
  | zero => exact T_zero
  | succ m ih => rw [T_step, ih]

end OMA.S_oeis_a001280

theorem OMA.solution : type_of% @OMA.S_oeis_a001280.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h := OMA.S_oeis_a001280.T_all m
  unfold OMA.S_oeis_a001280.T at h
  simp only [show m + 5 - 1 = m + 4 from rfl, show m + 5 - 2 = m + 3 from rfl,
    show m + 5 - 3 = m + 2 from rfl, show m + 5 - 4 = m + 1 from rfl, show m + 5 - 5 = m from rfl]
  linear_combination h

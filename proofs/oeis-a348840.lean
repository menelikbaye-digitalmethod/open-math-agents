import OMAStatements.S_oeis_a348840
import Mathlib

namespace OMA.S_oeis_a348840

lemma w_succ0 (h k : ℕ) : walks (h+1) k 0 = walks h k 0 + walks h k 1 := by
  cases k <;> simp [walks]

lemma w_up (h k y : ℕ) : walks h (k+1) (y+1) = walks h k y + walks h k (y+1) + walks h k (y+2) := by
  cases h <;> simp [walks]

lemma w_00 (y : ℕ) : walks 0 0 y = if y = 1 then 1 else 0 := by
  simp [walks]

lemma w_0k0 (k : ℕ) : walks 0 (k+1) 0 = 0 := by
  simp [walks]

lemma w_k0 (h y : ℕ) : walks (h+1) 0 (y+1) = 0 := by
  simp [walks]

lemma l00 (h : ℕ) : walks (h+1) 0 0 = 1 := by
  induction h with
  | zero => rw [w_succ0, w_00, w_00]; simp
  | succ h ih => rw [w_succ0, ih, w_k0]

lemma l1_1 (h : ℕ) : walks h 1 1 = 1 := by
  rw [w_up h 0 0]
  cases h with
  | zero => simp [w_00]
  | succ h => rw [l00, w_k0, w_k0]

lemma l1_2 (h : ℕ) : walks h 1 2 = if h = 0 then 1 else 0 := by
  rw [w_up h 0 1]
  cases h with
  | zero => simp [w_00]
  | succ h => rw [w_k0, w_k0, w_k0]; simp

lemma l1_3 (h : ℕ) : walks h 1 3 = 0 := by
  rw [w_up h 0 2]
  cases h with
  | zero => simp [w_00]
  | succ h => rw [w_k0, w_k0, w_k0]

lemma l1_0 (h : ℕ) : walks h 1 0 = h := by
  induction h with
  | zero => exact w_0k0 0
  | succ h ih => rw [w_succ0, ih, l1_1]

lemma l2_1 (h : ℕ) : walks h 2 1 = h + 1 + (if h = 0 then 1 else 0) := by
  rw [w_up h 1 0, l1_0, l1_1, l1_2]

lemma l2_2 (h : ℕ) : walks h 2 2 = 1 + (if h = 0 then 1 else 0) := by
  rw [w_up h 1 1, l1_1, l1_2, l1_3]; ring

lemma l2_0 (h : ℕ) : 2 * walks (h+1) 2 0 = (h+1)^2 + (h+1) + 2 := by
  induction h with
  | zero => rw [w_succ0, w_0k0, l2_1]; simp
  | succ h ih =>
    rw [w_succ0 (h+1), l2_1]
    simp only [Nat.succ_ne_zero, if_false, add_zero]
    nlinarith [ih]

lemma l3_1 (h : ℕ) : 2 * walks (h+1) 3 1 = (h+1)^2 + 3 * (h+1) + 6 := by
  rw [w_up (h+1) 2 0, l2_1, l2_2]
  simp only [Nat.succ_ne_zero, if_false, add_zero]
  nlinarith [l2_0 h]

lemma l3_0 (h : ℕ) : 6 * walks (h+1) 3 0 = (h+1)^3 + 3 * (h+1)^2 + 14 * (h+1) + 6 := by
  induction h with
  | zero =>
    have : walks 0 3 1 = 4 := by
      rw [w_up 0 2 0, w_0k0, l2_1, l2_2]; simp
    rw [w_succ0, w_0k0, this]
    norm_num
  | succ h ih =>
    rw [w_succ0 (h+1)]
    have := l3_1 h
    nlinarith [ih, this]

theorem main_aux : type_of% @main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    unfold T
    rw [if_pos (by omega), show m + 3 - 1 - (m + 3 - 2) = 1 by omega, l1_0]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    unfold T
    rw [if_pos (by omega), show m + 4 - 1 - (m + 4 - 3) = 2 by omega,
      show m + 4 - 3 = m + 1 by omega]
    have h2 := l2_0 m
    have h3 : 2 * walks (m+1) 2 0 = (m+1) * ((m+1)+1) + 2 := by rw [h2]; ring
    generalize (m+1) * ((m+1)+1) = x at h3 ⊢
    omega
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    unfold T
    rw [if_pos (by omega), show m + 5 - 1 - (m + 5 - 4) = 3 by omega,
      show m + 5 - 4 = m + 1 by omega]
    have h := l3_0 m
    have hq : (6 : ℚ) * (walks (m+1) 3 0 : ℚ) = ((m:ℚ)+1)^3 + 3 * ((m:ℚ)+1)^2 + 14 * ((m:ℚ)+1) + 6 := by
      exact_mod_cast h
    push_cast
    linear_combination (1/6 : ℚ) * hq

end OMA.S_oeis_a348840

theorem OMA.solution : type_of% @OMA.S_oeis_a348840.main := OMA.S_oeis_a348840.main_aux

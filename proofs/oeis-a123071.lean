import OMAStatements.S_oeis_a123071
import Mathlib

namespace OMA.P_oeis_a123071

open OMA.S_oeis_a123071

theorem b_rec (k : ℕ) : (b (k + 2) : ℤ) = 2 * (b (k + 1) : ℤ) + 2 * ((k : ℤ) + 1) * (b k : ℤ) := by
  rw [b]; push_cast; ring

theorem a_even (k : ℕ) : a (2 * k) = b k * b k := by
  unfold a
  have h1 : 2 * k / 2 = k := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]

theorem a_odd (k : ℕ) : a (2 * k + 1) = b k * b (k + 1) := by
  unfold a
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, h2]

theorem odd_case (m : ℕ) :
    2 * (a (2 * m + 7) : ℤ) + (a (2 * m + 6) : ℤ) - 2 * ((2 * m + 7 : ℕ) : ℤ) * (a (2 * m + 5) : ℤ)
      + (-((2 * m + 7 : ℕ) : ℤ) - 10) * (a (2 * m + 4) : ℤ)
      - 2 * (((2 * m + 7 : ℕ) : ℤ) - 2) * (((2 * m + 7 : ℕ) : ℤ) + 2) * (a (2 * m + 3) : ℤ)
      + (-((2 * m + 7 : ℕ) : ℤ) ^ 2 - 2 * ((2 * m + 7 : ℕ) : ℤ) + 23) * (a (2 * m + 2) : ℤ)
      + 2 * (((2 * m + 7 : ℕ) : ℤ) - 5) * (((2 * m + 7 : ℕ) : ℤ) ^ 2 - 7 * ((2 * m + 7 : ℕ) : ℤ) + 11)
          * (a (2 * m + 1) : ℤ)
      + (((2 * m + 7 : ℕ) : ℤ) - 6) * (((2 * m + 7 : ℕ) : ℤ) - 5) ^ 2 * (a (2 * m) : ℤ) = 0 := by
  have e7 : a (2 * m + 7) = b (m + 3) * b (m + 4) := a_odd (m + 3)
  have e6 : a (2 * m + 6) = b (m + 3) * b (m + 3) := a_even (m + 3)
  have e5 : a (2 * m + 5) = b (m + 2) * b (m + 3) := a_odd (m + 2)
  have e4 : a (2 * m + 4) = b (m + 2) * b (m + 2) := a_even (m + 2)
  have e3 : a (2 * m + 3) = b (m + 1) * b (m + 2) := a_odd (m + 1)
  have e2 : a (2 * m + 2) = b (m + 1) * b (m + 1) := a_even (m + 1)
  have e1 : a (2 * m + 1) = b m * b (m + 1) := a_odd m
  have e0 : a (2 * m) = b m * b m := a_even m
  have r2 := b_rec m
  have r3 := b_rec (m + 1)
  have r4 := b_rec (m + 2)
  rw [e7, e6, e5, e4, e3, e2, e1, e0]
  push_cast at r3 r4 ⊢
  rw [r4, r3, r2]
  ring

theorem even_case (m : ℕ) :
    2 * (a (2 * m + 8) : ℤ) + (a (2 * m + 7) : ℤ) - 2 * ((2 * m + 8 : ℕ) : ℤ) * (a (2 * m + 6) : ℤ)
      + (-((2 * m + 8 : ℕ) : ℤ) - 10) * (a (2 * m + 5) : ℤ)
      - 2 * (((2 * m + 8 : ℕ) : ℤ) - 2) * (((2 * m + 8 : ℕ) : ℤ) + 2) * (a (2 * m + 4) : ℤ)
      + (-((2 * m + 8 : ℕ) : ℤ) ^ 2 - 2 * ((2 * m + 8 : ℕ) : ℤ) + 23) * (a (2 * m + 3) : ℤ)
      + 2 * (((2 * m + 8 : ℕ) : ℤ) - 5) * (((2 * m + 8 : ℕ) : ℤ) ^ 2 - 7 * ((2 * m + 8 : ℕ) : ℤ) + 11)
          * (a (2 * m + 2) : ℤ)
      + (((2 * m + 8 : ℕ) : ℤ) - 6) * (((2 * m + 8 : ℕ) : ℤ) - 5) ^ 2 * (a (2 * m + 1) : ℤ) = 0 := by
  have e8 : a (2 * m + 8) = b (m + 4) * b (m + 4) := a_even (m + 4)
  have e7 : a (2 * m + 7) = b (m + 3) * b (m + 4) := a_odd (m + 3)
  have e6 : a (2 * m + 6) = b (m + 3) * b (m + 3) := a_even (m + 3)
  have e5 : a (2 * m + 5) = b (m + 2) * b (m + 3) := a_odd (m + 2)
  have e4 : a (2 * m + 4) = b (m + 2) * b (m + 2) := a_even (m + 2)
  have e3 : a (2 * m + 3) = b (m + 1) * b (m + 2) := a_odd (m + 1)
  have e2 : a (2 * m + 2) = b (m + 1) * b (m + 1) := a_even (m + 1)
  have e1 : a (2 * m + 1) = b m * b (m + 1) := a_odd m
  have r2 := b_rec m
  have r3 := b_rec (m + 1)
  have r4 := b_rec (m + 2)
  rw [e8, e7, e6, e5, e4, e3, e2, e1]
  push_cast at r3 r4 ⊢
  rw [r4, r3, r2]
  ring

end OMA.P_oeis_a123071

theorem OMA.solution : type_of% @OMA.S_oeis_a123071.main := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    exact OMA.P_oeis_a123071.even_case m
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    exact OMA.P_oeis_a123071.odd_case m

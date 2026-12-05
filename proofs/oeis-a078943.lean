import OMAStatements.S_oeis_a078943
import Mathlib

open OMA.S_oeis_a078943

theorem OMA.solution : type_of% @OMA.S_oeis_a078943.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : a (m + 1 + 1) = (L (m + 1)).headD 0 := by
    simp [a]
  have h2 : a (m + 1) = (L m).headD 0 := by
    simp [a]
  rw [h1, h2]
  simp only [L, List.headD_cons]
  split_ifs with h
  · have := h.1
    omega
  · left
    rfl

import OMAStatements.S_oeis_a212797
import Mathlib

open OMA.S_oeis_a212797

lemma hs : ∀ n, 2 * squareTriIndex n = c (n+1) - 3 * c n - 1
  | 0 | 1 => rfl
  | n+2 => by have := hs n; have := hs (n+1); simp [squareTriIndex, c] at *; omega

lemma hg : ∀ n, 16 * g n = 3 * (n+1) * c (n+2) - (n+2) * c (n+1)
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => by
    have := hg n; have := hg (n+1); have := hg (n+2); have := hg (n+3)
    push_cast [g, c] at *; linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a212797.main := by
  constructor <;> intro n h <;> rw [a, mul_right_comm, hs] <;>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h <;>
    have := hg k <;> have := hg (k+1) <;> have := hg (k+2) <;> push_cast [c] at * <;> linarith

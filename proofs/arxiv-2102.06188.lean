import OMAStatements.S_arxiv_2102_06188
import Mathlib

theorem OMA.swap_block {n : ℕ} (block : Fin n → ℕ) (a b : Fin n) (hab : block a = block b) :
    ∀ t, block (Equiv.swap a b t) = block t := by
  intro t
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact hab.symm
  · subst h2; exact hab
  · rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06188.main := by
  intro n block hmono X hLevi hClosed hW i j k hij hjk hXij hXjk
  by_cases hik : block i = block k
  · exact hLevi (lt_trans hij hjk) hik
  by_cases h1 : block i = block j
  · by_cases h2 : block j = block k
    · exact absurd (h1.trans h2) hik
    · have := hW (Equiv.swap i j) (OMA.swap_block block i j h1) hjk hXjk h2
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hij hjk)) (ne_of_gt hjk)] at this
  · by_cases h2 : block j = block k
    · have := hW (Equiv.swap j k) (OMA.swap_block block j k h2) hij hXij h1
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk))] at this
    · exact (hClosed hij hjk ⟨hXij, h1⟩ ⟨hXjk, h2⟩).1

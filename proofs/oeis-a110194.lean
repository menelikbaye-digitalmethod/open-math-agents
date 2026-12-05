import OMAStatements.S_oeis_a110194
import Mathlib

-- Disproof by computation: a block starting at k has length 3 if a k, a (k+1), a (k+2) = 1, 1, 4 and
-- 6 otherwise, so the block starts are the iterates of g from 5; the 14th block already fails.

open OMA.S_oeis_a110194

def g (k : ℕ) : ℕ := if a k = 1 ∧ a (k + 1) = 1 ∧ a (k + 2) = 4 then k + 3 else k + 6

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110194.main) := by
  rintro ⟨b, h0, h⟩
  have hb : ∀ n, b n = g^[n] 5 := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      rcases h n with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3, -⟩ <;> simp [g, e, h1, h2, h3]
  have := h 13
  rw [hb, hb, Function.iterate_succ_apply'] at this
  revert this
  unfold Block
  decide +kernel

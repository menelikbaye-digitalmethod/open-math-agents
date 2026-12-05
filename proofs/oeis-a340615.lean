import OMAStatements.S_oeis_a340615
import Mathlib

-- f m 1 = 2 = f m 4 for every m > 1, so f m is not injective.
open OMA.S_oeis_a340615 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340615.main := by
  intro m hm hb
  have h (n : ℕ) (hn : (n : ℝ) ≤ 4) : kk m n = n := by
    rw [kk, Nat.floor_eq_zero.2 ((div_lt_one (by linarith)).2 (by linarith)), add_zero]
  exact absurd (hb.1 (a₁ := 1) (a₂ := 4) (by simp [f, h 1 (by norm_num), h 4 (by norm_num)])) (by decide)

import OMAStatements.S_oeis_a327248
import Mathlib

namespace OMA.A327248proof
open OMA.S_oeis_a327248

theorem key (m : ℕ) : (pell (m + 1) + pell m) ^ 2 - 2 * pell (m + 1) ^ 2 = (-1) ^ (m + 1) := by
  induction m with
  | zero => simp [pell]
  | succ m ih =>
    rw [show pell (m + 1 + 1) = 2 * pell (m + 1) + pell m from rfl, pow_succ (-1 : ℤ) (m + 1)]
    linear_combination (-1 : ℤ) * ih

theorem hpos (k : ℕ) : 0 ≤ pell k ∧ 0 < pell (k + 1) := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    refine ⟨ih.2.le, ?_⟩
    rw [show pell (k + 1 + 1) = 2 * pell (k + 1) + pell k from rfl]
    linarith [ih.1, ih.2]

theorem thm : type_of% @OMA.S_oeis_a327248.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hx : 3 ≤ x (j + 1) := by
    unfold x
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring,
      show pell ((2 * j + 1) + 1 + 1) = 2 * pell ((2 * j + 1) + 1) + pell (2 * j + 1) from rfl]
    have a := hpos (2 * j + 1)
    have b := hpos (2 * j)
    omega
  refine ⟨x (j + 1) ^ 2 - 1, 1, by nlinarith, one_pos, by ring, ?_⟩
  have h := key (2 * (j + 1))
  have hs : ((-1 : ℤ)) ^ (2 * (j + 1) + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hs] at h
  unfold x z
  linear_combination h

end OMA.A327248proof

theorem OMA.solution : type_of% @OMA.S_oeis_a327248.main := OMA.A327248proof.thm

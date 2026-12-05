import OMAStatements.S_mo_311517
import Mathlib

theorem OMA.key_311517 (l p q x : ℤ) (hx : x ^ 2 + l * x + p * q = 0) :
    ((Int.sqrt (l ^ 2 - 4 * p * q) - l) / 2) ^ 2 + l * ((Int.sqrt (l ^ 2 - 4 * p * q) - l) / 2) + p * q = 0 := by
  have hd : l ^ 2 - 4 * p * q = (2 * x + l) * (2 * x + l) := by linear_combination (-4 : ℤ) * hx
  have hs : Int.sqrt (l ^ 2 - 4 * p * q) = ((2 * x + l).natAbs : ℤ) := by rw [hd, Int.sqrt_eq]
  rw [hs]
  rcases Int.natAbs_eq (2 * x + l) with h | h
  · have : (((2 * x + l).natAbs : ℤ) - l) / 2 = x := by omega
    rw [this]; exact hx
  · have : (((2 * x + l).natAbs : ℤ) - l) / 2 = -x - l := by omega
    rw [this]; linear_combination hx

theorem OMA.solution : type_of% @OMA.S_mo_311517.main := by
  intro a b c d e f g _ _ _ _ _ _ L P Q _ y z
  constructor
  · rintro ⟨x, hx⟩
    exact OMA.key_311517 (L y z) (P y) (Q z) x hx
  · intro h
    exact ⟨_, h⟩

import OMAStatements.S_mo_58692
import Mathlib
open Polynomial OMA.S_mo_58692
private theorem lengthPower (k : ℕ) : len ((X : P) ^ k) = k := by
  unfold len
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (monic_X.pow k)).basis]
  simp [AdjoinRoot.powerBasis']
private theorem lengthX : len X = 1 := by simpa using lengthPower 1
private theorem violates (m : ℕ) (hm : 0 < m) :
    (ip m : ℤ) < (a m : ℤ) * ((b : ℤ) - (c : ℤ)) ^ 2 := by
  simp [ip, free₂, zero_pow hm.ne', lengthX, a, G₁, commonEq, ← pow_mul, ← pow_succ, lengthPower, b, c]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58692.main) := by
  intro h
  exact (not_le_of_gt (violates 2 (by decide))) (h 2 (by decide) (by simp [G₁, G₂, free₂]))

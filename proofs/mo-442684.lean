import OMAStatements.S_mo_442684
import Mathlib

open OMA.S_mo_442684

theorem s1_sq (k : ℕ) : IsSquare k ↔ Nat.sqrt k * Nat.sqrt k = k := by
  rw [← Nat.exists_mul_self]
  exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_442684.main := by
  unfold SqSum
  simp only [s1_sq]
  decide +kernel

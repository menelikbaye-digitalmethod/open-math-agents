import OMAStatements.S_mo_375789
import Mathlib

-- Problem: disjoint double cosets need not multiply indices (MathOverflow 375789)
-- Credit: @yhay81
-- In S_4 take B = {1, t} with t = (0 3)(1 2), x = (2 3), y = (1 2 3). Then BxB and ByB are
-- disjoint with 4 elements each, but BxByB has only 4 elements: 4 * 2 ≠ 4 * 4.

namespace OMA.P375789

open Pointwise

abbrev t : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

abbrev x : Equiv.Perm (Fin 4) := Equiv.swap 2 3

abbrev y : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2

theorem t_sq : t * t = 1 := by decide

def B : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {1, t}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl <;> decide

def F : Finset (Equiv.Perm (Fin 4)) := {1, t}

theorem B_coe : (B : Set (Equiv.Perm (Fin 4))) = ((F : Finset _) : Set _) := by
  ext g
  simp [B, F]

theorem card_coe (s : Finset (Equiv.Perm (Fin 4))) : Nat.card ↥(s : Set (Equiv.Perm (Fin 4))) = s.card :=
  Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset s)

end OMA.P375789

open OMA.P375789 Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_375789.main := by
  intro h
  have hB : Nat.card B = 2 := by
    rw [← SetLike.coe_sort_coe, B_coe, card_coe]
    decide
  have key := h (Equiv.Perm (Fin 4)) B x y
  simp only [B_coe, ← Finset.coe_singleton, ← Finset.coe_mul, card_coe, Finset.disjoint_coe,
    hB] at key
  have := key (by decide)
  revert this
  decide

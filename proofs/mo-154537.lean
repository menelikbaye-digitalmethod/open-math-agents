import OMAStatements.S_mo_154537
import Mathlib

open OMA.S_mo_154537

private def plus {r : ℕ} (a b : Shape r) : Shape r :=
  ⟨fun i => a.val i + b.val i, fun _ _ h => Nat.add_le_add (a.property h) (b.property h)⟩

private def rowTab {r : ℕ} (a b : Shape r) : Copies b ≃ Boxes a (plus a b) where
  toFun := fun ⟨i,k⟩ => ⟨(i, a.val i + k.val), by simp [plus, k.isLt]⟩
  invFun := fun ⟨⟨i,c⟩,h⟩ => ⟨i, ⟨c - a.val i, by change a.val i ≤ c ∧ c < a.val i + b.val i at h; omega⟩⟩
  left_inv := by rintro ⟨i,k⟩; simp
  right_inv := by rintro ⟨⟨i,c⟩,h⟩; apply Subtype.ext; simp [Nat.add_sub_of_le h.1]

private theorem stepLR {r : ℕ} (a b : Shape r) : LR a b (plus a b) := by
  refine ⟨fun i => Nat.le_add_right _ _, rowTab a b, ?_, ?_, ?_⟩
  · intro x y h _; exact le_of_eq h
  · intro x y h _; exact h
  · intro i j h k; left; change i < j; omega

theorem OMA.solution : type_of% @OMA.S_mo_154537.main := by
  intro r hr a bs
  induction bs generalizing a with
  | nil => exact ⟨a,rfl,by simp⟩
  | cons b bs ih =>
    obtain ⟨d,hd,hle⟩ := ih (plus a b)
    refine ⟨d, ⟨plus a b,stepLR a b,hd⟩, ?_⟩
    simpa [plus, Nat.add_assoc] using hle

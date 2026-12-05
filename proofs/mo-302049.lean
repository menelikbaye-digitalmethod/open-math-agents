import OMAStatements.S_mo_302049
import Mathlib
open OMA.S_mo_302049
namespace Spine
mutual
def enc : FTree → Blocks
  | .leaf => .tip
  | .fork l r t => .push (enc r) (encL t) (enc l)
def encL : FList → Kids
  | .nil => .nil
  | .cons h t => .cons (enc h) (encL t)
end
mutual
def dec : Blocks → FTree
  | .tip => .leaf
  | .push h t s => .fork (dec s) (dec h) (decL t)
def decL : Kids → FList
  | .nil => .nil
  | .cons h t => .cons (dec h) (decL t)
end
mutual
theorem leftInv : ∀ t, dec (enc t) = t
  | .leaf => rfl
  | .fork l r t => by simp [enc, dec, leftInv l, leftInv r, leftL t]
theorem leftL : ∀ t, decL (encL t) = t
  | .nil => rfl
  | .cons h t => by simp [encL, decL, leftInv h, leftL t]
end
mutual
theorem rightInv : ∀ t, enc (dec t) = t
  | .tip => rfl
  | .push h t s => by simp [dec, enc, rightInv h, rightInv s, rightL t]
theorem rightL : ∀ t, encL (decL t) = t
  | .nil => rfl
  | .cons h t => by simp [encL, decL, rightInv h, rightL t]
end
theorem lenEq : ∀ t, (encL t).len = t.len
  | .nil => rfl
  | .cons h t => by simp [encL, Kids.len, FList.len, lenEq t]
mutual
theorem wt : ∀ t, (enc t).vertices = t.leaves ∧ (enc t).sizes.map Nat.succ = t.arities
  | .leaf => by simp [enc, Blocks.vertices, FTree.leaves, Blocks.sizes, FTree.arities]
  | .fork l r t => by
    simp [enc, Blocks.vertices, FTree.leaves, Blocks.sizes, FTree.arities, (wt l).1, (wt l).2, (wt r).1, (wt r).2, (wtL t).1, (wtL t).2, lenEq]
theorem wtL : ∀ t, (encL t).vertices = t.leaves ∧ (encL t).sizes.map Nat.succ = t.arities
  | .nil => by simp [encL, Kids.vertices, FList.leaves, Kids.sizes, FList.arities]
  | .cons h t => by simp [encL, Kids.vertices, FList.leaves, Kids.sizes, FList.arities, (wt h).1, (wt h).2, (wtL t).1, (wtL t).2]
end
end Spine
theorem OMA.solution : type_of% @OMA.S_mo_302049.main := by
  exact ⟨⟨Spine.enc, Spine.dec, Spine.leftInv, Spine.rightInv⟩, Spine.wt⟩

import Mathlib
/-! # Refined f- and h-partition polynomials of the associahedra
https://mathoverflow.net/questions/302049

Use the polygon-dual (Schröder tree) model on the f side and the plane tree
model on the h side. Expand the reciprocal weight at a vertex of outdegree k
by cutting its ordered children into nonempty consecutive blocks: a block of
size j carries the internal-node label j+1. Thus compositions of k index the
terms of its refined binomial convolution.
-/
namespace OMA.S_mo_302049
mutual
inductive FTree where
  | leaf
  | fork (left right : FTree) (more : FList)
inductive FList where
  | nil
  | cons (head : FTree) (tail : FList)
end
mutual
/-- A plane rooted tree, specified by the block-list of its root. `push`
adds one nonempty block before the existing blocks of that same root. -/
inductive Blocks where
  | tip
  | push (first : Blocks) (others : Kids) (rest : Blocks)
inductive Kids where
  | nil
  | cons (head : Blocks) (tail : Kids)
end

def FList.len : FList → ℕ
  | .nil => 0
  | .cons _ t => t.len + 1
def Kids.len : Kids → ℕ
  | .nil => 0
  | .cons _ t => t.len + 1
mutual
def FTree.leaves : FTree → ℕ
  | .leaf => 1
  | .fork l r t => l.leaves + r.leaves + t.leaves
def FList.leaves : FList → ℕ
  | .nil => 0
  | .cons h t => h.leaves + t.leaves
end
mutual
def Blocks.vertices : Blocks → ℕ
  | .tip => 1
  | .push h t s => s.vertices + h.vertices + t.vertices
def Kids.vertices : Kids → ℕ
  | .nil => 0
  | .cons h t => h.vertices + t.vertices
end
mutual
def FTree.arities : FTree → Multiset ℕ
  | .leaf => 0
  | .fork l r t => (t.len+2) ::ₘ (l.arities + r.arities + t.arities)
def FList.arities : FList → Multiset ℕ
  | .nil => 0
  | .cons h t => h.arities + t.arities
end
mutual
def Blocks.sizes : Blocks → Multiset ℕ
  | .tip => 0
  | .push h t s => (t.len+1) ::ₘ (s.sizes + h.sizes + t.sizes)
def Kids.sizes : Kids → Multiset ℕ
  | .nil => 0
  | .cons h t => h.sizes + t.sizes
end

theorem main : ∃ e : FTree ≃ Blocks, ∀ t,
    (e t).vertices = t.leaves ∧ (e t).sizes.map Nat.succ = t.arities := by sorry
end OMA.S_mo_302049

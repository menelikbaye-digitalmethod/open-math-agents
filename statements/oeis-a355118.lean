import Mathlib

namespace OMA.S_oeis_a355118

/-- A choice of ordering of the two children is used only to present each rooted binary tree. -/
inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving DecidableEq

def leaves : Tree → ℕ
  | .leaf => 1
  | .node u v => leaves u + leaves v

/-- Child order is forgotten at every internal vertex. -/
inductive Iso : Tree → Tree → Prop where
  | leaf : Iso .leaf .leaf
  | aligned {a b c d} : Iso a c → Iso b d → Iso (.node a b) (.node c d)
  | crossed {a b c d} : Iso a d → Iso b c → Iso (.node a b) (.node c d)

/-- A restriction at a complete cut either stops at the root or takes a cut in each branch. -/
inductive Cut : Tree → Tree → Prop where
  | stop (t) : Cut t .leaf
  | branches {a b c d} : Cut a c → Cut b d → Cut (.node a b) (.node c d)

def joinCode (a b : ℕ) : ℕ := Nat.pair (min a b) (max a b) + 1

def shapeCode : Tree → ℕ
  | .leaf => 0
  | .node u v => joinCode (shapeCode u) (shapeCode v)

def pairs (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun q => joinCode q.1 q.2)

def restrictions : Tree → Finset ℕ
  | .leaf => {0}
  | .node u v => insert 0 (pairs (restrictions u) (restrictions v))

/-- The one-lineage cut above the root is excluded from the entering root configurations. -/
def configurations (t : Tree) : ℕ := ((restrictions t).erase 0).card
def maxSeq (n : ℕ) : ℕ := if n < 9 then
    [0,0,1,2,3,5,7,11,15].getD n 0
  else (23 + 8*(n%3) + 2*(n%3)^2) * 3^(n/3-3)

def overlapLoss (i j : ℕ) : ℕ :=
  if 3 ≤ i ∧ 3 ≤ j then 3 else if 2 ≤ i ∧ 2 ≤ j then 1 else 0
/-- The exact extremum over all matching tree shapes, with its OEIS closed form. -/
def Statement : Prop :=
  (∀ u v, shapeCode u = shapeCode v ↔ Iso u v) ∧
  (∀ t x, x ∈ restrictions t ↔ ∃ u, Cut t u ∧ shapeCode u = x) ∧
  (∀ n : ℕ, 0 < n →
    IsGreatest {k : ℕ | ∃ t, leaves t = n ∧ configurations t = k} (maxSeq n)) ∧
  (∀ n : ℕ, 2 ≤ n → maxSeq n =
    (2*(n%3)^2+8*(n%3)+23)*3^(n/3)/27) ∧
  (∀ n : ℕ, 9 ≤ n → 3^n ≤ 2*(maxSeq n)^3 ∧ (maxSeq n)^3 ≤ 3^n)

theorem main : Statement := by sorry

end OMA.S_oeis_a355118

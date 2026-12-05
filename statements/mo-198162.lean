import Mathlib

namespace OMA.S_mo_198162

inductive Tree
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

open Tree

def nodes : Tree → ℕ
  | leaf => 0
  | fork l r => nodes l + nodes r + 1

/-- Number of leaves below an address, with zero for an absent address. -/
def leavesAt : Tree → List Bool → ℕ
  | t, [] => nodes t + 1
  | leaf, _ :: _ => 0
  | fork l r, b :: w => leavesAt (if b then r else l) w

def below (a b : Tree) : Prop := ∀ w, leavesAt a w ≤ leavesAt b w

def monotoneTree : Tree → Prop
  | leaf => True
  | fork l r => monotoneTree l ∧ monotoneTree r ∧ below l (fork l r) ∧ below r (fork l r)

def fits : Tree → Tree → Bool
  | leaf, _ => true
  | fork _ _, leaf => false
  | fork a b, fork c d => fits a c && fits b d

def compatible (l r : Tree) : Bool :=
  (match l with | leaf => true | fork _ b => fits b r) &&
  (match r with | leaf => true | fork c _ => fits c l)

/-- Level k contains trees with k internal nodes, hence k+1 leaves. -/
def level : (k : ℕ) → Finset Tree
  | 0 => {leaf}
  | k + 1 => Finset.univ.biUnion fun i : Fin (k + 1) =>
      ((level i.val ×ˢ level (k - i.val)).filter
        fun p => compatible p.1 p.2).image (fun p => fork p.1 p.2)
termination_by k => k
decreasing_by all_goals have := i.isLt; omega

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card {t : Tree // nodes t + 1 = n ∧ monotoneTree t} = (level (n - 1)).card := by
  sorry

end OMA.S_mo_198162

import Mathlib

/-!
# Short top arches in a semi-meander (OEIS A276051)

Source: https://oeis.org/A276051 and https://oeis.org/A000682
Credit: Roger Ford, August 17, 2016.

A top matching is encoded by its unique ordered forest of nested arches.
The bottom matching is the rainbow. The two matchings must form one
connected loop. The top arches of length one are the leaves; the internal
exposed leaves omit the first and last exposed arches. M counts connected
layouts and H counts their leaves with multiplicity. The membership and
no-duplicates clauses ensure that the finite enumeration gives the actual
graph counts. An integer equality avoids truncated subtraction.
-/

namespace OMA.S_oeis_a276051
open List


inductive Forest
  | nil
  | node (inside rest : Forest)
  deriving DecidableEq, Repr

namespace Forest

def roots : Forest → List Forest
  | nil => []
  | node t r => t :: roots r

def fromRoots : List Forest → Forest
  | [] => nil
  | t::r => node t (fromRoots r)

def size : Forest → ℕ
  | nil => 0
  | node t r => t.size+r.size+1

def leaves : Forest → ℕ
  | nil => 0
  | node t r => t.leaves+r.leaves+if t=nil then 1 else 0

def rootLeaf (f : Forest) : ℕ := if f=nil then 1 else 0
def leafCount (s : List Forest) : ℕ := (s.map (fun f => f.leaves+f.rootLeaf)).sum
def shortRoots (s : List Forest) : ℕ := (s.map rootLeaf).sum
def firstShort (s : List Forest) : ℕ := match s with | [] => 0 | t::_ => t.rootLeaf
def lastShort (s : List Forest) := firstShort s.reverse
def internalShort (s : List Forest) := shortRoots (s.drop 1 |>.dropLast)

def weight (s : List Forest) := (s.map (fun f => f.size+1)).sum

end Forest

open Forest


structure Cut where
  left : List Forest
  middle : Forest
  right : List Forest
  deriving DecidableEq, Repr

def Cut.parent (c : Cut) := c.left++c.middle::c.right


def Cut.child (c : Cut) := fromRoots c.left :: (c.middle.roots++[fromRoots c.right])

def cuts : List Forest → List Cut
  | [] => []
  | t::r => ⟨[],t,r⟩ :: (cuts r).map fun c => {c with left:=t::c.left}

def layouts : ℕ → List (List Forest)
  | 0 => [[.nil]]
  | n+1 => (layouts n).flatMap fun s => (cuts s).map Cut.child

-- The index is one less than the number of arches.
def M : ℕ → ℕ
  | 0 => 0
  | n+1 => (layouts n).length

def H : ℕ → ℕ
  | 0 => 0
  | n+1 => ((layouts n).map leafCount).sum

def topEdges : Forest → ℕ → Set (ℕ × ℕ)
  | .nil, _ => ∅
  | .node t r, o => {(o,o+2*t.size+1)} ∪ topEdges t (o+1) ∪ topEdges r (o+2*t.size+2)

abbrev edges (s : List Forest) (o : ℕ) := topEdges (fromRoots s) o

def rainbow (o k : ℕ) : Set (ℕ × ℕ) :=
  {p | o ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < o+2*k ∧ p.1+p.2+1=2*o+2*k}

abbrev Path (E : Set (ℕ × ℕ)) (x y : ℕ) := Relation.EqvGen (fun a b => (a,b)∈E) x y
abbrev interval (o k x : ℕ) := o ≤ x ∧ x < o+2*k


def connectedAt (s : List Forest) (o : ℕ) : Prop :=
  ∀ x y, interval o (weight s) x → interval o (weight s) y →
    Path (edges s o ∪ rainbow o (weight s)) x y

theorem main : (∀ n : ℕ, (layouts n).Nodup) ∧
    (∀ n s o, s∈layouts n ↔ Forest.weight s=n+1 ∧ connectedAt s o) ∧
    ∀ n : ℕ, 3≤n →
      (H (n+1):ℤ)=((layouts (n-1)).map (fun s => (s.length:ℤ)*Forest.leafCount s-Forest.internalShort s)).sum
        +2*M n-2*M (n-1) := by
  sorry

end OMA.S_oeis_a276051

import Mathlib

/-!
# Ford’s two-concentric-arch conjectures
Source: https://oeis.org/A354387 and https://oeis.org/A339179 (Roger Ford).
A forest is the unique decomposition of a noncrossing arch configuration.
The list layouts k generates ordinary rainbow semi-meanders with k+1 arches,
and doubled m starts with the two concentric top arches and uses the same
exterior splitting operation. The connectedAt clause identifies layouts with
top matchings whose union with the lower rainbow is connected. Both lists are
duplicate-free. secondShort tests for an upper unit arch from the second
boundary point to the third. The triangle counts first-short configurations
with exactly k exterior arches. In the two original claims n=m+2.
-/

namespace OMA.S_oeis_a354387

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

def rootLeaf (f : Forest) : ℕ := if f=nil then 1 else 0

def firstShort (s : List Forest) : ℕ := match s with | [] => 0 | t::_ => t.rootLeaf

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

def topEdges : Forest → ℕ → Set (ℕ × ℕ)
  | .nil, _ => ∅
  | .node t r, o => {(o,o+2*t.size+1)} ∪ topEdges t (o+1) ∪ topEdges r (o+2*t.size+2)

abbrev edges (s : List Forest) (o : ℕ) := topEdges (fromRoots s) o

def rainbow (o k : ℕ) : Set (ℕ × ℕ) :=
  {p | o  ≤  p.1 ∧ p.1 < p.2 ∧ p.2 < o+2*k ∧ p.1+p.2+1=2*o+2*k}

abbrev Path (E : Set (ℕ × ℕ)) (x y : ℕ) := Relation.EqvGen (fun a b => (a,b)∈E) x y

abbrev interval (o k x : ℕ) := o  ≤  x ∧ x < o+2*k

def connectedAt (s : List Forest) (o : ℕ) : Prop :=
  ∀ x y, interval o (weight s) x → interval o (weight s) y →
    Path (edges s o ∪ rainbow o (weight s)) x y

def connectedWith (L : ℕ → ℕ → Set (ℕ × ℕ)) (s : List Forest) (o : ℕ) : Prop :=
  ∀ x y,interval o (weight s) x → interval o (weight s) y →
    Path (edges s o ∪ L o (weight s)) x y

def twoShort (o k : ℕ) : Set (ℕ × ℕ) :=
  {p | (p∈rainbow o k ∧ (p.1+2<o+k)) ∨
    (k ≥ 2 ∧ ((p.1+2=o+k ∧ p.2+1=o+k) ∨ (p.1=o+k ∧ p.2=o+k+1)))}

def doubled : ℕ → List (List Forest)
  | 0 => [[.node .nil .nil]]
  | n+1 => (doubled n).flatMap fun s => (cuts s).map Cut.child

def secondShort : List Forest → ℕ
  | t::_ => firstShort t.roots
  | [] => 0

def firstByGroups (ss : List (List Forest)) (k : ℕ) : ℤ :=
  (ss.map (fun s => if s.length=k then (firstShort s:ℤ) else 0)).sum

def fordTriangle (n k : ℕ) : ℤ := firstByGroups (layouts (n-1)) k

theorem main :
    (∀ n, (layouts n).Nodup ∧ (doubled n).Nodup) ∧
    (∀ n s o,s∈layouts n ↔ Forest.weight s=n+1 ∧ connectedAt s o) ∧
    (∀ m,(doubled m).length=((layouts (m+2)).filter fun t => secondShort t==1).length) ∧
    ∀ m,((doubled m).length:ℤ)=
      ∑ k∈Finset.Icc 2 ((m+4)/2),fordTriangle (m+2) k*((k-1:ℕ):ℤ) := by
  sorry

end OMA.S_oeis_a354387

import Mathlib

namespace OMA.S_oeis_a272459

abbrev V := ℤ × ℤ

def lensq (p : V) : ℤ := p.1^2+p.2^2
def dot (p q : V) : ℤ := p.1*q.1+p.2*q.2
def det2 (p q : V) : ℤ := p.1*q.2-p.2*q.1

def vectors (n : ℕ) : List V :=
  let r := (List.range (2*n+1)).map fun (k : ℕ) => (k:ℤ)-n
  r.flatMap fun x => r.map fun y => (x,y)

/-- Directed short and long parallel bases, each pointing in the positive
lexicographic direction. The quadrilateral's vertices are 0,u,t,t+v. -/
structure Placement where
  u : V
  v : V
  t : V
  deriving DecidableEq, Repr

def positiveDirection (u : V) : Bool := decide (0<u.1 ∨ u.1=0 ∧ 0<u.2)

def bases (n : ℕ) : List (V × V) :=
  let pos := (vectors n).filter positiveDirection
  pos.flatMap fun u => (pos.filter fun v => decide (det2 u v=0 ∧ lensq u<lensq v)).map (u,·)

def span (a b c : ℤ) : ℤ := max (max 0 a) (max b c) - min (min 0 a) (min b c)

/-- The doubled midpoint displacement is nonzero and perpendicular to the bases.
The coordinate spans characterize translations into the closed n-by-n grid. -/
def fits (n : ℕ) (p : Placement) : Bool :=
  let z := p.t+p.v
  let h := p.t+z-p.u
  decide (h≠(0,0) ∧ dot p.u h=0 ∧ span p.u.1 p.t.1 z.1 ≤ n ∧ span p.u.2 p.t.2 z.2 ≤ n)

def placements (n : ℕ) : List Placement := (bases n).flatMap fun b =>
  ((vectors n).map fun t => Placement.mk b.1 b.2 t).filter (fits n)

/-- The six pairwise squared Euclidean distances in the order 01,02,03,12,13,23. -/
structure Distances where
  d01 : ℤ
  d02 : ℤ
  d03 : ℤ
  d12 : ℤ
  d13 : ℤ
  d23 : ℤ
  deriving DecidableEq, Repr

def record (p : Placement) : Distances :=
  let z := p.t+p.v
  ⟨lensq p.u,lensq p.t,lensq z,lensq (p.u-p.t),lensq (p.u-z),lensq p.v⟩

def Distances.atPair (s : Distances) : Fin 4 → Fin 4 → ℤ
  | 0,1 | 1,0 => s.d01
  | 0,2 | 2,0 => s.d02
  | 0,3 | 3,0 => s.d03
  | 1,2 | 2,1 => s.d12
  | 1,3 | 3,1 => s.d13
  | 2,3 | 3,2 => s.d23
  | _,_ => 0

/-- A congruence is a bijection of the four vertices preserving squared Euclidean distances. -/
def congruence : Setoid Distances where
  r a b := ∃ e : Equiv.Perm (Fin 4), ∀ i j, a.atPair i j = b.atPair (e i) (e j)
  iseqv := ⟨fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩,
    fun ⟨e,h⟩ => ⟨e.symm,fun i j => by simpa using (h (e.symm i) (e.symm j)).symm⟩,
    fun ⟨e,h⟩ ⟨f,k⟩ => ⟨e.trans f,fun i j => (h i j).trans (k _ _)⟩⟩

def records (n : ℕ) : List Distances := ((placements n).map record).eraseDups

/-- A single integer shift places all four coordinates between 0 and n. -/
def axisFits (n : ℕ) (u t z : ℤ) : Prop := ∃ o : ℤ,
  0 ≤ o ∧ o ≤ n ∧ 0 ≤ o+u ∧ o+u ≤ n ∧ 0 ≤ o+t ∧ o+t ≤ n ∧ 0 ≤ o+z ∧ o+z ≤ n

/-- Genuine integer grid vertices after translation, unequal nonzero parallel
bases, and a nonzero common perpendicular through the two midpoints. -/
def genuine (n : ℕ) (p : Placement) : Prop :=
  let z := p.t+p.v
  let h := p.t+z-p.u
  positiveDirection p.u ∧ positiveDirection p.v ∧ det2 p.u p.v=0 ∧ lensq p.u<lensq p.v ∧
  h≠(0,0) ∧ dot p.u h=0 ∧ axisFits n p.u.1 p.t.1 z.1 ∧ axisFits n p.u.2 p.t.2 z.2

noncomputable def count (n : ℕ) : ℕ :=
  Set.ncard {q : Quotient congruence | ∃ p, genuine n p ∧ Quotient.mk congruence (record p) = q}

/-- A032438, A143785 at its original positive offset, and the tetrahedral numbers. -/
def a032438 (n : ℕ) := n^2-((n+1)/2)^2
def a143785 (n : ℕ) := (n+2)*((n+1)^2/4)
def tetra (n : ℕ) := (n+2).choose 3

def first (n : ℕ) := (∑ k ∈ Finset.range (n+1), a032438 k)+tetra (n-1)
def second (n : ℕ) := a143785 (n-2)+tetra (n-1)

theorem main : count 4 = 19 ∧ first 4 = 30 ∧ second 4 = 18 ∧
    (¬ ∀ n ≥ 2, count n = first n) ∧ (¬ ∀ n ≥ 3, count n = second n) := by
  sorry

end OMA.S_oeis_a272459

import Mathlib

/-!
# A160120: Dyadic Y-toothpick geometry

Source: https://oeis.org/A160120
Growth rule: David Applegate's NORMAL A160120 implementation in
https://oeis.org/A139250/a139250.anim.html

The lattice basis has unit length and angle 120 degrees. The three directed
unit arms are e₁, e₂ and −e₁−e₂. The next centers are sites first contacted by
exactly one of the present generation's arms. Seen sites also include sites
blocked by simultaneous contacts. Stage index zero is the center born in
round one.

At round 2^(k+1), each of the three rotated rhombi of side h=2^k has its
full outline, and the combined regular hexagon first closes at that round.
The depth function is the directed lattice distance from the origin. Its
sublevel of height m=2^(k+1)−1 is the closed equilateral triangle with
vertices m e₁, m e₂ and m e₃. All arms stay in it except the prescribed
exterior unit arms. Those arms form its simple zigzag outline of 6m sides
with three dangling unit spokes, the half-toothpicks in the OEIS wording.
The formula for enclosedArea is the signed determinant sum of the zigzag
polygon, excluding the spokes, in elementary triangle units. The three
conjectures are expressed by dyadicGeometry.
-/

namespace OMA.S_oeis_a160120

open scoped BigOperators

abbrev Point := ℤ × ℤ

def e₁ : Point := (1,0)
def e₂ : Point := (0,1)
def e₃ : Point := (-1,-1)

def rot (p : Point) : Point := (-p.2,p.1-p.2)

def depth (p : Point) : ℤ :=
  max (p.1+p.2) (max (p.1-2*p.2) (p.2-2*p.1))

structure Stage where
  born : Set Point
  seen : Set Point

def oneOf (a b c : Prop) : Prop :=
  (a ∧ ¬ b ∧ ¬ c) ∨ (b ∧ ¬ c ∧ ¬ a) ∨ (c ∧ ¬ a ∧ ¬ b)

def step (s : Stage) : Stage where
  born := {p | p ∉ s.seen ∧ oneOf (p-e₁ ∈ s.born) (p-e₂ ∈ s.born) (p-e₃ ∈ s.born)}
  seen := {p | p ∈ s.seen ∨ p-e₁ ∈ s.born ∨ p-e₂ ∈ s.born ∨ p-e₃ ∈ s.born}

def stage : ℕ → Stage
  | 0 => ⟨{(0,0)}, {(0,0)}⟩
  | t+1 => step (stage t)

def edge (n : ℕ) (p q : Point) : Prop :=
  (∃ t < n, p ∈ (stage t).born) ∧ (q=p+e₁ ∨ q=p+e₂ ∨ q=p+e₃)

def basicOuter (m : ℕ) (p q : Point) : Prop :=
  ∃ a b : ℕ, a+b=m ∧ p=((a:ℤ),(b:ℤ)) ∧ (q=p+e₁ ∨ (0<a ∧ q=p+e₂))

def outer (m : ℕ) (p q : Point) : Prop :=
  basicOuter m p q ∨ basicOuter m (rot p) (rot q) ∨
    basicOuter m (rot (rot p)) (rot (rot q))

def rotN (r : Fin 3) (p : Point) : Point :=
  if r.val=0 then p else if r.val=1 then rot p else rot (rot p)

def cross (p q : Point) : ℤ := p.1*q.2-p.2*q.1

def firstVertex (m i : ℕ) : Point := ((i:ℤ),(m:ℤ)-i)
def toothVertex (m i : ℕ) : Point := ((i:ℤ)+1,(m:ℤ)-i)

def enclosedArea (m : ℕ) : ℤ :=
  -(∑ r : Fin 3, ∑ i ∈ Finset.range m,
    (cross (rotN r (firstVertex m i)) (rotN r (toothVertex m i)) +
      cross (rotN r (toothVertex m i)) (rotN r (firstVertex m (i+1)))))

def allRhombi (n h : ℕ) : Prop :=
  ∀ r : Fin 3, ∀ j : ℕ, j<h →
    edge n (rotN r ((j:ℤ),0)) (rotN r ((j:ℤ)+1,0)) ∧
    edge n (rotN r (0,(j:ℤ))) (rotN r (0,(j:ℤ)+1)) ∧
    edge n (rotN r ((j:ℤ),(h:ℤ))) (rotN r ((j:ℤ)+1,(h:ℤ))) ∧
    edge n (rotN r ((h:ℤ),(j:ℤ))) (rotN r ((h:ℤ),(j:ℤ)+1))

def exterior (n : ℕ) : Set (Point × Point) :=
  {pq | edge n pq.1 pq.2 ∧ depth pq.2 = (n:ℤ)}

def dyadicGeometry (k : ℕ) : Prop :=
  let t : ℕ := 2^(k+1)
  let h : ℕ := 2^k
  let m := t-1
  allRhombi t h ∧ ¬ allRhombi (t-1) h ∧
  (∀ p q, edge t p q → depth p < (t:ℤ) ∧ depth q ≤ (t:ℤ)) ∧
  exterior t = {pq | outer m pq.1 pq.2} ∧
  (exterior t).encard = ((6*m+3 : ℕ) : ℕ∞) ∧
  enclosedArea m = 6*(h:ℤ)*(m:ℤ)

theorem main : ∀ k : ℕ, dyadicGeometry k := by
  sorry

end OMA.S_oeis_a160120

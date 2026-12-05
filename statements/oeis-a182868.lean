import Mathlib

namespace OMA.S_oeis_a182868

/-- The four named rows, with their first published term indexed by zero.
The reduced numerator of (t-4)/t at t=0 is the source's distinguished -1. -/
def row (f : Fin 4) (i : ℕ) : ℤ :=
  let t := i * (i + (![1,3,1,5] : Fin 4 → ℕ) f)
  ((t : ℤ) - (if f=2 then 4 else 0)) / (t.gcd 4 : ℕ)

/-- Four clockwise unit directions, starting east. -/
def dir (j : ℕ) : ℤ × ℤ :=
  if j%4=0 then (1,0) else if j%4=1 then (0,-1)
  else if j%4=2 then (-1,0) else (0,1)

def legLength (j : ℕ) := j/2+1

/-- Unit steps taken and lattice point reached before each leg. -/
def corner : ℕ → ℕ × (ℤ × ℤ)
  | 0 => (0,(0,0))
  | j+1 =>
    let (t,(x,y)) := corner j
    let l := legLength j
    (t+l,(x+l*(dir j).1,y+l*(dir j).2))

/-- Read the label at a visited lattice point, including points inside legs. -/
def At (origin stride label : ℤ) (p : ℤ × ℤ) : Prop :=
  ∃ j k : ℕ, k ≤ legLength j ∧
    label = origin+stride*((corner j).1 + k : ℕ) ∧
    p = ((corner j).2.1+k*(dir j).1,(corner j).2.2+k*(dir j).2)

/-- Cardinal points in clockwise order from east. -/
def axis (d : Fin 4) (r : ℕ) : ℤ × ℤ :=
  (![(r,0),(0,-(r:ℤ)),(-(r:ℤ),0),(0,r)] : Fin 4 → ℤ × ℤ) d

def site (f j : Fin 4) (r : ℕ) : ℤ × ℤ :=
  let d : Fin 4 := if f=1 then 3+j else if f=3 then j else 2+j
  let R := if f=1 then (if j=0 then r else r+1)
           else if f=3 then r+1 else (if j.val < 2 then r else r+1)
  axis d R

def stride (f j : Fin 4) : ℤ :=
  if f=1 then (if j.val < 2 then 1 else 2)
  else (if j=1 ∨ j=2 then 2 else 1)

def center (f j : Fin 4) : ℤ :=
  if stride f j=1 then (if f.val<2 then 0 else -1)
  else (![1,-1,-1,-3] : Fin 4 → ℤ) f

/-- Actual coordinates in two fixed spirals both centered at -1:
successive integers for stride one and odd integers for stride two. -/
def fixedSite (f j : Fin 4) (r : ℕ) : ℤ × ℤ :=
  let R : ℤ := r+1
  let t : ℤ := r
  let W := if r=0 then ((1,0) : ℤ × ℤ) else (-t,1)
  ((![
    ![W,(1,t),(R,-1),(-1,-R)],
    ![(1,t),(R,-1),(0,-R),(-R,0)],
    ![(-t,0),(0,t),(R,0),(0,-R)],
    ![(R,0),(1,-R),(-R,-1),(0,R)]
  ] : Fin 4 → Fin 4 → ℤ × ℤ) f) j

def Statement : Prop :=
  ∀ (f j : Fin 4) (r : ℕ),
    At (center f j) (stride f j) (row f (4*r+j.val)) (site f j r) ∧
    At (-1) (stride f j) (row f (4*r+j.val)) (fixedSite f j r)

theorem main : Statement := by sorry

end OMA.S_oeis_a182868

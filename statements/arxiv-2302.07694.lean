import Mathlib

namespace OMA.S_arxiv_2302_07694

abbrev Word := List Nat

def partition (shape : List Nat) : Prop :=
  shape.Pairwise (· ≥ ·) ∧ ∀ r ∈ shape, 0 < r

/-- Enumerate standard tableaux by removing the corner containing the largest entry. -/
def fillings : Nat → List Nat → List (List (List Nat))
  | 0, shape => [shape.map (fun _ => [])]
  | n+1, shape => (List.range shape.length).flatMap fun i =>
      let r := shape[i]?.getD 0
      if r > shape[i+1]?.getD 0 then
        (fillings n (shape.set i (r-1))).map fun t => t.modify i (· ++ [n+1])
      else []

def rowWords (shape : List Nat) : List Word :=
  (fillings shape.sum shape).map fun t => t.reverse.flatten

def parts (w : Word) : Nat :=
  if w.isEmpty then 0 else 1 + ((List.range (w.length-1)).filter fun j =>
    w.idxOf (j+2) < w.idxOf (j+1)).length

/-- Cancel each upper letter against the next available lower letter in the interval. -/
def unpaired (mid : Nat) (letters : Word) : Nat × List Nat :=
  letters.foldl (fun (st : Nat × List Nat) x =>
    if x > mid then (st.1+1, st.2)
    else if st.1 > 0 then (st.1-1, st.2) else (0, x :: st.2)) (0, [])

/-- The Dyck interval move of Brauner, Corteel, Daugherty and Schilling. -/
def intervalMove (w : Word) (a m : Nat) : Option Word := do
  let sub := w.filter fun x => a ≤ x && x ≤ a + 2*m
  let lo := sub.filter (· ≤ a+m)
  let hi := sub.filter (· > a+m)
  guard (0 < m ∧ a + 2*m ≤ w.length ∧ lo.Pairwise (· < ·) ∧ hi.Pairwise (· < ·))
  let (0, [u]) := unpaired (a+m) sub | none
  return w.map fun x => if x = u then u+m else if u < x && x ≤ u+m then x-1 else x

def successors (w : Word) : List Word :=
  (List.range w.length).flatMap fun j =>
    (List.range ((w.length-(j+1))/2)).filterMap fun k => intervalMove w (j+1) (k+1)

def multiplicity (w v : Word) : Nat :=
  ((successors w).contains v).toNat + ((successors v).contains w).toNat

/-- One elementary dual equivalence of color i swaps i with the farther neighbor. -/
def dualMove (w : Word) (i : Nat) : Word :=
  let a := w.idxOf (i-1)
  let b := w.idxOf i
  let c := w.idxOf (i+1)
  if min a c < b && b < max a c then w else
    let j := if Nat.dist a b > Nat.dist c b then i-1 else i+1
    w.map fun x => if x = i then j else if x = j then i else x

def dualCount (w v : Word) : Nat :=
  ((List.range (w.length-2)).filter fun k => dualMove w (k+2) == v).length

def dualComparison (shape : List Nat) : Prop :=
  ∀ w ∈ rowWords shape, ∀ v ∈ rowWords shape, w ≠ v →
    let r := dualCount w v
    let k := multiplicity w v
    (0 < r → r = k) ∧ (1 < k → r = k)

structure Graph where
  size : Nat
  arcs : List (Nat × Nat)
  deriving DecidableEq, Repr

def level (shape : List Nat) (s : Nat) : Graph :=
  let ws := (rowWords shape).filter (fun w => parts w == s)
  let es := ws.zipIdx.flatMap fun (w, i) =>
    let succ := successors w
    ws.zipIdx.filterMap fun (v, j) => if succ.contains v then some (i,j) else none
  ⟨ws.length, es⟩

def adjacent (g : Graph) (x y : Nat) : Bool :=
  g.arcs.contains (x,y) || g.arcs.contains (y,x)

def component (g : Graph) (v : Nat) : List Nat :=
  (List.range g.size).foldl (fun c _ => (List.range g.size).filter fun x =>
    c.contains x || c.any (adjacent g x)) [v]

def leaves (g : Graph) (c : List Nat) : List Nat :=
  c.filter fun x => (c.filter (adjacent g x)).length == 1

def isChain (g : Graph) (c : List Nat) : Prop :=
  (leaves g c).length = 2 ∧ ∀ x ∈ c,
    (c.filter fun y => g.arcs.contains (x,y)).length ≤ 1 ∧
    (c.filter fun y => g.arcs.contains (y,x)).length ≤ 1

def cycleEdges (vs : List Nat) : List (Nat × Nat) :=
  vs.zip (vs.drop 1 ++ vs.take 1)

def evenCycle (g : Graph) (c vs : List Nat) : Prop :=
  4 ≤ vs.length ∧ Even vs.length ∧ vs.Nodup ∧ (∀ x ∈ vs, x ∈ c) ∧
    ∀ e ∈ cycleEdges vs, adjacent g e.1 e.2 = true

def cycleUnion (g : Graph) (c : List Nat) : Prop :=
  c ≠ [] ∧ (∀ x ∈ c, ∃ vs, evenCycle g c vs ∧ x ∈ vs) ∧
    ∀ x ∈ c, ∀ y ∈ c, adjacent g x y = true →
      ∃ vs, evenCycle g c vs ∧ ((x,y) ∈ cycleEdges vs ∨ (y,x) ∈ cycleEdges vs)

def cyclesWithEnds (g : Graph) (c : List Nat) : Prop :=
  let ends := leaves g c
  (ends = [] ∨ (ends.length = 2 ∧ ∃ a ∈ ends, ∃ b ∈ ends, a ≠ b ∧
    (∀ x ∈ c, (x,a) ∉ g.arcs) ∧ ∀ x ∈ c, (b,x) ∉ g.arcs)) ∧
  cycleUnion g (c.filter fun x => !ends.contains x)

def levelStructure (g : Graph) : Prop :=
  (∀ i < g.size, (component g i).length = 1) ∨
  (∀ i < g.size, isChain g (component g i)) ∨
  (∀ i < g.size, cyclesWithEnds g (component g i))

theorem main : ∀ shape : List Nat, partition shape →
    dualComparison shape ∧ (∀ s : Nat, levelStructure (level shape s)) ∧
    (∀ w ∈ rowWords shape, ∀ v ∈ rowWords shape, 1 < multiplicity w v → parts w ≠ parts v) := by
  sorry

end OMA.S_arxiv_2302_07694

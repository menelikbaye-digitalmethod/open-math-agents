import Mathlib

namespace OMA.S_mo_266031

inductive Result where
  | blueLoss | redLoss | draw
  deriving DecidableEq, Repr

abbrev Edge := Nat × Nat

def vertices (n : Nat) : List Nat := List.range n

def edges (n : Nat) : List Edge :=
  (vertices n).flatMap fun u => ((vertices n).filter (Nat.blt u)).map fun v => (u,v)

def triangles (n : Nat) : List (Edge × Edge × Edge) :=
  (edges n).flatMap fun (u,v) => ((vertices n).filter (Nat.blt v)).map fun w => ((u,v),(u,w),(v,w))

def relabel (p : List Nat) (e : Edge) : Edge :=
  let a := p[e.1]!
  let b := p[e.2]!
  if Nat.ble a b then (a,b) else (b,a)

def edgeLE (e f : Edge) : Bool := Nat.blt e.1 f.1 || (e.1 == f.1 && Nat.ble e.2 f.2)

def safe (tris : List (Edge × Edge × Edge)) (colored : List Edge) (e : Edge) : Bool :=
  !tris.any fun (a,b,c) => (e :: colored).contains a && (e :: colored).contains b && (e :: colored).contains c

/-- Enumerate the move sequences modulo vertex relabeling, recording each game's length and
outcome. A prefix is fixed pointwise by the relabelings left in `stab`, omitting the identity which cannot affect comparisons. Within each
orbit of extensions, only its lexicographically least edge is taken. This gives the
lexicographically least complete history in every relabeling class: any permutation taking
one canonical history to another would have to give a smaller edge at the first difference
while fixing the common prefix. Each relabeling preserves the no-monochromatic-triangle rule.
At a forced loss, the losing move is included in the history; a full board reached safely is a draw.
`fuel` is the initial number of edges minus the number of moves already made. -/
def terminal (tris : List (Edge × Edge × Edge)) : Nat → Bool → List Edge → List Edge →
    List Edge → List (List Nat) → List (Nat × Result)
  | 0, _, _, _, _, _ => [(0, .draw)]
  | m+1, blueTurn, blue, red, free, stab =>
    let legal := free.filter (safe tris (if blueTurn then blue else red))
    let isCanon := fun e => stab.all (fun p => edgeLE e (relabel p e))
    match legal with
    | [] => (free.filter isCanon).map fun _ => (1, if blueTurn then .blueLoss else .redLoss)
    | _ :: _ => (legal.filter isCanon).flatMap fun e =>
      (terminal tris m (!blueTurn) (if blueTurn then e :: blue else blue)
        (if blueTurn then red else e :: red) (free.erase e) (stab.filter fun p => relabel p e == e)).map
        (fun (k,r) => (k+1,r))

def insertPositions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | a :: l => (x :: a :: l) :: ((insertPositions x l).map (a :: ·))

def allOrderings : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => (allOrderings l).flatMap (insertPositions x)

def games (n : Nat) : List (Nat × Result) :=
  terminal (triangles n) (edges n).length true [] [] (edges n) ((allOrderings (vertices n)).filter (· != vertices n))

structure Summary where
  total : Nat := 0
  length8 : Nat := 0
  length9 : Nat := 0
  length10 : Nat := 0
  otherLength : Nat := 0
  blueLosses : Nat := 0
  redLosses : Nat := 0
  draws : Nat := 0
  deriving DecidableEq, Repr

def summarize (games : List (Nat × Result)) : Summary :=
  games.foldl (fun s (k,r) =>
    let s := { s with total := s.total + 1 }
    let s := match k with
      | 8 => { s with length8 := s.length8 + 1 }
      | 9 => { s with length9 := s.length9 + 1 }
      | 10 => { s with length10 := s.length10 + 1 }
      | _ => { s with otherLength := s.otherLength + 1 }
    match r with
    | .blueLoss => { s with blueLosses := s.blueLosses + 1 }
    | .redLoss => { s with redLosses := s.redLosses + 1 }
    | .draw => { s with draws := s.draws + 1 }) {}

/-- K₅ has 9576 distinguishable games. Length 8, 9 and 10 have respective
probabilities 72/9576, 3744/9576 and 5760/9576 under the uniform measure.
The outcome totals correspond to losses for A, losses for B, and draws. -/
theorem main : summarize (games 5) = ⟨9576, 72, 3744, 5760, 0, 3744, 4392, 1440⟩ := by
  sorry

end OMA.S_mo_266031

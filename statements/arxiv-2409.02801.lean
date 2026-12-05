import Mathlib

namespace OMA.S_arxiv_2409_02801

abbrev Partition := List Nat
abbrev Multipartition := List Partition

def valid (h corner : Nat) (p : Partition) : Bool :=
  (p.zip (p.drop 1 ++ [0])).all fun (a, b) =>
    0 < a && b ≤ a && a - b < h && (corner != 0 || a != b || a % h == 0)

def residue (n corner row col : Nat) : Nat :=
  let h : Int := 2 * (n : Int) + 1
  let x : Int := if corner == 0 then col else (corner : Int) + col - row + 1
  min (((x - 1) % h).toNat) (((-x) % h).toNat)

structure Node where
  part : Nat
  row : Nat
  col : Nat
  add : Bool
  deriving DecidableEq, Repr

def change (p : Partition) (row : Nat) (add : Bool) : Partition :=
  if row == p.length then p ++ [1]
  else if !add && p[row]! == 1 && row + 1 == p.length then p.take row
  else p.set row (if add then p[row]! + 1 else p[row]! - 1)

def nodes (n i j k : Nat) (p : Partition) : List Node :=
  ((List.range (p.length + 1)).flatMap fun row =>
    [true, false].filterMap fun add =>
      let length := p[row]?.getD 0
      let col := if add then length + 1 else length
      if col != 0 && residue n i (row + 1) col == j &&
          valid (2*n+1) i (change p row add) then some ⟨k, row, col, add⟩
      else none).mergeSort fun x y => x.col < y.col || (x.col == y.col && y.row ≤ x.row)

def applyNode (x : Multipartition) (a : Node) : Multipartition :=
  x.modify a.part fun p => change p a.row a.add

def pairZero : List Node → List Node
  | a :: b :: rest =>
    if a.add && !b.add && a.part == b.part && a.col == b.col && a.row == b.row + 1
    then b :: a :: pairZero rest
    else a :: pairZero (b :: rest)
  | rest => rest

def reduce (s : List Node) : List Node :=
  (s.foldl (fun stack a =>
    if !a.add && (stack.head?.map Node.add).getD false then stack.drop 1
    else a :: stack) []).reverse

def spinStep (sign : Nat → Multipartition → List Node) (j : Nat)
    (x : Multipartition) : Option Multipartition :=
  ((reduce (sign j x)).find? Node.add).map (applyNode x)

def word {α : Type} (step : Nat → α → Option α) (start : α) (w : List Nat) : Option α :=
  w.foldl (fun a j => a.bind (step j)) (some start)

def cartan (n i j : Nat) : Int :=
  if i == j then 2
  else if max i j - min i j != 1 then 0
  else if n == 1 && i == 0 then -4
  else if i == 0 || (i + 1 == n && j == n) then -2
  else -1

abbrev Point := Nat → ℚ
abbrev Path := List (ℚ × Point)

def straight (corners : List Nat) : Path :=
  [(0, fun _ => 0), (1, fun i => corners.count i)]

def root (n i j : Nat) : ℚ :=
  if j == n + 1 then if i == 0 then 1 else 0 else cartan n j i

def interp (s : ℚ × Point) (t : ℚ × Point) (u : ℚ) : Point :=
  fun j => s.2 j + (t.2 j - s.2 j) * (u - s.1) / (t.1 - s.1)

def splitPath (p : Path) (u : ℚ) : Path :=
  match p with
  | s :: t :: tail =>
    if s.1 < u && u < t.1 then s :: (u, interp s t u) :: t :: tail
    else s :: splitPath (t :: tail) u
  | rest => rest

def value (p : Path) (u : ℚ) : Point :=
  match p with
  | s :: t :: tail => if u ≤ t.1 then interp s t u else value (t :: tail) u
  | [s] => s.2
  | [] => fun _ => 0

def pathStep (n i : Nat) (p : Path) : Option Path := do
  let first ← p.head?
  let last ← p.getLast?
  let m := p.foldl (fun x a => min x (a.2 i)) (first.2 i)
  if last.2 i < m + 1 then none else do
    let s ← p.reverse.find? (fun a => a.2 i == m)
    let (u, v) ← (p.zip (p.drop 1)).find? fun (u,v) =>
      s.1 ≤ u.1 && u.2 i < m+1 && m+1 ≤ v.2 i
    let t := u.1 + (v.1-u.1) * (m+1-u.2 i) / (v.2 i-u.2 i)
    return (splitPath p t).map fun (r,z) =>
      (r, fun j => z j - root n i j *
        (if r ≤ s.1 then 0 else if r ≤ t then z i - m else 1))

/-- Put the available move at both signs of a double-zero boundary contribution. -/
def doubleZero (n corner : Nat) (p : Partition) (a : Node) : Bool :=
  let q := change p a.row a.add
  (nodes n corner 0 a.part q).any fun b =>
    b.add == a.add &&
    ((b.row == a.row &&
      (if a.add then b.col == a.col + 1 else a.col == b.col + 1)) ||
    (corner != 0 && b.col == a.col &&
      (if a.add then b.row == a.row + 1 else a.row == b.row + 1)))

def completeSignature (n : Nat) (corners : List Nat) (j : Nat) (x : Multipartition) :
    List Node :=
  (corners.zipIdx).flatMap fun (corner, k) =>
    let p := x[k]!
    let ordinary := nodes n corner j k p
    if j != 0 then ordinary else
      let ordered := if corner == 0 then ordinary else pairZero ordinary
      ordered.flatMap fun a => if doubleZero n corner p a then [a,a] else [a]

def spinWord (n : Nat) (corners : List Nat) (w : List Nat) : Option Multipartition :=
  word (spinStep (completeSignature n corners)) (corners.map fun _ => []) w

def crystalWord (n : Nat) (corners : List Nat) (w : List Nat) :
    Option (ℚ → Fin (n+2) → ℚ) :=
  (word (pathStep n) (straight corners) w).map fun p t j => value p t j

def validWord (n : Nat) (w : List Nat) : Prop := ∀ j ∈ w, j ≤ n

/--
Spin Multipartition Conjecture, arXiv:2409.02801, §4. The crystal is represented by
the Littelmann highest-weight path model in the simple-coroot and degree coordinates.
A pointed colored graph generated by lowering operators is specified by which words
are defined and when two defined words reach the same vertex. These are equivalent
to a labeling respecting the lowering operators, including their divided powers.
-/
theorem main :
    ∀ (n : Nat), 0 < n → ∀ (corners : List Nat), corners ≠ [] →
      corners.Pairwise (· ≤ ·) → (∀ i ∈ corners, i ≤ n) →
      (∀ w, validWord n w → (spinWord n corners w).isSome =
        (crystalWord n corners w).isSome) ∧
      (∀ u v, validWord n u → validWord n v →
        (spinWord n corners u = spinWord n corners v ↔
          crystalWord n corners u = crystalWord n corners v)) := by
  sorry

end OMA.S_arxiv_2409_02801

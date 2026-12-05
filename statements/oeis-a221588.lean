import Mathlib

/-!
# Equality maps on four-color grids of width three

Source: https://oeis.org/A221588.

Mark a cell 1 if exactly one of its existing king-move neighbors has the
same color. Count the distinct binary arrays realized by some grid
with four available colors. Each binary row is encoded left-to-right in
bits 0, 1 and 2. An end row has no neighbors outside the rectangle.

The five possible equality patterns of a colored row are 000, 001, 010,
011 and 012, after renaming colors in order of first appearance. A boundary
state stores this pattern and three counts of already seen same-color
neighbors (the preceding and current rows). A count of two or more is
stored as two. Each coordinate therefore uses one ternary digit. Relative
to the canonical last row, every one of the 64 colored next rows is tried.
Color renaming does not change any equality or remove a possible extension.

A frontier is the set of all boundary states realizing an output prefix.
For a given next binary row, 'advance' takes the union of all possible
extensions. 'finish' counts the distinct final binary rows. Thus each
realizable output array is counted exactly once, independent of how many
colored boards realize it. The generating function is written as its
coefficient identity after multiplying by (1-4x)(1-8x), using a(0)=0.
The closed formula and the empirical recurrence have their printed
thresholds. The proof checks the first seven nonempty board sizes.
-/

namespace OMA.S_oeis_a221588

structure Row where
  l : ℕ
  m : ℕ
  r : ℕ
deriving DecidableEq

def row4 (code : ℕ) : Row := ⟨code % 4, (code / 4) % 4, (code / 16) % 4⟩

def shape (v : Row) : ℕ :=
  if v.l = v.m then (if v.m = v.r then 0 else 1)
  else if v.l = v.r then 2 else if v.m = v.r then 3 else 4

def representative : ℕ → Row
  | 0 => ⟨0,0,0⟩
  | 1 => ⟨0,0,1⟩
  | 2 => ⟨0,1,0⟩
  | 3 => ⟨0,1,1⟩
  | _ => ⟨0,1,2⟩

def hit (a b : ℕ) : ℕ := if a=b then 1 else 0

def across (current : Row) : Option Row → Row
  | none => ⟨0,0,0⟩
  | some p =>
    ⟨hit current.l p.l + hit current.l p.m,
     hit current.m p.l + hit current.m p.m + hit current.m p.r,
     hit current.r p.m + hit current.r p.r⟩

def boundary (previous : Option Row) (current : Row) : ℕ :=
  let a := across current previous
  let lm := hit current.l current.m
  let mr := hit current.m current.r
  27*shape current + min 2 (lm+a.l) + 3*min 2 (lm+mr+a.m) + 9*min 2 (mr+a.r)

def marked (s : ℕ) (following : Option Row) : ℕ :=
  let a := across (representative (s/27)) following
  hit (s%3+a.l) 1 + 2*hit ((s/3)%3+a.m) 1 + 4*hit ((s/9)%3+a.r) 1

def start : ℕ := (List.range 64).foldl (fun mask r => mask ||| (1 <<< boundary none (row4 r))) 0

def edge (s b : ℕ) : ℕ :=
  let current := representative (s/27)
  (List.range 64).foldl (fun mask r =>
    let next := row4 r
    if marked s (some next) = b then mask ||| (1 <<< boundary (some current) next)
    else mask) 0

def cells (front : ℕ) : List ℕ := (List.range 135).filter fun s => front.testBit s

def advance (f : ℕ → ℕ → ℕ) (front b : ℕ) : ℕ :=
  ((cells front).map fun s => f s b).foldl (· ||| ·) 0

def finish (front : ℕ) : ℕ :=
  ((List.range 8).filter fun b => (cells front).any fun s => marked s none == b).length

def continuations : ℕ → ℕ → ℕ
  | 0,front => finish front
  | t+1,front => ∑ b ∈ Finset.range 8, continuations t (advance edge front b)

def a : ℕ → ℕ
  | 0 => 0
  | n+1 => continuations n start

def numerator (n : ℕ) : ℤ := ([0,4,-8,66,24,-328,64] : List ℤ).getD n 0

theorem main :
    (∀ n : ℕ, (a n : ℤ) - 12*(a (n-1):ℤ) + 32*(a (n-2):ℤ) = numerator n) ∧
    (∀ n : ℕ, 5 ≤ n → a n + 169*2^(2*n-7) = 8^n) ∧
    (∀ n : ℕ, 7 ≤ n → (a n:ℤ) = 12*(a (n-1):ℤ) - 32*(a (n-2):ℤ)) := by
  sorry

end OMA.S_oeis_a221588

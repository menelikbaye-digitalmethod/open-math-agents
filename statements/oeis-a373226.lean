import Mathlib

/-!
# The three centered Vicsek-square conjectures for OEIS A373226

Sidharth Ghoshal's construction starts with the origin and replaces each occupied
cell by the five occupied cells of a 3 × 3 diagonal cross. Use the smallest
power-of-three square that encloses the window. Coordinates are relative to its
center. The half-open interval `−n ≤ 2x < n` implements the top-left convention
for even n and the uniquely centered convention for odd n.

The comparison sequence A151907 starts at index zero and is the partial sum of
A151906. We use the explicit Maple construction in A151906, following its
A151905 and A151904 auxiliary sequences. The source first tabulates a(0) = 0.

Sources: https://oeis.org/A373226, https://oeis.org/A151907,
https://oeis.org/A151906. Credit: Sidharth Ghoshal (three conjectures),
David Applegate and N. J. A. Sloane (comparison sequences),
Robert Leshner (@rleshner, formalization).
-/

namespace OMA.S_oeis_a373226

/-- Evaluate a weight at a child with offset (u,v). -/
def child (u v : ℤ) (f : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ := f (3*x+u) (3*y+v)

/-- Sum a weight over the occupied cells of the level-k figure. The five
children of (x,y) lie inside its disjoint 3 × 3 block. -/
def figureSum : ℕ → (ℤ → ℤ → ℕ) → ℕ
  | 0, f => f 0 0
  | k + 1, f =>
    figureSum k (child (-1) (-1) f) +
    figureSum k (child (-1) 1 f) +
    figureSum k (child 0 0 f) +
    figureSum k (child 1 (-1) f) +
    figureSum k (child 1 1 f)

def square (n : ℕ) (x y : ℤ) : ℕ :=
  if (-(n : ℤ) ≤ 2*x ∧ 2*x < n) ∧ (-(n : ℤ) ≤ 2*y ∧ 2*y < n) then 1 else 0

def a (n : ℕ) : ℕ := figureSum (Nat.clog 3 n) (square n)

/-- A151904, using the binary Hamming weight and the six residue classes. -/
def auxiliary (j : ℕ) : ℕ :=
  (3 ^ (((Nat.digits 2 (j/6)).count 1) + (if j%6 < 2 then 0 else if j%6 < 5 then 1 else 2)) - 1) / 2

/-- The number of newly occupied cells in generation n of A151906. -/
def increment (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 4 else
    8 * auxiliary (n - 3 * 2 ^ Nat.log 2 (n/3)) + 4

def holladayUlam (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n+1), increment j

open Asymptotics Filter

def growth : Prop :=
  (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ Real.logb 3 5)

def tripling : Prop := ∀ n, a (3*n) = 5*a n

def oddTerms : Prop := ∀ n, a (2*n+1) = holladayUlam n

theorem main : growth ∧ tripling ∧ oddTerms := by sorry

end OMA.S_oeis_a373226

import Mathlib

/-!
# A324605: second column of the maximal-length torus loop triangle

Source: https://oeis.org/A324605

Statement:
A324605 is the triangle read by rows: T(n,k) is the number of maximal-length
non-intersecting loops starting at (0,0) on the n X k torus consisting of steps up
and to the right, 1 <= k <= n (offset 1,1). The table begins
2; 1, 2; 1, 5, 6; 1, 2, 11, 8; 1, 9, 14, 19, 30; ...

The catalogue lists three separate conjectures:
Conjecture: T(2*n,2) = 2 for all n.
Conjecture: T(2*n+1,2) = 4*n+1 for all n.
Conjecture: T(n,n) = A056188(n) for n > 1.
`main` states the first two conjectures (as a conjunction). The third conjecture,
on the diagonal T(n,n), is not stated here.

Conventions (the same as in the merged statement of the sibling A324604):
- A point of the n X k torus is (x, y) with x in 0..n-1 and y in 0..k-1.
  A step to the right (true) sends x to (x+1) mod n; a step up (false) sends
  y to (y+1) mod k.
- A loop is a nonempty word of steps whose walk from (0,0) ends at (0,0) and
  whose visited points before the final return are pairwise distinct (so the
  start is not revisited early and no other point is visited twice).
- Such a loop visits distinct points before returning, so its length is at
  most n*k; `loops n k` lists all words of length at most n*k that are loops,
  which is therefore the full (finite) set of loops.
- A loop has maximal length when its length equals `maxLen n k`, the largest
  length of a loop on the n X k torus; T(n,k) counts these loops.
- Column 2 of the triangle starts at row 2 (1 <= k <= n), so both conjectures
  are claimed for n >= 1: T(2,2), T(4,2), T(6,2), ... are 2 and
  T(3,2), T(5,2), T(7,2), ... are 5, 9, 13, ..., as in the table.
-/

namespace OMA.S_oeis_a324605

/-- One step on the n X k torus: true = right (x mod n), false = up (y mod k). -/
def step (n k : ℕ) (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if b then ((p.1 + 1) % n, p.2) else (p.1, (p.2 + 1) % k)

/-- The list of points visited by the walk from (0,0); length is word length + 1. -/
def path (n k : ℕ) (w : List Bool) : List (ℕ × ℕ) :=
  w.scanl (step n k) (0, 0)

/-- A non-intersecting loop from (0,0). -/
def IsLoop (n k : ℕ) (w : List Bool) : Prop :=
  w ≠ [] ∧ (path n k w).getLast? = some (0, 0) ∧ (path n k w).dropLast.Nodup

instance (n k : ℕ) (w : List Bool) : Decidable (IsLoop n k w) := by
  unfold IsLoop; infer_instance

/-- All words of length L over the two steps. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | L + 1 => (words L).flatMap (fun w => [true :: w, false :: w])

/-- All non-intersecting loops on the n X k torus (each has length at most n*k). -/
def loops (n k : ℕ) : List (List Bool) :=
  ((List.range (n * k + 1)).flatMap words).filter (fun w => decide (IsLoop n k w))

/-- The largest length of a non-intersecting loop on the n X k torus. -/
def maxLen (n k : ℕ) : ℕ :=
  ((loops n k).map List.length).foldr max 0

/-- T(n,k) of A324605: number of maximal-length non-intersecting loops on the n X k torus. -/
def T (n k : ℕ) : ℕ :=
  (loops n k).countP (fun w => decide (w.length = maxLen n k))

theorem main :
    (∀ n : ℕ, 1 ≤ n → T (2 * n) 2 = 2) ∧
    (∀ n : ℕ, 1 ≤ n → T (2 * n + 1) 2 = 4 * n + 1) := by
  sorry

end OMA.S_oeis_a324605

import Mathlib

/-!
# A324604: second column of the torus loop triangle

Source: https://oeis.org/A324604
-- Credit: @julianibarz

Statement:
A324604 is the triangle read by rows: T(n,k) is the number of non-intersecting
loops starting at (0,0) on the n X k torus consisting of steps up and to the
right, 1 <= k <= n (offset 1,1).
Conjecture: Second column is A181565.
A181565 is a(m) = 3*2^m + 1 for m >= 0 (4, 7, 13, 25, 49, ...). The second
column of the triangle is T(n,2) for n >= 2, so the conjecture reads
T(n,2) = A181565(n-2) = 3*2^(n-2) + 1 for every n >= 2.

Conventions:
- A point of the n X k torus is (x, y) with x in 0..n-1 and y in 0..k-1.
  A step to the right (true) sends x to (x+1) mod n; a step up (false) sends
  y to (y+1) mod k (this matches the worked example T(3,2) = 7 in the entry).
- A loop is a nonempty word of steps whose walk from (0,0) ends at (0,0) and
  whose visited points before the final return are pairwise distinct (so the
  start is not revisited early and no other point is visited twice).
- Such a loop visits distinct points before returning, so its length is at
  most n*k; T enumerates all words of length at most n*k, which is therefore
  the full (finite) set of loops.
- Only n >= 2 is claimed, since column 2 of the triangle starts at row 2.
-/

namespace OMA.S_oeis_a324604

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

/-- T(n,k) of A324604: number of non-intersecting loops on the n X k torus. -/
def T (n k : ℕ) : ℕ :=
  ((List.range (n * k + 1)).flatMap words).countP (fun w => decide (IsLoop n k w))

/-- A181565: a(m) = 3*2^m + 1 (offset 0). -/
def a181565 (m : ℕ) : ℕ := 3 * 2 ^ m + 1

theorem main : ∀ n : ℕ, 2 ≤ n → T n 2 = a181565 (n - 2) := by
  sorry

end OMA.S_oeis_a324604

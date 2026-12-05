import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Sort

/-!
# Does moving the center of a axis-aligned ellipse increase the largest lattice polygon?

Source: Felix Huber, https://oeis.org/A386539 (CC BY-SA 4.0).
Credit: @jatin6

Area is measured in half-square units with the shoelace formula. For any finite
set of lattice vertices we take its convex hull: this encloses every polygon
on those vertices and still lies in the convex region. At an integer center,
translation to the origin preserves both the lattice and area. The largest
polygon there is the hull of all enclosed lattice points. The conjecture says
no polygon at any real center exceeds it. The origin itself is an allowed
center, so this upper bound is equivalent to equality of the two maxima.
-/

namespace OMA.S_oeis_a386539

abbrev Point := ℤ × ℤ

def det (a b : Point) : ℤ := a.1*b.2 - a.2*b.1

/-- Push a point on the reversed lower-hull stack, discarding non-left turns. -/
def push (p : Point) : List Point → List Point
  | b :: a :: rest =>
    if det (b.1-a.1, b.2-a.2) (p.1-a.1, p.2-a.2) ≤ 0
    then push p (a :: rest)
    else p :: b :: a :: rest
  | s => p :: s

/-- Andrew's monotone chain in lexicographic order. Both halves omit their last endpoint. -/
def hull (v : List Point) : List Point :=
  let s := List.insertionSort (fun (a b : Point) =>
    a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) v.eraseDups
  let chain := fun (w : List Point) => (w.foldl (fun acc p => push p acc) []).reverse.dropLast
  chain s ++ chain s.reverse

/-- Sum determinants of cyclically adjacent vertices, including the closing edge. -/
def area2 (v : List Point) : ℤ :=
  match hull v with
  | [] => 0
  | p :: rest => (((p :: rest).zipWith det (rest ++ [p])).sum).natAbs

def axis (n : ℕ) : List ℤ :=
  (List.range (2*n+1)).map (fun t => (t:ℤ) - n)

def centered (n k : ℕ) : List Point :=
  (axis n).flatMap fun x =>
    ((axis k).filter fun y => decide ((k:ℤ)^2*x^2 + (n:ℤ)^2*y^2 ≤ (n:ℤ)^2*(k:ℤ)^2)).map fun y => (x,y)

theorem main : ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (x y : ℝ) (v : List Point),
    (∀ p ∈ v, (k:ℝ)^2*((p.1 : ℝ)-x)^2 + (n:ℝ)^2*((p.2 : ℝ)-y)^2 ≤ (n:ℝ)^2*(k:ℝ)^2) →
    area2 v ≤ area2 (centered n k) := by
  sorry

end OMA.S_oeis_a386539

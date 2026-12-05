import Mathlib

/-! A vertex-to-vertex hexagon placement is a vertex of the honeycomb, i.e.
a unit triangle of its dual triangular tiling. An up triangle U(x,y) has
corners (x,y),(x+1,y),(x,y+1); D(x,y) has corners (x+1,y+1),(x+1,y),(x,y+1).
Howroyd's deleted root edge joins U(0,0) to D(0,0). One step adjoins
neighboring placements. A star is the gap surrounded by the six placements
incident to a single triangular-lattice point in Ngaokrajang's illustration. -/
namespace OMA.S_oeis_a253547
open PowerSeries

abbrev Region := ℤ → ℤ → Prop
def openEdge (x y : ℤ) := x ≠ 0 ∨ y ≠ 0

def expand (s : Region × Region) : Region × Region :=
  (fun x y => s.1 x y ∨ (openEdge x y ∧ s.2 x y) ∨ s.2 (x-1) y ∨ s.2 x (y-1),
   fun x y => s.2 x y ∨ (openEdge x y ∧ s.1 x y) ∨ s.1 (x+1) y ∨ s.1 x (y+1))

def stage : ℕ → Region × Region
  | 0 => (fun x y => x=0 ∧ y=0, fun _ _ => False)
  | k+1 => expand (stage k)

/-- The first pictured iteration consists of the seed and has step index zero. -/
def star (k : ℕ) (p : ℤ × ℤ) : Prop :=
  let x := p.1; let y := p.2
  let (up,down) := stage k
  up x y ∧ up (x-1) y ∧ up x (y-1) ∧
    down (x-1) (y-1) ∧ down (x-1) y ∧ down x (y-1)

noncomputable def a : ℕ → ℚ
  | 0 => 0
  | k+1 => (Set.ncard {p : ℤ × ℤ | star k p} : ℚ)

noncomputable def series : ℚ⟦X⟧ := PowerSeries.mk a

def Statement : Prop :=
  (∀ n : ℕ, 6 ≤ n → 8*a n = 27-3*(-1:ℚ)^n-28*n+6*n^2) ∧
  (∀ n : ℕ, 10 ≤ n → a n = 2*a (n-1)-2*a (n-3)+a (n-4)) ∧
  ((X-1)^3*(X+1)*series =
      -(X^4)*(2*X^5-4*X^4+3*X^2+X+1) : Prop)

theorem main : Statement := by sorry
end OMA.S_oeis_a253547

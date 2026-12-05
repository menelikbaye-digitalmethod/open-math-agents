import Mathlib

/-!
# Conant's iterative square dissection

One generation is one pass of the pen. The first pass is vertical. A drawn
unit edge runs from its grid coordinates toward increasing coordinates.
Regions are connected components of the small squares across unmarked edges.
The boundary belongs to the drawing when comparing the left half.

Source: https://oeis.org/A328078 (OEIS Foundation, CC BY-SA 4.0).
M. D. McIlroy, *Reasoning about the Conant Gasket*, Dartmouth TR2023-1003,
Section 3.1 treats the transposition property; Section 8 discusses the count.
-/

namespace OMA.S_oeis_a328078
open PowerSeries
open scoped PowerSeries

structure Grid where
  vertical : ℕ → ℕ → Bool
  horizontal : ℕ → ℕ → Bool

/-- The two orientations of the boundary of a square of side length s. -/
def boundary (s : ℕ) : Grid where
  vertical x y := decide ((x = 0 ∨ x = s) ∧ y < s)
  horizontal x y := decide ((y = 0 ∨ y = s) ∧ x < s)

/-- After crossing the walls numbered 1 through j, the pen is down
exactly when it has crossed an even number of walls. -/
def penDown (wall : ℕ → Bool) (j : ℕ) : Bool :=
  decide (((Finset.Icc 1 j).filter (fun t => wall t = true)).card % 2 = 0)

/-- The new lines are at odd multiples of d, strictly inside the square.
Each line in a pass sees only the walls present before that pass. -/
def weave (s d : ℕ) (upright : Bool) (g : Grid) : Grid :=
  let interior := fun i => decide (0 < i ∧ i < s ∧ i % (2*d) = d)
  if upright then
    { g with vertical := fun x y => g.vertical x y ||
        (interior x && decide (y < s) && penDown (fun j => g.horizontal x j) y) }
  else
    { g with horizontal := fun x y => g.horizontal x y ||
        (interior y && decide (x < s) && penDown (fun i => g.vertical i y) x) }

def passes (s : ℕ) : ℕ → Grid
  | 0 => boundary s
  | k+1 => weave s (s / 2^(k/2+1)) (decide (k%2 = 0)) (passes s k)

/-- Use a grid fine enough for all dyadic midpoints reached in n passes. -/
def side (n : ℕ) : ℕ := 2^((n+1)/2)
def grid (n : ℕ) : Grid := passes (side n) n

/-- The union of all closed segments, rescaled to the unit square. -/
def drawing (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ x y : ℕ,
    ((grid n).vertical x y = true ∧ (side n : ℝ)*p.1 = x ∧
      (y : ℝ) ≤ (side n : ℝ)*p.2 ∧ (side n : ℝ)*p.2 ≤ (y : ℝ)+1) ∨
    ((grid n).horizontal x y = true ∧ (side n : ℝ)*p.2 = y ∧
      (x : ℝ) ≤ (side n : ℝ)*p.1 ∧ (side n : ℝ)*p.1 ≤ (x : ℝ)+1)}

/-- Join neighboring unit squares through their shared side when it is clear. -/
def cells (n : ℕ) : SimpleGraph (Fin (side n) × Fin (side n)) :=
  SimpleGraph.fromRel fun u v =>
    ((v.1 : ℕ) = (u.1 : ℕ)+1 ∧ v.2 = u.2 ∧ (grid n).vertical v.1 v.2 = false) ∨
    ((v.2 : ℕ) = (u.2 : ℕ)+1 ∧ v.1 = u.1 ∧ (grid n).horizontal v.1 v.2 = false)

noncomputable def a (n : ℕ) : ℕ := Nat.card (cells n).ConnectedComponent

def recurrenceAt (n : ℕ) : Prop :=
  (a n : ℤ) = 2*(a (n-1) : ℤ) + 2*(a (n-2) : ℤ) - 6*(a (n-3) : ℤ)
    + 7*(a (n-4) : ℤ) - 4*(a (n-5) : ℤ) - 12*(a (n-6) : ℤ)
    + 20*(a (n-7) : ℤ) - 12*(a (n-8) : ℤ) + 12*(a (n-10) : ℤ)
    - 16*(a (n-11) : ℤ) + 8*(a (n-12) : ℤ)

/-- The left-half conjecture and both of Barker's enumerative conjectures.
The power series identity is cross-multiplied; the denominator has constant term one. -/
theorem main :
    (∀ n : ℕ, drawing (n+1) ∩ {p | p.1 ≤ 1/2} =
      (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n) ∧
    ((1-X)*(1+X^2)*(1-2*X^2)*(1-X-2*X^2+2*X^3-4*X^4+4*X^6-4*X^7) *
      (PowerSeries.mk (fun n => (a n : ℤ)) : ℤ⟦X⟧) =
      1-3*X^2+X^3-2*X^4-5*X^5+8*X^6-X^7-4*X^8+8*X^9-4*X^10+4*X^12) ∧
    (∀ n : ℕ, 12 < n → recurrenceAt n) := by
  sorry

end OMA.S_oeis_a328078

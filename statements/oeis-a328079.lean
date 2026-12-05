import Mathlib

/-!
# First differences of the Conant gasket region count

OEIS A328079, offset zero. Each coefficient is the increase in the number
of regions from one alternating pass of the pen to the next. The region
count uses the construction of A328078. N. J. A. Sloane proposed the
generating function on October 16, 2019.

Sources: https://oeis.org/A328079 and https://oeis.org/A328078
(OEIS Foundation, CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a328079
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

/-- Join neighboring unit squares through their shared side when it is clear. -/
def cells (n : ℕ) : SimpleGraph (Fin (side n) × Fin (side n)) :=
  SimpleGraph.fromRel fun u v =>
    ((v.1 : ℕ) = (u.1 : ℕ)+1 ∧ v.2 = u.2 ∧ (grid n).vertical v.1 v.2 = false) ∨
    ((v.2 : ℕ) = (u.2 : ℕ)+1 ∧ v.1 = u.1 ∧ (grid n).horizontal v.1 v.2 = false)

noncomputable def a (n : ℕ) : ℕ := Nat.card (cells n).ConnectedComponent

/-- Integer difference at index n, with the first difference at n = 0. -/
noncomputable def delta (n : ℕ) : ℤ := (a (n+1):ℤ) - (a n:ℤ)

/-- The denominator has constant term one, so its product with the
generating series determines the coefficients uniquely. -/
theorem main :
    (X^2+1)*(2*X^2-1)*(4*X^7-4*X^6+4*X^4-2*X^3+2*X^2+X-1) *
      (mk delta : ℤ⟦X⟧) =
    4*X^11-8*X^10+4*X^9+4*X^8-8*X^7+7*X^6-4*X^5-5*X^4+2*X^3-2*X^2+1 := by
  sorry

end OMA.S_oeis_a328079

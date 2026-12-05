import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic

/-!
# OEIS A338423: Edges from rays drawn at four equally spaced points

Source: https://oeis.org/A338423 (Lars Blomberg, CC BY-SA 4.0)
Clipping convention: https://oeis.org/A338421 (Lars Blomberg, CC BY-SA 4.0)
Credit: @flash631

Normalize the reference circle to the unit circle. Each point starts `n` rays, with the
first pointing radially outward. A ray stops at the first other starting point it meets.
The drawing includes the ray traces. The reference circle only locates the starting points.

The illustrations linked by A338423 use an outer polygon. A sufficiently large enclosing
circle cuts each unbounded ray edge once. The cut points, joined in circular order, give one
polygon side per unbounded edge. Clipping preserves the count of ray edges and adds those sides.
The conjectured formula is given for `3 ≤ n ≤ 642`.
-/

namespace OMA.S_oeis_a338423

/-- The four starting points in counterclockwise order. -/
def source (j : Fin 4) : ℂ :=
  match j.val with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

/-- The outward direction at `j` rotated counterclockwise by `2πk/n`. -/
noncomputable def direction {n : ℕ} (j : Fin 4) (k : Fin n) : ℂ :=
  let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
  source j * Complex.exp (Complex.I * (θ : ℂ))

/-- The trace includes its first hit on any other starting point. -/
def trace {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = source j + (t : ℂ) * direction j k ∧
    ∀ (i : Fin 4) (u : ℝ), i ≠ j → 0 < u → u < t →
      source j + (u : ℂ) * direction j k ≠ source i}

def drawing (n : ℕ) : Set ℂ :=
  {z | ∃ (j : Fin 4) (k : Fin n), z ∈ trace j k}

/-- A vertex is a starting point or a meeting point of nonparallel traces. -/
def vertices (n : ℕ) : Set ℂ :=
  Set.range source ∪
    {z | ∃ (i j : Fin 4) (k l : Fin n), z ∈ trace i k ∧ z ∈ trace j l ∧
      let u := direction i k
      let v := direction j l
      u.re * v.im - u.im * v.re ≠ 0}

/-- Components of the drawing with the vertices removed. Each geometric edge occurs once. -/
def rayEdges (n : ℕ) : Set (Set ℂ) :=
  let s := drawing n \ vertices n
  connectedComponentIn s '' s

/-- The ray edges and the sides of the outer clipping polygon. -/
noncomputable def edgeCount (n : ℕ) : ℕ :=
  let sides := {e ∈ rayEdges n | ¬ Bornology.IsBounded e}
  (Sum.inl '' rayEdges n ∪ Sum.inr '' sides).ncard

/-- Numerator and denominator from the residue table for A338423. -/
def conjecturedEdgeFormula (n : ℕ) : ℤ × ℤ :=
  let x : ℤ := n
  if n % 4 = 2 then (3 * x ^ 2 - 5 * x + 10, 1)
  else if n % 8 = 1 then (6 * x ^ 2 + 13 * x - 3, 2)
  else if n % 8 = 3 then (6 * x ^ 2 + 13 * x - 5, 2)
  else if n % 8 = 4 then (3 * x ^ 2 - 9 * x + 24, 1)
  else if n % 8 = 5 then (6 * x ^ 2 + 13 * x + 25, 2)
  else if n % 8 = 7 then (6 * x ^ 2 + 13 * x - 9, 2)
  else
    match n % 48 with
    | 0 => (3 * x ^ 2 - 35 * x - 72, 1)
    | 8 | 40 => (3 * x ^ 2 - 35 * x + 160, 1)
    | 16 | 32 => (3 * x ^ 2 - 35 * x + 184, 1)
    | _ => (3 * x ^ 2 - 35 * x + 96, 1) -- The remaining residue is 24.

theorem main :
    ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
      let (numerator, denominator) := conjecturedEdgeFormula n
      denominator * (edgeCount n : ℤ) = numerator := by
  sorry

end OMA.S_oeis_a338423

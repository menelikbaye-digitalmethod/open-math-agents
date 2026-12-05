import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Lattice.Nat

/-!
# OEIS A396859: Peter Exley's conjecture on connected shells in the snub square tiling

Source: https://oeis.org/A396859, revision 6 (June 13, 2026), entry by Peter Exley
(June 8, 2026). The cells are those of the snub square tiling, the Archimedean tiling of
type 3.3.4.3.4: squares of side 1 centred at the points gap * (u, v), u and v integers,
gap = (1 + sqrt 3)/2, each turned by 30 degrees one way or the other according to the parity
of u + v, and each gap between four squares filled by two equilateral triangles of side 1.
Two cells are adjacent when they share a side. A set of cells is connected when any two of
its cells are joined by a chain of cells of the set, each sharing a side with the next.
The corona of a finite set H of cells is the set of cells outside H that share a side with
a cell of H; a shell of H is a connected set of cells, disjoint from H, that contains the
corona of H. a(n) is the least number of cells of a shell of a connected set of n cells
(holes and shells are finite sets of cells).
The entry conjectures that a(n) - a(n-1) is -1, 0 or 1 for every n >= 4.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, formalized and checked with Claude.
-/

namespace OMA.S_oeis_a396859

/-- The cells of the snub square tiling: `sq u v` is the square centred at `gap * (u, v)`;
`triX u v` and `triY u v` are the triangles, two in each gap between four squares, with the
corners listed in `Cell.corners`. -/
inductive Cell where
  | sq (u v : ℤ)
  | triX (u v : ℤ)
  | triY (u v : ℤ)
  deriving DecidableEq

/-- distance between the centres of two neighbouring squares -/
noncomputable def gap : ℝ := (1 + Real.sqrt 3) / 2

/-- offset of a corner from the axis through the two centres it joins -/
noncomputable def tilt : ℝ := (Real.sqrt 3 - 1) / 4

/-- `1` when `u + v` is even and `-1` when it is odd -/
def sgn (u v : ℤ) : ℝ := if (u + v) % 2 = 0 then 1 else -1

/-- the common corner of the squares `sq u v` and `sq (u + 1) v` -/
noncomputable def hPt (u v : ℤ) : ℝ × ℝ := (gap * ((u : ℝ) + 1 / 2), gap * (v : ℝ) - sgn u v * tilt)

/-- the common corner of the squares `sq u v` and `sq u (v + 1)` -/
noncomputable def vPt (u v : ℤ) : ℝ × ℝ := (gap * (u : ℝ) + sgn u v * tilt, gap * ((v : ℝ) + 1 / 2))

/-- the corners of a cell, in cyclic order -/
noncomputable def Cell.corners : Cell → List (ℝ × ℝ)
  | .sq u v => [hPt u v, vPt u v, hPt (u - 1) v, vPt u (v - 1)]
  | .triX u v =>
      if (u + v) % 2 = 0 then [hPt u v, vPt u v, vPt (u + 1) v]
      else [hPt u v, vPt u (v - 1), vPt (u + 1) (v - 1)]
  | .triY u v =>
      if (u + v) % 2 = 0 then [vPt u v, hPt (u - 1) v, hPt (u - 1) (v + 1)]
      else [vPt u v, hPt u v, hPt u (v + 1)]

/-- the sides of a cell, each as the pair of its two end corners -/
noncomputable def Cell.sides (c : Cell) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  c.corners.zip (c.corners.rotate 1)

/-- two distinct cells that share a side -/
def Adj (c c' : Cell) : Prop :=
  c ≠ c' ∧ ∃ P Q : ℝ × ℝ, (P, Q) ∈ c.sides ∧ ((P, Q) ∈ c'.sides ∨ (Q, P) ∈ c'.sides)

/-- a nonempty finite set of cells in which any two cells are joined by a chain of
cells of the set, each sharing a side with the next -/
def EdgeConnected (A : Finset Cell) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A,
    Relation.ReflTransGen (fun c c' => c ∈ A ∧ c' ∈ A ∧ Adj c c') x y

/-- the cells outside `H` that share a side with a cell of `H` -/
def corona (H : Finset Cell) : Set Cell := {c | c ∉ H ∧ ∃ h ∈ H, Adj h c}

/-- a connected set of cells, disjoint from `H`, containing the corona of `H` -/
def IsShell (H S : Finset Cell) : Prop :=
  EdgeConnected S ∧ Disjoint S H ∧ corona H ⊆ (S : Set Cell)

/-- the least number of cells of a shell of a connected hole of `n` cells -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | ∃ H S : Finset Cell, H.card = n ∧ EdgeConnected H ∧ IsShell H S ∧ S.card = k}

theorem main : ∀ n : ℕ, 4 ≤ n → (a n : ℤ) - (a (n - 1) : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  sorry

end OMA.S_oeis_a396859

import Mathlib

/-!
# Cycle enclosing origin in random graph defined on ℤ²

Source: https://mathoverflow.net/questions/510770
Credit: @ssepic

The question (as asked): define a graph on the vertex set `ℤ²` as follows. Independently for each
`(i, j) ∈ ℤ²`, flip a fair coin. If heads, connect `(i, j)` with `(i+1, j+1)`; if tails, connect
`(i, j+1)` with `(i+1, j)`. What is the probability that there is a finite cycle surrounding the
point `(0, 1/2)`?

The answer given on MathOverflow is `1`: the vertices with `i + j` even span a copy of critical
bond percolation on `ℤ²`, and by Russo–Seymour–Welsh / Harris–Kesten it almost surely has open
circuits around every face. `main` states that the probability equals `1`. (The aside about a
biased coin is not part of this statement.)

Conventions:
* Sample space `ℤ × ℤ → Bool` (`true` = heads) with the product `Measure.infinitePi` of fair coins
  `(PMF.uniformOfFintype Bool).toMeasure`.
* `coinGraph ω` is the simple graph on `ℤ × ℤ` with exactly the edges described above.
* A finite cycle is a closed walk `w` with `w.IsCycle` (walks are finite). It is drawn in the plane
  `ℝ × ℝ` as the union of the straight segments of its edges (each edge is a diagonal of a unit
  square, so distinct edges meet at most in a common endpoint and the drawing is planar).
* The cycle surrounds `p = (0, 1/2)` when `p` lies in a bounded connected component of the
  complement of this drawing. The point `p` lies on no edge or vertex.
-/

namespace OMA.S_mo_510770

open MeasureTheory

/-- One fair coin. -/
noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The random graph for the coin outcomes `ω` (`true` = heads). -/
def coinGraph (ω : ℤ × ℤ → Bool) : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromEdgeSet
    ({e | ∃ i j : ℤ, ω (i, j) = true ∧ e = s((i, j), (i + 1, j + 1))} ∪
      {e | ∃ i j : ℤ, ω (i, j) = false ∧ e = s((i, j + 1), (i + 1, j))})

/-- A lattice point as a point of the plane. -/
def toPlane (v : ℤ × ℤ) : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))

/-- The drawing of a walk: the union of the segments of its edges. -/
def drawing {G : SimpleGraph (ℤ × ℤ)} {u v : ℤ × ℤ} (w : G.Walk u v) : Set (ℝ × ℝ) :=
  ⋃ d ∈ w.darts, segment ℝ (toPlane d.fst) (toPlane d.snd)

/-- The point `(0, 1/2)`. -/
noncomputable def target : ℝ × ℝ := (0, 1 / 2)

/-- `S` surrounds `p`: `p` lies in a bounded connected component of the complement of `S`. -/
def Surrounds (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)

/-- The event that some finite cycle of the random graph surrounds `(0, 1/2)`. -/
def surroundingCycleEvent : Set (ℤ × ℤ → Bool) :=
  {ω | ∃ (v : ℤ × ℤ) (w : (coinGraph ω).Walk v v), w.IsCycle ∧ Surrounds (drawing w) target}

theorem main : Measure.infinitePi (fun _ : ℤ × ℤ => coin) surroundingCycleEvent = 1 := by
  sorry

end OMA.S_mo_510770

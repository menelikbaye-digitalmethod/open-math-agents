import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A249565: Number of self-avoiding walks on the truncated square tiling with n steps.

Source: https://oeis.org/A249565
Credit: @K2izis

Truncate each vertex of the square grid to a square. Its four vertices correspond to the four
directions of the original edges. An original edge now joins opposite directions at neighboring
grid points, so the resulting faces are squares and octagons.
-/

namespace OMA.S_oeis_a249565

/-- The square-grid coordinates and the direction, in east, north, west, south order. -/
abbrev Vertex := ℤ × ℤ × Fin 4

/-- The vertices reached along the two edges of the small square and the original grid edge. -/
def neighbors : Vertex → List Vertex
  | (x, y, d) =>
    let across :=
      match d.val with
      | 0 => (x + 1, y, d + 2)
      | 1 => (x, y + 1, d + 2)
      | 2 => (x - 1, y, d + 2)
      | _ => (x, y - 1, d + 2)
    [(x, y, d + 1), (x, y, d + 3), across]

/-- Count continuations with the given number of steps, avoiding all previously visited vertices. -/
def countFrom : ℕ → Vertex → List Vertex → ℕ
  | 0, _, _ => 1
  | n + 1, v, visited =>
    ((neighbors v).filter (fun w => !visited.contains w)).foldl
      (fun total w => total + countFrom n w (w :: visited)) 0

/-- The walk starts at a fixed vertex. Translations and quarter turns act transitively on vertices. -/
def a (n : ℕ) : ℕ :=
  let start : Vertex := (0, 0, 0)
  countFrom n start [start]

open Filter

/-- In the conjectured scaling law, the count divided by `μ^n * n^(11/32)` converges to a
positive amplitude, where `μ` is the connective constant (the limit of the nth roots). The
source quotes `1.80883001(6)` as a numerical estimate of `μ`. -/
theorem main :
    ∃ μ c : ℝ, 0 < μ ∧ 0 < c ∧
      Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1 / (n : ℝ))) atTop (nhds μ) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (μ ^ n * Real.rpow (n : ℝ) (11 / 32)))
        atTop (nhds c) := by
  sorry

end OMA.S_oeis_a249565


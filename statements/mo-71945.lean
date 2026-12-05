import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Number of lattice points in a random disk of radius r

Source: https://mathoverflow.net/questions/71945 (James Propp, 3 Aug 2011).

Let `(x, y)` be chosen uniformly at random from `[0, 1) × [0, 1)`, and let `N` be the number of
integer lattice points `(m, n) ∈ ℤ × ℤ` inside the open disk of radius `r > 0` centered at `(x, y)`.
Then:
1. `𝔼[N] = π * r ^ 2`, and
2. `Var(N) = (∑' p : ℤ × ℤ, lensArea r √(p.1 ^ 2 + p.2 ^ 2)) - (π * r ^ 2) ^ 2`,
where `lensArea r d` is the area of intersection of two disks of radius `r` at center distance `d`:
`2 * r ^ 2 * arccos (d / (2 * r)) - (d / 2) * √(4 * r ^ 2 - d ^ 2)` for `d < 2 * r`, and `0` for
`d ≥ 2 * r`. Only finitely many `p ∈ ℤ × ℤ` satisfy `√(p.1 ^ 2 + p.2 ^ 2) < 2 * r`.
-/

namespace OMA.S_mo_71945

open MeasureTheory ProbabilityTheory

/-- The unit square `[0, 1) × [0, 1)` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Ico 0 1 ×ˢ Set.Ico 0 1

/-- Number of integer lattice points inside the open disk of radius `r` centered at `p`. -/
noncomputable def latticeCount (r : ℝ) (p : ℝ × ℝ) : ℕ :=
  {m : ℤ × ℤ | ((m.1 : ℝ) - p.1) ^ 2 + ((m.2 : ℝ) - p.2) ^ 2 < r ^ 2}.ncard

/-- Area of the intersection of two disks of radius `r` whose centers are at distance `d ≥ 0`. -/
noncomputable def lensArea (r d : ℝ) : ℝ :=
  if d < 2 * r then
    2 * r ^ 2 * Real.arccos (d / (2 * r)) - (d / 2) * √(4 * r ^ 2 - d ^ 2)
  else 0

/-- For `(x, y)` uniform on `[0, 1) × [0, 1)`, the number `N` of lattice points in the open disk of
radius `r > 0` centered at `(x, y)` has expectation `π * r ^ 2` and variance equal to the sum
over lattice displacements `p ∈ ℤ × ℤ` of the lens intersection area minus `(π * r ^ 2) ^ 2`. -/
theorem main :
    ∀ r : ℝ, 0 < r →
      let μ : Measure (ℝ × ℝ) := volume.restrict unitSquare
      let N : ℝ × ℝ → ℝ := fun p => (latticeCount r p : ℝ)
      (∫ p, N p ∂μ) = Real.pi * r ^ 2 ∧
      variance N μ =
        (∑' p : ℤ × ℤ, lensArea r √((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) - (Real.pi * r ^ 2) ^ 2 := by
  sorry

end OMA.S_mo_71945

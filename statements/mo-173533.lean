import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Is the universal constant in Caccioppoli's inequality one?

Source: https://mathoverflow.net/questions/173533/is-the-universal-constant-in-caccioppolis-inequality-one
(username, 7 Jul 2014; CC BY-SA 4.0).
Credit: @dzako

Question: If `Δ u = 0` on `B_R`, then for every `R' < R` Caccioppoli's inequality gives
  `∫_{B_{R'}} |∇u|² ≤ (C / (R - R')²) ∫_{B_R \ B_{R'}} u²`.
The author asks whether `C = 1` is true and possibly optimal, and in a follow-up comment asks:
"Is the optimal constant possibly smaller than one?"

Conventions:
* We state the problem in dimension 2 on `ℝ × ℝ`, where `ball2 R = {p | p.1² + p.2² < R²}` is the
  open disk of radius `R`.
* Partial derivatives `dx`, `dy`, the squared gradient norm `gradSq u p = (∂_x u)² + (∂_y u)²`,
  and the Laplacian `laplacian u p = ∂_x(∂_x u) + ∂_y(∂_y u)` are defined via `deriv`.
* `IntegrableOn (fun p => (u p) ^ 2) (ball2 R \ ball2 R')` ensures the right-hand side Lebesgue
  integral is finite (as Bochner integration assigns `0` to non-integrable functions).
* `main` asserts that the universal constant in Caccioppoli's inequality on disks in `ℝ²` is
  strictly smaller than `1` (which simultaneously implies `C = 1` holds and is not optimal).
-/

namespace OMA.S_mo_173533

open MeasureTheory
open scoped ContDiff

/-- Open disk `B_R = {(x, y) ∈ ℝ² | x² + y² < R²}` of radius `R`. -/
def ball2 (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}

/-- First partial derivative `∂_x f(x, y)`. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => f (x, p.2)) p.1

/-- Second partial derivative `∂_y f(x, y)`. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => f (p.1, y)) p.2

/-- Laplacian `Δ u = ∂_x² u + ∂_y² u` on `ℝ²`. -/
noncomputable def laplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dx (dx u) p + dy (dy u) p

/-- Squared Euclidean gradient norm `|∇ u|² = (∂_x u)² + (∂_y u)²` on `ℝ²`. -/
noncomputable def gradSq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (dx u p) ^ 2 + (dy u p) ^ 2

/-- Affirmative answer to whether the universal constant in Caccioppoli's inequality for harmonic
functions on disks in `ℝ²` is strictly smaller than `1` (showing `C = 1` is valid but not optimal). -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ C < 1 ∧
      ∀ (R R' : ℝ), 0 < R' → R' < R →
      ∀ (u : ℝ × ℝ → ℝ),
        ContDiffOn ℝ ∞ u (ball2 R) →
        (∀ p ∈ ball2 R, laplacian u p = 0) →
        IntegrableOn (fun p => (u p) ^ 2) (ball2 R \ ball2 R') →
        ∫ p in ball2 R', gradSq u p ≤
          (C / (R - R') ^ 2) * ∫ p in ball2 R \ ball2 R', (u p) ^ 2 := by
  sorry

end OMA.S_mo_173533

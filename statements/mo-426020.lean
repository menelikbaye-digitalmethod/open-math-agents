import Mathlib

open MeasureTheory Set Filter
open scoped Topology

/-!
MathOverflow 426020 asks how to average the escape-time display over a pixel.
A maximum iteration count handles every parameter, including parameters whose
orbit never escapes. See https://mathoverflow.net/questions/426020/.
-/

namespace OMA.S_mo_426020

/-- The orbit used by the Mandelbrot escape-time algorithm. -/
noncomputable def orbit (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => orbit c n ^ 2 + c

/-- The time of first escape, capped at `N`. A point that never escapes has score `N`. -/
noncomputable def escapeScore (N : ℕ) (c : ℂ) : ℝ :=
  ∑ n ∈ Finset.range N, if Complex.normSq (orbit c n) ≤ 4 then 1 else 0

noncomputable def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

noncomputable def edge (a b : ℝ) (m i : ℕ) : ℝ := a + (i : ℝ) * ((b-a)/m)

noncomputable def midpoint (a b : ℝ) (m i : ℕ) : ℝ :=
  a + ((i : ℝ)+1/2) * ((b-a)/m)

noncomputable def pixelMean (N : ℕ) (a b c d : ℝ) : ℝ :=
  (∫ x in a..b, ∫ y in c..d, escapeScore N (point x y)) / ((b-a)*(d-c))

noncomputable def midpointMean (N m k : ℕ) (a b c d : ℝ) : ℝ :=
  (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k,
      escapeScore N (point (midpoint a b m i) (midpoint c d k j))) / ((m:ℝ)*(k:ℝ))

/-- The tensor product of the two-node Gauss–Legendre rule on each interval. -/
noncomputable def gaussTwoMean (N : ℕ) (a b c d : ℝ) : ℝ :=
  let xl := (a+b)/2 - (b-a)/(2*Real.sqrt 3)
  let xr := (a+b)/2 + (b-a)/(2*Real.sqrt 3)
  let yl := (c+d)/2 - (d-c)/(2*Real.sqrt 3)
  let yr := (c+d)/2 + (d-c)/(2*Real.sqrt 3)
  (escapeScore N (point xl yl) + escapeScore N (point xl yr) +
    escapeScore N (point xr yl) + escapeScore N (point xr yr))/4

/-- Local structure and a certified point-sampling error for capped Mandelbrot escape time.
The two-node tensor Gaussian rule is less accurate than the midpoint grid on an explicit pixel. -/
theorem main :
    (∀ (N : ℕ) (z : ℂ), ∃ T ≤ N, escapeScore N z = (T : ℝ) ∧
      (∀ j < T, ‖orbit z j‖ ≤ 2) ∧ (T < N → 2 < ‖orbit z T‖)) ∧
    (∀ (N : ℕ) (z : ℂ), (∀ n < N, Complex.normSq (orbit z n) ≠ 4) →
      ∀ᶠ w in 𝓝 z, escapeScore N w = escapeScore N z) ∧
    (∀ (N m k : ℕ) (a b c d : ℝ), 0 < m → 0 < k → a < b → c < d →
      |pixelMean N a b c d - midpointMean N m k a b c d| ≤
        2*((2:ℝ)^N-1)*(1/(m:ℝ)+1/(k:ℝ))) ∧
    (|pixelMean 2 (7/4) (23/8) (-1/100) (1/100) - midpointMean 2 2 2 (7/4) (23/8) (-1/100) (1/100)| <
      |pixelMean 2 (7/4) (23/8) (-1/100) (1/100) - gaussTwoMean 2 (7/4) (23/8) (-1/100) (1/100)|) := by
  sorry

end OMA.S_mo_426020

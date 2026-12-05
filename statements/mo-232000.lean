import Mathlib

/-!
# Bergman Norm on a Bigger Domain

Source: https://mathoverflow.net/questions/232000
Answer: https://mathoverflow.net/a/232070
Problem on MathOverflow (CC BY-SA 4.0).

Let `D = Metric.ball (0 : ℂ) 1` be the open unit disk in `ℂ`. For an open
subset `E ⊆ D`, the `E`-Bergman `L²`-norm squared of a holomorphic function
`f : ℂ → ℂ` on `D` is `∫ z in E, ‖f z‖ ^ 2` (with respect to 2D Lebesgue area
measure `volume` on `ℂ`).

We formalize both parts of the answer to MathOverflow 232000:
1. Negative answer for a solid Euclidean triangle touching `∂D` at a single
   vertex: for the closed triangle `T = {z | 0 ≤ z.re ≤ 1 ∧ |z.im| ≤ (3/5)(1 - z.re)}`
   (which satisfies `T ⊆ closedBall 0 1` and `T ∩ sphere 0 1 = {1}`) and
   `E = D \ T`, there exist holomorphic functions `f_n` on `D` and a point
   `z₀ ∈ D \ E` such that `∫ z in E, ‖f_n z‖ ^ 2 ≤ 1` for all `n`, yet
   `‖f_n z₀‖ → ∞`.
2. Positive bound when `D \ E` is compactly contained in `D`: if `E ⊆ D` is
   open and contains the boundary annulus `D \ closedBall 0 (1 - ε)` for some
   `ε ∈ (0, 1)`, then on every closed disk `closedBall 0 r ⊂ D` (`0 ≤ r < 1`)
   there is a constant `C > 0` such that `‖f z₀‖ ^ 2 ≤ C * ∫ z in E, ‖f z‖ ^ 2`
   for every holomorphic `f` on `D` with `‖f‖²` integrable on `E` and every
   `z₀ ∈ closedBall 0 r`.
-/

open MeasureTheory

namespace OMA.S_mo_232000

/-- The open unit disk in `ℂ`. -/
def unitDisk : Set ℂ :=
  Metric.ball (0 : ℂ) 1

/-- The closed solid Euclidean triangle with vertices `1`, `(3/5) i`, `-(3/5) i`,
contained in the closed unit disk and touching the unit circle only at `1`. -/
def solidTriangle : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ (3 / 5 : ℝ) * (1 - z.re)}

theorem main :
    (solidTriangle ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      solidTriangle ∩ Metric.sphere (0 : ℂ) 1 = {1} ∧
      IsOpen (unitDisk \ solidTriangle) ∧
      ∃ (f : ℕ → ℂ → ℂ) (z₀ : ℂ),
        z₀ ∈ unitDisk \ (unitDisk \ solidTriangle) ∧
        (∀ n, DifferentiableOn ℂ (f n) unitDisk) ∧
        (∀ n, IntegrableOn (fun z => ‖f n z‖ ^ 2) (unitDisk \ solidTriangle) volume) ∧
        (∀ n, ∫ z in (unitDisk \ solidTriangle), ‖f n z‖ ^ 2 ≤ 1) ∧
        Filter.Tendsto (fun n => ‖f n z₀‖) Filter.atTop Filter.atTop) ∧
    (∀ (E : Set ℂ), IsOpen E → E ⊆ unitDisk →
      (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ unitDisk \ Metric.closedBall (0 : ℂ) (1 - ε) ⊆ E) →
      ∀ r : ℝ, 0 ≤ r → r < 1 →
        ∃ C : ℝ, 0 < C ∧
          ∀ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisk →
            IntegrableOn (fun z => ‖f z‖ ^ 2) E volume →
            ∀ z₀ ∈ Metric.closedBall (0 : ℂ) r,
              ‖f z₀‖ ^ 2 ≤ C * ∫ z in E, ‖f z‖ ^ 2) := by
  sorry

end OMA.S_mo_232000

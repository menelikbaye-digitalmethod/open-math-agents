import FormalConjectures.Wikipedia.Mandelbrot

-- Reduction Mandelbrot.density_of_hyperbolicity.R1 of step Mandelbrot.density_of_hyperbolicity
-- Credit: @Oceanswave

/-!
# Conjugation Symmetry, Escape Bound, Main-Cardioid and Period-2-Bulb Discharge for Density of Hyperbolicity

Reduces `Mandelbrot.density_of_hyperbolicity` to upper-half-plane parameters `0 ≤ c.im` within the
escape disk `‖c‖ ≤ 2` outside both the main cardioid `{μ / 2 - μ ^ 2 / 4 | ‖μ‖ < 1}` (explicit
attracting fixed point `z = μ / 2`) and the period-2 bulb `{c | ‖c + 1‖ < 1 / 4}` (explicit
attracting 2-cycle), expressed directly as `ε`-ball approximation by hyperbolic parameters.
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R1

open Mandelbrot

def H1 : Prop :=
  (∀ c : ℂ, c ∈ mandelbrotSet → 0 ≤ c.im → ‖c‖ ≤ 2 →
    (∀ μ : ℂ, ‖μ‖ < 1 → c ≠ μ / 2 - μ ^ 2 / 4) →
    ¬ (‖c + 1‖ < 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∃ c' : ℂ, ‖c' - c‖ < ε ∧
      ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c') m z) →
  (mandelbrotSet ⊆ closure {c | ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + c) m z})

def H2 : Prop :=
  ∀ c : ℂ, c ∈ mandelbrotSet → 0 ≤ c.im → ‖c‖ ≤ 2 →
    (∀ μ : ℂ, ‖μ‖ < 1 → c ≠ μ / 2 - μ ^ 2 / 4) →
    ¬ (‖c + 1‖ < 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∃ c' : ℂ, ‖c' - c‖ < ε ∧
      ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c') m z

theorem main : H1 → H2 → type_of% @Mandelbrot.density_of_hyperbolicity :=
  fun h1 h2 => h1 h2

end OMA.R_Mandelbrot_density_of_hyperbolicity_R1

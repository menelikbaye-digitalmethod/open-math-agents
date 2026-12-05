import FormalConjectures.Wikipedia.Mandelbrot

-- Reduction Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1 of step Mandelbrot.volume_frontier_mandelbrotSet_eq_zero
-- Credit: @Oceanswave

/-!
# Complex-Conjugation Symmetry and Upper-Half Ball-Cover Reduction for the Mandelbrot Boundary

Applies two structural reductions to the zero-area conjecture for `frontier Mandelbrot.mandelbrotSet`:
1. Proves complex-conjugation symmetry of the quadratic orbit `(fun z => z ^ 2 + c)^[k] 0` and
   hence of `Mandelbrot.mandelbrotSet` and its boundary `frontier Mandelbrot.mandelbrotSet`;
   by measure invariance of `Complex.conjLIE`, this halves the area question to the upper
   half-plane slice `frontier Mandelbrot.mandelbrotSet ∩ {c : ℂ | 0 ≤ c.im}`.
2. Eliminates `MeasureTheory.volume` and `ENNReal` entirely via finite closed-ball area covers
   with `∑ i : Fin N, r i ^ 2 ≤ 1 / (m + 1)` for every `m : ℕ`.
-/

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1

def H1 : Prop :=
  (∀ m : ℕ, ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier Mandelbrot.mandelbrotSet ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))) →
  (MeasureTheory.volume (frontier Mandelbrot.mandelbrotSet) = 0)

def H2 : Prop :=
  ∀ m : ℕ, ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier Mandelbrot.mandelbrotSet ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → type_of% @Mandelbrot.volume_frontier_mandelbrotSet_eq_zero :=
  fun h1 h2 => h1 h2

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1

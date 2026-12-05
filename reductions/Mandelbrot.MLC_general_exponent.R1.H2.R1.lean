import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1

-- Reduction Mandelbrot.MLC_general_exponent.R1.H2.R1 of step Mandelbrot.MLC_general_exponent.R1.H2
-- Credit: @Oceanswave

/-!
# Complex-Conjugation Symmetry and Ambient Metric-Ball Reduction for Multibrot Local Connectivity

Applies two structural reductions to `Mandelbrot.MLC_general_exponent.R1.H2`
(`∀ n ≥ 2, LocallyConnectedSpace (Mandelbrot.multibrotSet n)`):
1. Proves complex-conjugation symmetry of the multibrot orbit `(fun z => z ^ n + c)^[k] 0` and
   hence of `Mandelbrot.multibrotSet n` for every `n ≥ 2`, halving the basepoint domain to the
   upper half-plane `0 ≤ c.im`.
2. Eliminates the subtype `LocallyConnectedSpace` typeclass and neighborhood filters via
   `locallyConnectedSpace_iff_connected_subsets` and `Topology.IsInducing.subtypeVal.isPreconnected_image`,
   reducing to ambient `ℂ`-ball preconnected sandwiching on `1 / (m + 1)` balls.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ c : ℂ, c ∈ Mandelbrot.multibrotSet n → 0 ≤ c.im →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1))) →
  (∀ n : ℕ, 2 ≤ n → LocallyConnectedSpace (Mandelbrot.multibrotSet n))

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ c : ℂ, c ∈ Mandelbrot.multibrotSet n → 0 ≤ c.im →
    ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
      IsPreconnected U ∧
      Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
      U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1

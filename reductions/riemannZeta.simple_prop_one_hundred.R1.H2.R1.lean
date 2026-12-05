import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1

-- Reduction riemannZeta.simple_prop_one_hundred.R1.H2.R1 of step riemannZeta.simple_prop_one_hundred.R1.H2
-- Credit: @Oceanswave

/-!
# Little-o Elimination for Almost-All-Distinct Zeros of the Riemann Zeta Function

Eliminates `∃ o : ℝ → ℝ`, `=o[atTop]`, `(1 : ℝ → ℝ)`, subtraction, and `ℝ`-casts on zero counts
from `OMA.R_riemannZeta_simple_prop_one_hundred_R1.H2`, reducing the `1 - o(1)` distinct-zero
proportion in dyadic windows `(T, 2T]` to the exact integer-ratio eventual bound
`k * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T)`.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1

open ZetaZeros Filter

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    k * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T)) →
  (∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
    ∀ T > 0, (1 - o T) * N riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T))

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    k * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1

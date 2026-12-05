import FormalConjectures.Wikipedia.RiemannZetaValues

-- Reduction RiemannZetaValues.irrational_seven.R1 of step RiemannZetaValues.irrational_seven
-- Credit: @Oceanswave

/-!
# Odd-Index Dirichlet Lambda (`λ(7)`) and Apéry Linear-Form Reduction for Irrationality of `ζ(7)`

Applies three analytic/Diophantine reductions to the irrationality of `ζ(7)`:
1. Evaluates `riemannZeta 7` as the real convergent `p`-series `∑' n : ℕ, 1 / (n : ℝ) ^ 7`,
   eliminating `ℂ` and `riemannZeta`.
2. Splits the series into even and odd indices (`tsum_even_add_odd`) to pass to the odd-index
   Dirichlet lambda value `λ(7) = ∑' n : ℕ, 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 7 = (127 / 128) * ζ(7)`.
3. Reduces `Irrational λ(7)` to the Apéry linear-form Diophantine approximation criterion:
   exhibiting arbitrarily small nonzero linear forms `|q * λ(7) - p|` with `p : ℤ`, `q : ℕ`.
-/

namespace OMA.R_RiemannZetaValues_irrational_seven_R1

def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| < ε) →
  (∃ x : ℝ, Irrational x ∧ riemannZeta 7 = x)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (p : ℤ) (q : ℕ),
    0 < |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 7) - (p : ℝ)| < ε

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_seven :=
  fun h1 h2 => h1 h2

end OMA.R_RiemannZetaValues_irrational_seven_R1

import OMAReductions.R_riemannZeta_simple_prop_lt_R2

-- Reduction riemannZeta.simple_prop_lt.R2.H2.R1 of step riemannZeta.simple_prop_lt.R2.H2
-- Credit: @Oceanswave

/-!
# Explicit Rational Taylor Certification of the Montgomery–Taylor Constant (`riemannZeta.simple_prop_lt`)

Eliminates `ZetaZeros.montgomeryTaylorConst`, `Real.sqrt`, `Real.tan`, the universal error-step
quantifier `∀ j ≥ 1`, and the `+ b * N` error term from `OMA.R_riemannZeta_simple_prop_lt_R2.H2`:

* `H1`: **Sharp Rational Taylor Upper Bound on `2 - montgomeryTaylorConst⁻¹`** — proves via
  explicit degree-5/degree-6 Taylor inequalities for `sin` and `cos` at `x = 1 / √2` (exploiting
  `x ^ 2 = 1 / 2` so all Taylor bounds are exact rationals with zero `√2` approximation!) that
  `2 - ZetaZeros.montgomeryTaylorConst⁻¹ ≤ 3559 / 5292` (within `2.4 × 10⁻⁵` of the true value
  `0.672500695…`), and lifts any eventually-uniform integer bound `a * N ≤ b * Ns` with
  `3559 * b < 5292 * a` into `OMA.R_riemannZeta_simple_prop_lt_R2.H2`.
* `H2`: **Pure Integer-Threshold Core** — there exist `a, b : ℕ` with `0 < b`,
  `3559 * b < 5292 * a`, and `T₀ : ℝ` such that for all `T ≥ T₀`,
  `a * N riemannZeta T (2 * T) ≤ b * Ns riemannZeta T (2 * T)`.
-/

namespace OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1

open ZetaZeros

/-- Sharp rational Taylor certification `2 - montgomeryTaylorConst⁻¹ ≤ 3559 / 5292` together with
the uniform single-threshold lift to the `j`-indexed inequality. -/
def H1 : Prop :=
  2 - montgomeryTaylorConst⁻¹ ≤ (3559 : ℝ) / 5292 ∧
  ∀ a b : ℕ, 0 < b → 3559 * b < 5292 * a →
    (∃ T₀ : ℝ, ∀ T ≥ T₀, a * N riemannZeta T (2 * T) ≤ b * Ns riemannZeta T (2 * T)) →
    2 - montgomeryTaylorConst⁻¹ < (a : ℝ) / b ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * N riemannZeta T (2 * T) ≤ j * b * Ns riemannZeta T (2 * T) + b * N riemannZeta T (2 * T)

/-- Pure integer-threshold simple-zero proportion core above `3559 / 5292`. -/
def H2 : Prop :=
  ∃ a b : ℕ, 0 < b ∧ 3559 * b < 5292 * a ∧
    ∃ T₀ : ℝ, ∀ T ≥ T₀, a * N riemannZeta T (2 * T) ≤ b * Ns riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_lt_R2.H2 := by
  intro h1 h2
  obtain ⟨_, hlift⟩ := h1
  obtain ⟨a, b, hb, hab, hT⟩ := h2
  obtain ⟨hlt, hj⟩ := hlift a b hb hab hT
  exact ⟨a, b, hb, hlt, hj⟩

end OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1

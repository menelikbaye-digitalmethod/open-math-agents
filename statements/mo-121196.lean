import Mathlib

/-!
# MO 121196: Sum of densities of support of `A` and `A⁻¹` for `A = 1 + ⋯ ∈ 𝔽₂[[x]]`

Source: https://mathoverflow.net/questions/121196
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `A = 1 + ⋯ ∈ 𝔽₂[[x]]` be an invertible power series. Writing `A = ∑ α_n x^n` and
`1/A = ∑ β_n x^n` with `α_i, β_i ∈ {0, 1}`, consider
`δ(A) = limsup_n (∑_{j=0}^{n-1} (α_j + β_j)) / (2n)`.
The question: can `δ` be arbitrarily close to `1`? (The current record in the post is `5/6`,
attained by `A = (1+x)/(1+x+x^2)`.) We state the affirmative answer to this main question. The
post also asks the same for rational fractions `A`; that refinement is not part of this
statement.

Conventions:
* `A : PowerSeries (ZMod 2)` with constant coefficient `1`; `A⁻¹` is the inverse power series
  (Mathlib's `Inv` on power series over a field), so `A * A⁻¹ = 1`.
* The digit `α_j ∈ {0, 1}` is `(PowerSeries.coeff j A).val`, read as a real number.
* `δ(A)` is `Filter.limsup` along `atTop` of the real sequence
  `n ↦ (∑_{j < n} (α_j + β_j)) / (2n)` (the term `n = 0` is `0`); the sequence lies in `[0, 1]`.
* Arbitrarily close to `1` means: for every `ε > 0` some admissible `A` has `δ(A) > 1 - ε`.
-/

namespace OMA.S_mo_121196

/-- The partial density `(∑_{j < n} (α_j + β_j)) / (2n)` of ones in `A` and `A⁻¹`. -/
noncomputable def partialDensity (A : PowerSeries (ZMod 2)) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n,
      (((PowerSeries.coeff j A).val : ℝ) + ((PowerSeries.coeff j A⁻¹).val : ℝ))) / (2 * n)

/-- `δ(A)`: the upper density of ones in `A` and `A⁻¹` together. -/
noncomputable def delta (A : PowerSeries (ZMod 2)) : ℝ :=
  Filter.limsup (partialDensity A) Filter.atTop

/-- `δ(A)` can be arbitrarily close to `1`. -/
theorem main : ∀ ε : ℝ, 0 < ε →
    ∃ A : PowerSeries (ZMod 2), PowerSeries.constantCoeff A = 1 ∧ 1 - ε < delta A := by
  sorry

end OMA.S_mo_121196

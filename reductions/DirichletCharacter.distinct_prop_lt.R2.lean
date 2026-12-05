import FormalConjectures.Paper.RiemannZetaZeros

/-!
# A proportion of zeros of `L(s, χ)` above `(3 - montgomeryTaylorConst⁻¹) / 2` that are distinct: a rational, integer core

The target asks for `c > (3 - montgomeryTaylorConst⁻¹) / 2` and a real error `o(T) → 0` with
`(c - o(T)) N(T, 2T) ≤ Nd(T, 2T)` for every `T > 0`.
`H2` is the integer core: a rational `a / b > (3 - montgomeryTaylorConst⁻¹) / 2` such that, for every `j ≥ 1`,
`j a N(T, 2T) ≤ j b Nd(T, 2T) + b N(T, 2T)` for all large `T`
(that is, `Nd / N ≥ a / b - 1 / j`, in natural numbers).
`H1` is the bridge: `c = a / b` and `o(T) = max (c - Nd/N) 0` (and `0` when `N = 0`) satisfy the
inequality for every `T > 0`, and the core gives `0 ≤ o(T) ≤ 1/j` for large `T`, so `o = o(1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_DirichletCharacter_distinct_prop_lt_R2

open ZetaZeros Filter Asymptotics

/-- Bridge: a rational proportion `a / b` attained up to `1 / j` for every `j` gives the target. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M),
    (∃ a b : ℕ, 0 < b ∧ (3 - montgomeryTaylorConst⁻¹) / 2 < (a : ℝ) / b ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * b * Nd (DirichletCharacter.LFunction χ) T (2 * T) + b * N (DirichletCharacter.LFunction χ) T (2 * T)) →
    ∃ c > (3 - montgomeryTaylorConst⁻¹) / 2, ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ Nd (DirichletCharacter.LFunction χ) T (2 * T)

/-- Integer core: a rational `a / b > (3 - montgomeryTaylorConst⁻¹) / 2` with `j a N ≤ j b Nd + b N` eventually, for every `j ≥ 1`. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ a b : ℕ, 0 < b ∧ (3 - montgomeryTaylorConst⁻¹) / 2 < (a : ℝ) / b ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * b * Nd (DirichletCharacter.LFunction χ) T (2 * T) + b * N (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → type_of% @DirichletCharacter.distinct_prop_lt := by
  intro h1 h2 M _ χ hχ
  exact h1 M χ (h2 M χ hχ)

end OMA.R_DirichletCharacter_distinct_prop_lt_R2

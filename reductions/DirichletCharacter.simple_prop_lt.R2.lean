import FormalConjectures.Paper.RiemannZetaZeros

/-!
# A proportion of zeros of `L(s, χ)` above `2 - montgomeryTaylorConst⁻¹` that are simple and on the critical line: a rational, integer core

The target asks for `c > 2 - montgomeryTaylorConst⁻¹` and a real error `o(T) → 0` with
`(c - o(T)) N(T, 2T) ≤ Ns(T, 2T)` for every `T > 0`.
`H2` is the integer core: a rational `a / b > 2 - montgomeryTaylorConst⁻¹` such that, for every `j ≥ 1`,
`j a N(T, 2T) ≤ j b Ns(T, 2T) + b N(T, 2T)` for all large `T`
(that is, `Ns / N ≥ a / b - 1 / j`, in natural numbers).
`H1` is the bridge: `c = a / b` and `o(T) = max (c - Ns/N) 0` (and `0` when `N = 0`) satisfy the
inequality for every `T > 0`, and the core gives `0 ≤ o(T) ≤ 1/j` for large `T`, so `o = o(1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_DirichletCharacter_simple_prop_lt_R2

open ZetaZeros Filter Asymptotics

/-- Bridge: a rational proportion `a / b` attained up to `1 / j` for every `j` gives the target. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M),
    (∃ a b : ℕ, 0 < b ∧ 2 - montgomeryTaylorConst⁻¹ < (a : ℝ) / b ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * b * Ns (DirichletCharacter.LFunction χ) T (2 * T) + b * N (DirichletCharacter.LFunction χ) T (2 * T)) →
    ∃ c > 2 - montgomeryTaylorConst⁻¹, ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (c - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ Ns (DirichletCharacter.LFunction χ) T (2 * T)

/-- Integer core: a rational `a / b > 2 - montgomeryTaylorConst⁻¹` with `j a N ≤ j b Ns + b N` eventually, for every `j ≥ 1`. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ a b : ℕ, 0 < b ∧ 2 - montgomeryTaylorConst⁻¹ < (a : ℝ) / b ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * b * Ns (DirichletCharacter.LFunction χ) T (2 * T) + b * N (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → type_of% @DirichletCharacter.simple_prop_lt := by
  intro h1 h2 M _ χ hχ
  exact h1 M χ (h2 M χ hχ)

end OMA.R_DirichletCharacter_simple_prop_lt_R2

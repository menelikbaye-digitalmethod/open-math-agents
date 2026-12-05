import FormalConjectures.Paper.RiemannZetaZeros

/-!
# Almost all zeros of `L(s, χ)` are simple and on the critical line: an integer-ratio core

The target asks, for primitive `χ`, for a real error `o(T) → 0` with
`(1 - o(T)) N(T, 2T) ≤ Ns(T, 2T)` for every `T > 0`.
`H2` is the integer core: for every primitive `χ` and every `j ≥ 1`,
`(j - 1) N(T, 2T) ≤ j Ns(T, 2T)` for all large `T` (natural-number counts and multipliers only).
`H1` is the bridge, for any character: `o(T) = max (1 - Ns/N) 0` (and `0` when `N = 0`) satisfies
the inequality for every `T > 0`, and the core gives `0 ≤ o(T) ≤ 1/j` for large `T`, so `o = o(1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2

open ZetaZeros Filter Asymptotics

/-- Bridge: the integer ratio bounds for every `j` give `(1 - o(1)) N ≤ Ns`. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M),
    (∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (j - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * Ns (DirichletCharacter.LFunction χ) T (2 * T)) →
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T > 0, (1 - o T) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ Ns (DirichletCharacter.LFunction χ) T (2 * T)

/-- Integer core: for primitive `χ`, `(j - 1) N(T, 2T) ≤ j Ns(T, 2T)` for all large `T`,
for every `j ≥ 1`. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (j - 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤ j * Ns (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → type_of% @DirichletCharacter.simple_prop_one_hundred := by
  intro h1 h2 M _ χ hχ
  exact h1 M χ (h2 M χ hχ)

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2

import FormalConjectures.GreensOpenProblems.«66»

/-!
# Green's problem 66: an integer core for sums of two squares in `[X - X^(1/4)/10, X]`

The target quantifies over real `X` with the real power `X^(1/4)`. `H2` is the integer core over
natural `M`: eventually some `n ≤ M` is a sum of two squares with `10^4 (M + 1 - n)^4 ≤ M`.
`H1` is the bridge: with `M = ⌊X⌋`, fourth roots give `10 (M + 1 - n) ≤ M^(1/4) ≤ X^(1/4)`, so
`n ≥ M + 1 - X^(1/4)/10 > X - X^(1/4)/10`, and `n ≤ M ≤ X`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green66_green_66_R2

open Filter

/-- Bridge: the integer statement over `M = ⌊X⌋` gives the real statement over `X`. -/
def H1 : Prop :=
  (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ n : ℕ, n ≤ M ∧ Green66.IsSumOfTwoSquares n ∧
      10 ^ 4 * (M + 1 - n) ^ 4 ≤ M) →
    ∀ᶠ X : ℝ in atTop,
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧
        (n : ℝ) ∈ Set.Icc (X - (1 / 10 : ℝ) * X ^ (1 / 4 : ℝ)) X

/-- Integer core: eventually some `n ≤ M` is a sum of two squares with `10^4 (M + 1 - n)^4 ≤ M`. -/
def H2 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ n : ℕ, n ≤ M ∧ Green66.IsSumOfTwoSquares n ∧
    10 ^ 4 * (M + 1 - n) ^ 4 ≤ M

theorem main : H1 → H2 → type_of% @Green66.green_66 := fun h1 h2 => h1 h2

end OMA.R_Green66_green_66_R2

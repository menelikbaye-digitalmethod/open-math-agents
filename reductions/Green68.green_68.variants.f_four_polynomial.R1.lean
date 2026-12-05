import FormalConjectures.GreensOpenProblems.«68»

/-!
# Green's problem 68 (`d = 4`, polynomial form): an integer core over exponents `2 + 1/j`

The target quantifies over real `ε > 0` with the real power `p^(2+ε)` and a real constant. `H2` is
the integer core: for every `j ≥ 1` a natural `C` with `f(p)^j ≤ C^j p^(2j+1)` for every prime `p`.
`H1` is the bridge: `(p^(2+1/j))^j = p^(2j+1)`, so `j`-th roots give `f(p) ≤ C p^(2+1/j)`, and for
`ε > 0` we pick `j` with `1/j ≤ ε`, so `p^(2+1/j) ≤ p^(2+ε)` (as `p ≥ 1`).
-/

-- Credit: @dogaozden

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1

/-- Bridge: the integer bounds for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      Green68.maxNoThreeCollinear 4 p ^ j ≤ C ^ j * p ^ (2 * j + 1)) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
      (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ C * (p : ℝ) ^ (2 + ε)

/-- Integer core: for every `j ≥ 1`, `f(p)^j ≤ C^j p^(2j+1)` for every prime `p`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
    Green68.maxNoThreeCollinear 4 p ^ j ≤ C ^ j * p ^ (2 * j + 1)

theorem main : H1 → H2 → type_of% @Green68.green_68.variants.f_four_polynomial :=
  fun h1 h2 => h1 h2

end OMA.R_Green68_green_68_variants_f_four_polynomial_R1

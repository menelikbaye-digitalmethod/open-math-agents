import FormalConjectures.ErdosProblems.«950»

/-!
# Erdős Problem 950 (weaker prime-counting form): an integer core over `ε = 1/j`

The target asks, for every real `ε > 0`, that eventually some `y < x` has
`π(x) < π(y) + ε π(x - y)`. `H2` is the integer core: for every `j ≥ 1`, eventually some `y < x`
has `j π(x) < j π(y) + π(x - y)`. `H1` is the bridge: given `ε > 0`, pick `j` with `1/j < ε`;
dividing by `j` gives `π(x) < π(y) + π(x - y)/j ≤ π(y) + ε π(x - y)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2

open Filter
open scoped Asymptotics Nat.Prime

/-- Bridge: the integer statements for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∀ᶠ x in atTop, ∃ y < x, j * π x < j * π y + π (x - y)) →
    ∀ ε > 0, ∀ᶠ x in atTop, ∃ y < x,
      (π x : ℝ) < (π y : ℝ) + ε * (π (x - y) : ℝ)

/-- Integer core: for every `j ≥ 1`, eventually some `y < x` has `j π(x) < j π(y) + π(x - y)`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ x in atTop, ∃ y < x, j * π x < j * π y + π (x - y)

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.variants.weaker_pi := fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2

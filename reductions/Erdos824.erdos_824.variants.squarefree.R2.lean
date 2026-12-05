import FormalConjectures.ErdosProblems.«824»

/-!
# Erdős Problem 824 (squarefree variant): an integer core over exponents `2 - 1/j`

The target asks, for every real `ε > 0`, for `x^(2-ε) < h(x)` eventually (real powers). `H2` is the
integer core: for every `j ≥ 1`, eventually `x^(2j) < h(x)^j x` (natural powers only). `H1` is the
bridge: `(x^(2-1/j))^j x = x^(2j)`, so `j`-th roots give `x^(2-1/j) < h(x)`, and for `ε > 0` we
pick `j` with `1/j ≤ ε`, so `x^(2-ε) ≤ x^(2-1/j)` for `x ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos824_erdos_824_variants_squarefree_R2

open Filter
open scoped ArithmeticFunction.sigma

/-- Bridge: the integer bounds for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, x ^ (2 * j) < Erdos824.hSquarefree x ^ j * x) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (2 - ε) < (Erdos824.hSquarefree x : ℝ)

/-- Integer core: eventually `x^(2j) < h(x)^j x`, for every `j ≥ 1`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, x ^ (2 * j) < Erdos824.hSquarefree x ^ j * x

theorem main : H1 → H2 → type_of% @Erdos824.erdos_824.variants.squarefree := fun h1 h2 => h1 h2

end OMA.R_Erdos824_erdos_824_variants_squarefree_R2

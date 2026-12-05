import FormalConjectures.ErdosProblems.«954»

/-!
# Erdős Problem 954 (upper bound): an integer core over the error terms `1/j`

The target asks, for every real `ε > 0`, for `S(x) ≤ (1 + ε) x` eventually. `H2` is the integer core:
for every `j ≥ 1`, eventually `j S(x) ≤ (j + 1) x`. `H1` is the bridge: given `ε > 0`, pick `j` with
`1/j < ε`; then `S(x) ≤ (1 + 1/j) x ≤ (1 + ε) x`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos954_erdos_954_variants_upper_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `j S(x) ≤ (j+1) x` for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j * Erdos954.solutionCount x ≤ (j + 1) * x) →
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop, (Erdos954.solutionCount x : ℝ) ≤ (1 + ε) * x

/-- Integer core: eventually `j S(x) ≤ (j + 1) x`, for every `j ≥ 1`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j * Erdos954.solutionCount x ≤ (j + 1) * x

theorem main : H1 → H2 → type_of% @Erdos954.erdos_954.variants.upper := fun h1 h2 => h1 h2

end OMA.R_Erdos954_erdos_954_variants_upper_R2

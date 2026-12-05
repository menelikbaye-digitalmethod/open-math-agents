import FormalConjectures.ErdosProblems.«368»

/-!
# Erdős Problem 368 (upper bound): an integer core with the ternary logarithm

`F(n)` is the largest prime factor of `n(n+1)`. `H2` is the integer core: for every `j ≥ 1` and
`N` there is `n ≥ N` with `F(n)^j < ⌊log₃ n⌋^{2j+1}`. `H1` is the bridge: `⌊log₃ n⌋ ≤ log n`
(since `log 3 > 1`), so taking `j`-th roots `F(n) < ⌊log₃ n⌋^{2 + 1/j} ≤ (log n)^{2 + 1/j}
≤ (log n)^{2 + ε}` once `1/j ≤ ε` and `log n ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos368_erdos_368_upper_bound_R2

open Filter

/-- Bridge: the frequent integer bounds for every `j` give the real-exponent statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∀ N : ℕ, ∃ n ≥ N, Erdos368.F n ^ j < (Nat.log 3 n) ^ (2 * j + 1)) →
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, (Erdos368.F n : ℝ) < Real.log n ^ (2 + ε)

/-- Integer core: for every `j ≥ 1`, `F(n)^j < ⌊log₃ n⌋^{2j+1}` for arbitrarily large `n`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ N : ℕ, ∃ n ≥ N, Erdos368.F n ^ j < (Nat.log 3 n) ^ (2 * j + 1)

theorem main : H1 → H2 → type_of% @Erdos368.erdos_368.upper_bound :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos368_erdos_368_upper_bound_R2

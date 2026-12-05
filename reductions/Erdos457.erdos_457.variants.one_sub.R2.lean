import FormalConjectures.ErdosProblems.«457»

/-!
# Erdős 457 (one_sub): a cleared-denominator core with `ε = 1/(m+1)`

The target asks for `ε > 0` with `q(n, log n) < (1 - ε) log² n` eventually. `H2` is the cleared-denominator core:
a natural `m` with `(m+1) q(n, log n) < m log² n` eventually. `H1` is the bridge: `ε = 1/(m+1)` gives
`1 - ε = m/(m+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos457_erdos_457_variants_one_sub_R2

open Filter Asymptotics

/-- Bridge: `(m+1) q < m log² n` eventually gives the statement with `ε = 1/(m+1)`. -/
def H1 : Prop :=
  (∃ m : ℕ, ∀ᶠ n in Filter.atTop, ((m : ℝ) + 1) * (Erdos457.q n (Real.log n) : ℝ) < (m : ℝ) * Real.log n ^ 2) →
    ∃ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, Erdos457.q n (Real.log n) < (1 - ε) * Real.log n ^ 2

/-- Cleared-denominator core: some natural `m` with `(m+1) q(n, log n) < m log² n` eventually. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ᶠ n in Filter.atTop, ((m : ℝ) + 1) * (Erdos457.q n (Real.log n) : ℝ) < (m : ℝ) * Real.log n ^ 2

theorem main : H1 → H2 → type_of% @Erdos457.erdos_457.variants.one_sub := fun h1 h2 => h1 h2

end OMA.R_Erdos457_erdos_457_variants_one_sub_R2

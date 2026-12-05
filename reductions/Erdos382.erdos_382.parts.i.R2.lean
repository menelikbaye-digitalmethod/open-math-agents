import FormalConjectures.ErdosProblems.«382»

/-!
# Erdős Problem 382 (i): an integer core over the exponents `1/m`

The target asks, for every real `ε > 0`, that eventually `v - u ≤ v ^ ε` whenever the largest prime
of `u ⋯ v` is repeated. `H2` is the integer core: for every `m ≥ 1`, eventually `(v - u) ^ m ≤ v`.
`H1` is the bridge: pick `m` with `1/m < ε`; then `v - u ≤ v ^ (1/m) ≤ v ^ ε` for `v ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos382_erdos_382_parts_i_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `(v - u) ^ m ≤ v` for every `m ≥ 1` give `v - u ≤ v ^ ε` for every `ε > 0`. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ v : ℕ, N ≤ v → ∀ u : ℕ, Erdos382.LargestPrimeRepeated u v → (v - u) ^ m ≤ v) →
    ∀ ε > (0 : ℝ), ∀ᶠ v : ℕ in atTop, ∀ u : ℕ, Erdos382.LargestPrimeRepeated u v → ((v - u : ℕ) : ℝ) ≤ (v : ℝ) ^ ε

/-- Integer core: for every `m ≥ 1`, eventually `(v - u) ^ m ≤ v` whenever the largest prime is repeated. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ v : ℕ, N ≤ v → ∀ u : ℕ, Erdos382.LargestPrimeRepeated u v → (v - u) ^ m ≤ v

theorem main : H1 → H2 → type_of% @Erdos382.erdos_382.parts.i := fun h1 h2 => h1 h2

end OMA.R_Erdos382_erdos_382_parts_i_R2

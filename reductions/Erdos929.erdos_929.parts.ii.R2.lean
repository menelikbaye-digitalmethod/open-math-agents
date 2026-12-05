import FormalConjectures.ErdosProblems.«929»

/-!
# Erdős Problem 929 (ii): an integer core with exponents `1 - 1/m`

The target asks, for every `ε > 0`, that eventually `k^(1-ε) ≤ S(k)`. `H2` is the integer core: for every
`m ≥ 1`, eventually `k^(m-1) ≤ S(k)^m` (natural powers). `H1` is the bridge: given `ε`, pick `m` with `1/m < ε`;
then `k^(1-ε) ≤ k^(1-1/m) = (k^(m-1))^(1/m) ≤ (S(k)^m)^(1/m) = S(k)` for `k ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos929_erdos_929_parts_ii_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `k^(m-1) ≤ S(k)^m` for every `m ≥ 1` give `k^(1-ε) ≤ S(k)` for every `ε > 0`. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop, k ^ (m - 1) ≤ Erdos929.S k ^ m) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (1 - ε) ≤ (Erdos929.S k : ℝ)

/-- Integer core: for every `m ≥ 1`, eventually `k^(m-1) ≤ S(k)^m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop, k ^ (m - 1) ≤ Erdos929.S k ^ m

theorem main : H1 → H2 → type_of% @Erdos929.erdos_929.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos929_erdos_929_parts_ii_R2

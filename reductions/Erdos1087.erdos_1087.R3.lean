import FormalConjectures.ErdosProblems.«1087»

/-!
# Erdős Problem 1087: an integer core for `f(n) = O(n^(3+ε))` for every `ε > 0`

The target quantifies over real `ε > 0` with real powers. `H2` is the integer core over the
exponents `3 + 1/k`: for every `k ≥ 1`, integers `C, N₀` with `f(n)^k ≤ C^k n^(3k+1)` for
`n ≥ N₀`. `H1` is the bridge: `k`-th roots give `f(n) ≤ C n^(3+1/k)`, and for `ε > 0` we pick
`k` with `1/k ≤ ε`, so `n^(3+1/k) ≤ n^(3+ε)` for `n ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1087_erdos_1087_R3

open Filter Asymptotics
open scoped EuclideanGeometry

/-- Bridge: the integer bounds `f(n)^k ≤ C^k n^(3k+1)` for every `k` give `f(n) = O(n^(3+ε))`. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Erdos1087.f n ^ k ≤ C ^ k * n ^ (3 * k + 1)) →
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (Erdos1087.f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)

/-- Integer core: `f(n)^k ≤ C^k n^(3k+1)` for large `n`, for every `k ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    Erdos1087.f n ^ k ≤ C ^ k * n ^ (3 * k + 1)

theorem main : H1 → H2 → type_of% @Erdos1087.erdos_1087 := fun h1 h2 => h1 h2

end OMA.R_Erdos1087_erdos_1087_R3

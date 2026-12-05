import FormalConjectures.ErdosProblems.«687»

/-!
# Erdős Problem 687 (Maier–Pomerance form): an integer core with binary logarithms

The target asks, for every real `ε > 0`, for `Y(x) = O(x (log x)^(2+ε))` with real logarithms and
real powers. `H2` is the integer core: for every `k ≥ 1`, integers `C, N` with
`Y(x)^k ≤ C^k x^k L^(2k+1)` for `x ≥ N`, where `L = Nat.log 2 x`. `H1` is the bridge: `k`-th roots
give `Y(x) ≤ C x L^(2+1/k)`, then `L ≤ log x / log 2 ≤ 2 log x` and `2^(2+1/k) ≤ 8` give
`Y(x) ≤ 8C x (log x)^(2+1/k)`, and for `ε > 0` we pick `k` with `1/k ≤ ε` (using `log x ≥ 1`).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3

open Filter Asymptotics

/-- Bridge: the integer binary-logarithm bounds for every `k` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      Erdos687.Y x ^ k ≤ C ^ k * x ^ k * Nat.log 2 x ^ (2 * k + 1)) →
    ∀ ε > (0 : ℝ), (fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ) * Real.log x ^ (2 + ε))

/-- Integer core: `Y(x)^k ≤ C^k x^k (log₂ x)^(2k+1)` for large `x`, for every `k ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    Erdos687.Y x ^ k ≤ C ^ k * x ^ k * Nat.log 2 x ^ (2 * k + 1)

theorem main : H1 → H2 → type_of% @Erdos687.erdos_687.variants.maier_pomerance :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3

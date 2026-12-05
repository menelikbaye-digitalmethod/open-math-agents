import FormalConjectures.ErdosProblems.«233»

/-!
# Erdős Problem 233: an integer core for `∑ d_n² = O(N log² N)` with the binary logarithm

`H2` is the integer core: naturals `C, N₀` with `∑_{n<N} d_n² ≤ C N ⌊log₂ N⌋²` for `N ≥ N₀`
(`d_n` the prime gaps). `H1` is the bridge: `⌊log₂ N⌋ log 2 ≤ log N` and `log 2 > 1/2` give
`⌊log₂ N⌋ ≤ 2 log N`, hence `∑_{n<N} d_n² ≤ 4C · N (log N)²`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos233_erdos_233_R2

open Filter Real

/-- Bridge: the binary-logarithm bound gives the real `O(N log² N)` bound. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, ∀ N ≥ N₀, ∑ n ∈ Finset.range N, (primeGap n) ^ 2 ≤ C * N * (Nat.log 2 N) ^ 2) →
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop] fun N => N * (log N)^2

/-- Integer core: `∑_{n<N} d_n² ≤ C N ⌊log₂ N⌋²` for all large `N`. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, ∀ N ≥ N₀, ∑ n ∈ Finset.range N, (primeGap n) ^ 2 ≤ C * N * (Nat.log 2 N) ^ 2

theorem main : H1 → H2 → type_of% @Erdos233.erdos_233 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos233_erdos_233_R2

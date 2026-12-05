import FormalConjectures.ErdosProblems.«89»

/-!
# Erdős Problem 89: an integer core for `n / √(log n) = O(minimal distinct distances)`

The target is a real big-O statement involving `√(log n)`. `H2` is the integer core with the binary
logarithm `Nat.log 2`: integers `C, N₀` with `n^2 ≤ C^2 g(n)^2 ⌊log₂ n⌋` for `n ≥ N₀`, where `g(n)` is the
minimal number of distinct distances of `n` points in the plane. `H1` is the bridge:
`2^⌊log₂ n⌋ ≤ n` gives `⌊log₂ n⌋ log 2 ≤ log n`, and `log 2 > 1/2` turns the integer bound into
`n^2 ≤ 4 C^2 g(n)^2 log n`; taking square roots yields `n / √(log n) ≤ 2 C g(n)` for `n ≥ 2`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos89_erdos_89_R3

open Filter EuclideanGeometry

/-- Bridge: the integer bound with `⌊log₂ n⌋` implies the real big-O bound with `√(log n)`. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n ^ 2 ≤ C ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * Nat.log 2 n) →
    (fun (n : ℕ) => n/(n : ℝ).log.sqrt) =O[atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ))

/-- Integer core: `n^2 ≤ C^2 g(n)^2 ⌊log₂ n⌋` for all large `n`. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n ^ 2 ≤ C ^ 2 * minimalDistinctDistances ℝ² n ^ 2 * Nat.log 2 n

theorem main : H1 → H2 → type_of% @Erdos89.erdos_89 := fun h1 h2 => h1 h2

end OMA.R_Erdos89_erdos_89_R3

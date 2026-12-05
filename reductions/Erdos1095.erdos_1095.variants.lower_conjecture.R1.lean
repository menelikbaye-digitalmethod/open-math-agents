import FormalConjectures.ErdosProblems.«1095»

/-!
# Erdős Problem 1095 (lower conjecture `g(k) ≥ exp(c k / log k)`): an integer core

The target asks for a real `c > 0` with `g(k) ≥ exp(c k / log k)` for all large `k`.
`H2` is the integer core with binary logarithms: some natural `C ≥ 1` has
`k ≤ C · log₂ g(k) · log₂ k` for all large `k` (`Nat.log 2`, natural numbers only).
`H1` is the bridge: `log₂ g · log 2 ≤ log g` and `log₂ k · log 2 ≤ log k`, so with `c = (log 2)^2 / C`
we get `c k ≤ log g(k) · log k`, i.e. `exp(c k / log k) ≤ g(k)`.
-/

-- Credit: @dogaozden

open Real Filter

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1

/-- Bridge: the `Nat.log 2` integer bound gives `g(k) ≥ exp(c k / log k)`. -/
def H1 : Prop :=
  (∃ C K : ℕ, 1 ≤ C ∧ ∀ k ≥ K, k ≤ C * Nat.log 2 (Erdos1095.g k) * Nat.log 2 k) →
    ∃ c > 0, ∀ᶠ k in atTop, (Erdos1095.g k : ℝ) ≥ exp (c * k / log k)

/-- Integer core: `k ≤ C · log₂ g(k) · log₂ k` for all large `k`. -/
def H2 : Prop :=
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k ≥ K, k ≤ C * Nat.log 2 (Erdos1095.g k) * Nat.log 2 k

theorem main : H1 → H2 → type_of% @Erdos1095.erdos_1095.variants.lower_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1

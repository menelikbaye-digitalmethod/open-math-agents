import FormalConjectures.ErdosProblems.«238»

/-!
# Erdős Problem 238: an integer core with natural constants and the binary logarithm

The target asks, for all `c₁ > 0` (real) and `c₂ > 0` (it elaborates in `ℕ`) and all large real `x`, for `k > c₁ log x` consecutive
primes up to `x` whose consecutive gaps all exceed `c₂`. `H2` is the integer core: for all natural
`a, b`, for all large natural `X`, there are `k > a ⌊log₂ X⌋` consecutive primes up to `X` with all
gaps `> b`. `H1` is the bridge: apply the core with `a = ⌈2c₁⌉`, `b = c₂` (the statement's `c₂` elaborates in `ℕ`) at `X = ⌊x⌋`; then
`log x < (⌊log₂ X⌋ + 1) log 2 ≤ 2 ⌊log₂ X⌋` gives `c₁ log x < k`, and the primes `≤ X` are `≤ x`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos238_erdos_238_R2

open Filter Real

/-- Bridge: the natural-constant, binary-log core gives the real statement. -/
def H1 : Prop :=
  (∀ a b : ℕ, ∃ N : ℕ, ∀ X ≥ N, ∃ k : ℕ, a * Nat.log 2 X < k ∧
      ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ X ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), b < primeGap (m + i.1)) →
    ∀ᵉ (c₁ > 0) (c₂ > 0), ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
      c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
      ∧ ∀ i : Fin (k - 1), c₂ < primeGap (m + i.1)

/-- Integer core: more than `a ⌊log₂ X⌋` consecutive primes up to `X` with all gaps `> b`. -/
def H2 : Prop :=
  ∀ a b : ℕ, ∃ N : ℕ, ∀ X ≥ N, ∃ k : ℕ, a * Nat.log 2 X < k ∧
    ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ X ∧ f i = (m + i.1).nth Nat.Prime)
    ∧ ∀ i : Fin (k - 1), b < primeGap (m + i.1)

theorem main : H1 → H2 → type_of% @Erdos238.erdos_238 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos238_erdos_238_R2

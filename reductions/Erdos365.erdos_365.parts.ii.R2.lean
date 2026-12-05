import FormalConjectures.ErdosProblems.«365»

/-!
# Erdős Problem 365 (ii): an integer core for the polylogarithmic bound

With `P(x)` the number of `n ≤ x` such that `n` and `n + 1` are both powerful, the target asks for
`C > 0` and `k` with `P(x) ≤ C (log x)^k` eventually. `H2` is the integer core: naturals `C, k, N`
with `P(x) ≤ C (⌊log₂ x⌋ + 1)^k` for `x ≥ N`. `H1` is the bridge: `⌊log₂ x⌋ log 2 ≤ log x`,
`log 2 > 0.69` and `log x ≥ 1` (for `x ≥ 3`) give `⌊log₂ x⌋ + 1 ≤ 3 log x`, so
`P(x) ≤ (C + 1) 3^k (log x)^k`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos365_erdos_365_parts_ii_R2

open Filter

/-- Bridge: the binary-logarithm bound gives the real polylogarithmic bound. -/
def H1 : Prop :=
  (∃ C k N : ℕ, ∀ x ≥ N,
      {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard ≤
        C * (Nat.log 2 x + 1) ^ k) →
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in Filter.atTop,
      ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard : ℝ) ≤
        C * (Real.log x) ^ k

/-- Integer core: `P(x) ≤ C (⌊log₂ x⌋ + 1)^k` for all large `x`. -/
def H2 : Prop :=
  ∃ C k N : ℕ, ∀ x ≥ N,
    {n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard ≤
      C * (Nat.log 2 x + 1) ^ k

theorem main : H1 → H2 → type_of% @Erdos365.erdos_365.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos365_erdos_365_parts_ii_R2

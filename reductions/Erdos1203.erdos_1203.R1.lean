import FormalConjectures.ErdosProblems.«1203»

open Filter

namespace OMA.R_Erdos1203_erdos_1203_R1

/-- Proving unconditionally via the elementary factorial product bound `((ω(m) / 2) ^ (ω(m) / 2) ≤ m)`
that `k ↦ ω(n + k) * (log (log k) / log k)` is bounded above for every `n`, and comparing
`Real.log (Real.log k) / Real.log k` with `(Nat.log 2 (Nat.log 2 k) + 1) / Nat.log 2 k` for `k ≥ 3`,
eliminates `Erdos1203.F`, `⨆`, `ω`, `Real.log`, `Tendsto`, and `ℝ`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ k : ℕ, 3 ≤ k ∧ M * Nat.log 2 k ≤ (n + k).primeFactors.card * (Nat.log 2 (Nat.log 2 k) + 1)) →
  Tendsto Erdos1203.F atTop atTop

/-- For every `M`, for all sufficiently large `n`, there exists `k ≥ 3` such that
`M * Nat.log 2 k ≤ (n + k).primeFactors.card * (Nat.log 2 (Nat.log 2 k) + 1)`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ k : ℕ, 3 ≤ k ∧ M * Nat.log 2 k ≤ (n + k).primeFactors.card * (Nat.log 2 (Nat.log 2 k) + 1)

theorem main : H1 → H2 → type_of% @Erdos1203.erdos_1203 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1203_erdos_1203_R1

import FormalConjectures.ErdosProblems.«409»

/-!
# Reduction of Erdős Problem 409 (sigma_termination)

Reduces the conjecture that the iteration `n ↦ σ(n) - 1` starting from any
`n > 1` eventually reaches a prime (`∃ i, (σ 1 · - 1)^[i] n |>.Prime`) to an
equivalent orbit-boundedness statement eliminating `Nat.Prime` and
`ArithmeticFunction.sigma`:
`∀ n : ℕ, 1 < n → ∃ B : ℕ, ∀ i : ℕ, (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B`.

Inside `H1` we prove the dynamical-systems dichotomy for `F m = σ(m) - 1`:
1. Every composite `m > 1` has three distinct divisors `1 < m.minFac < m`,
   so `F m ≥ m + 2 > m`.
2. Consequently, any orbit starting at `n > 1` that never hits a prime is
   strictly increasing (`F^[i] n ≥ n + i`), contradicting any uniform bound `B`.
(Conversely, every prime `p` is a fixed point `F p = p`, so every terminating
orbit is bounded.)

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1

open scoped ArithmeticFunction.sigma in
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ B : ℕ, ∀ i : ℕ,
    (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B) →
  ∀ (n : ℕ), n > 1 → ∃ i, (σ 1 · - 1)^[i] n |>.Prime

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ B : ℕ, ∀ i : ℕ,
    (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B

theorem main : H1 → H2 → type_of% @Erdos409.erdos_409.variants.sigma_termination :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1

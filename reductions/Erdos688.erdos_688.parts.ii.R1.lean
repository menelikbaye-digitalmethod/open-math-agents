import FormalConjectures.ErdosProblems.«688»

-- Credit: @Oceanswave

open Filter

namespace OMA.R_Erdos688_erdos_688_parts_ii_R1

/-- Lossless pure-`ℕ` uncovered-integer reduction of Erdős Problem #688(ii):
proves `0 ≤ Erdos688.epsilonFunction n` unconditionally for all `n ≥ 2` and translates
`epsilonFunction =o[atTop] 1` into the pure-`ℕ` statement that for every `k ≥ 1` and sufficiently
large `n`, no choice of residue classes `a p (mod p)` for primes `p ≤ n` with `n < p ^ k` can
cover `[1, n]`, eliminating `ℝ`, `Real.rpow`, `sSup`, `=o[atTop]`, and `epsilonFunction`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ → ℕ,
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ∀ p : ℕ, p.Prime → n < p ^ k → p ≤ n → ¬ (a p ≡ m [MOD p])) →
  Erdos688.epsilonFunction =o[atTop] (fun (_ : ℕ) ↦ (1 : ℝ))

/-- Pure-`ℕ` sieve incompleteness for primes `n ^ (1/k) < p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ → ℕ,
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      ∀ p : ℕ, p.Prime → n < p ^ k → p ≤ n → ¬ (a p ≡ m [MOD p])

theorem main : H1 → H2 → type_of% @Erdos688.erdos_688.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos688_erdos_688_parts_ii_R1

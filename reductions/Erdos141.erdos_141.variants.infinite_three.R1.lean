import FormalConjectures.ErdosProblems.«141»

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R1

/--
Reduces Erdős Problem 141 (`infinite_three`) to proving that for every `N`, there exist a prime
`p ≥ N` (`p > 3`) and a positive multiple `6 * k` of `6` such that `p`, `p + 6 * k`, and
`p + 12 * k` are consecutive primes (no primes lie strictly between `p` and `p + 6 * k` or
strictly between `p + 6 * k` and `p + 12 * k`).
-/
def H1 : Prop :=
  (∀ N : ℕ, ∃ p k : ℕ, N ≤ p ∧ 3 < p ∧ 0 < k ∧
    Nat.Prime p ∧ Nat.Prime (p + 6 * k) ∧ Nat.Prime (p + 12 * k) ∧
    (∀ m : ℕ, p < m → m < p + 6 * k → ¬ Nat.Prime m) ∧
    (∀ m : ℕ, p + 6 * k < m → m < p + 12 * k → ¬ Nat.Prime m)) →
  (Erdos141.consecutivePrimeArithmeticProgressions 3).Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ p k : ℕ, N ≤ p ∧ 3 < p ∧ 0 < k ∧
    Nat.Prime p ∧ Nat.Prime (p + 6 * k) ∧ Nat.Prime (p + 12 * k) ∧
    (∀ m : ℕ, p < m → m < p + 6 * k → ¬ Nat.Prime m) ∧
    (∀ m : ℕ, p + 6 * k < m → m < p + 12 * k → ¬ Nat.Prime m)

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141.variants.infinite_three :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R1

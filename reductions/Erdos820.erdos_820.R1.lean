import FormalConjectures.ErdosProblems.«820»

namespace OMA.R_Erdos820_erdos_820_R1

/-- Proving `Erdos820.H n = 3 ↔ Nat.Coprime (2 ^ n - 1) (3 ^ n - 1)` for `n ≥ 1` and checking
that primes `p = 2, 3` never divide both `2 ^ n - 1` and `3 ^ n - 1` eliminates `Erdos820.H`,
`sInf`, `Nat.Coprime`, and `Set.Infinite`, reducing Erdős Problem 820 to unbounded `n ≥ 1`
avoiding simultaneous prime congruences `2 ^ n ≡ 1 (mod p)` and `3 ^ n ≡ 1 (mod p)` (`p ≥ 5`). -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → 2 ^ n % p ≠ 1 ∨ 3 ^ n % p ≠ 1) →
  {n : ℕ | Erdos820.H n = 3}.Infinite

/-- For every `N`, there exists `n ≥ max N 1` such that no prime `p ≥ 5` divides both
`2 ^ n - 1` and `3 ^ n - 1` (i.e., `2 ^ n % p ≠ 1` or `3 ^ n % p ≠ 1`). -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → 2 ^ n % p ≠ 1 ∨ 3 ^ n % p ≠ 1

theorem main : H1 → H2 → type_of% @Erdos820.erdos_820 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos820_erdos_820_R1

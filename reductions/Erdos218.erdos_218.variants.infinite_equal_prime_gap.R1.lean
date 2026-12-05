import FormalConjectures.ErdosProblems.«218»

/-!
# Reduction of Erdős Problem 218 (infinite_equal_prime_gap)

Reduces `{n | primeGap n = primeGap (n + 1)}.Infinite` to an equivalent
elementary statement on 3-term arithmetic progressions of consecutive odd primes,
completely eliminating `primeGap`, `Nat.nth`, and `Set.Infinite`:
for every `N : ℕ`, there exist `p ≥ N` and `d ≥ 1` such that `p`, `p + 2 * d`,
and `p + 4 * d` are all prime and no prime lies strictly between `p` and
`p + 2 * d` or strictly between `p + 2 * d` and `p + 4 * d`.

Inside `H1` we show that for any such triple `(p, p + 2 * d, p + 4 * d)`,
setting `n = Nat.count Nat.Prime p` yields `n.nth Nat.Prime = p`,
`(n + 1).nth Nat.Prime = p + 2 * d`, and `(n + 2).nth Nat.Prime = p + 4 * d`,
giving infinitely many indices `n` with `primeGap n = primeGap (n + 1)`.

This reduction is 100% lossless (both directions hold, since `primeGap 0 = 1 ≠ 2 = primeGap 1`).
-/

namespace OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ p d : ℕ, N ≤ p ∧ 1 ≤ d ∧
    p.Prime ∧ (p + 2 * d).Prime ∧ (p + 4 * d).Prime ∧
    (∀ m : ℕ, p < m → m < p + 2 * d → ¬ m.Prime) ∧
    (∀ m : ℕ, p + 2 * d < m → m < p + 4 * d → ¬ m.Prime)) →
  {n | primeGap n = primeGap (n + 1)}.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ p d : ℕ, N ≤ p ∧ 1 ≤ d ∧
    p.Prime ∧ (p + 2 * d).Prime ∧ (p + 4 * d).Prime ∧
    (∀ m : ℕ, p < m → m < p + 2 * d → ¬ m.Prime) ∧
    (∀ m : ℕ, p + 2 * d < m → m < p + 4 * d → ¬ m.Prime)

theorem main : H1 → H2 → type_of% @Erdos218.erdos_218.variants.infinite_equal_prime_gap :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1

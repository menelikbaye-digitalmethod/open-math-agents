import OMAStatements.S_wp_are_there_infinitely_many_cousin_primes

-- Reduction wp-are-there-infinitely-many-cousin-primes.R1 of wp-are-there-infinitely-many-cousin-primes
-- Credit: @Oceanswave

/-!
# Mod-6 Wheel and Eratosthenes √-Sieve Reduction for Cousin Primes

Applies two arithmetic reductions to `wp-are-there-infinitely-many-cousin-primes`
(`{p : ℕ | p.Prime ∧ (p + 4).Prime}.Infinite`):
1. Restricts to the unique admissible residue class modulo `6` for cousin primes above `3`,
   parameterizing pairs as `(6 * k + 1, 6 * k + 5)` with `k ≥ 1`, which automatically eliminates
   all divisibility by `2` and `3`.
2. Replaces `Set.Infinite` and `Nat.Prime` by the bounded Eratosthenes √-sieve condition that
   for every `N : ℕ` there exists `k ≥ max N 1` such that no prime `q` with `5 ≤ q` and
   `q ^ 2 ≤ 6 * k + 5` divides either `6 * k + 1` or `6 * k + 5`.
-/

open OMA.S_wp_are_there_infinitely_many_cousin_primes (IsCousinPrime)

namespace OMA.R_wp_are_there_infinitely_many_cousin_primes_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ k : ℕ, max N 1 ≤ k ∧
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ^ 2 ≤ 6 * k + 5 →
      ¬ q ∣ (6 * k + 1) ∧ ¬ q ∣ (6 * k + 5)) →
  {p : ℕ | IsCousinPrime p}.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, max N 1 ≤ k ∧
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ^ 2 ≤ 6 * k + 5 →
      ¬ q ∣ (6 * k + 1) ∧ ¬ q ∣ (6 * k + 5)

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_cousin_primes.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_are_there_infinitely_many_cousin_primes_R1

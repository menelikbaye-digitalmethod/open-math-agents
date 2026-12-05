import OMAStatements.S_wp_are_there_infinitely_many_prime_quadruplets

-- Reduction wp-are-there-infinitely-many-prime-quadruplets.R1 of step wp-are-there-infinitely-many-prime-quadruplets
-- Credit: @Oceanswave

/-!
# Mod-30 Wheel and Eratosthenes Square-Root Sieve Reduction for Prime Quadruplets

Reduces the infinitude of prime quadruplets `(p, p + 2, p + 6, p + 8)` to a pure trial-division
sieve condition on the unique admissible mod-30 residue class `p = 30 * k + 11`:
1. Every element of the constellation `(30 * k + 11, 30 * k + 13, 30 * k + 17, 30 * k + 19)` is
   unconditionally coprime to `2`, `3`, and `5`, and at least `11`.
2. By `Nat.minFac_sq_le_self`, primality of all four entries follows once no prime `q` with
   `7 ≤ q` and `q ^ 2 ≤ 30 * k + 19` divides any of the four entries.
3. Replaces `Set.Infinite` with unboundedness in `k : ℕ`, eliminating `Nat.Prime` on the quadruplet.
-/

namespace OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ 30 * k + 19 →
      ¬ q ∣ (30 * k + 11) ∧ ¬ q ∣ (30 * k + 13) ∧ ¬ q ∣ (30 * k + 17) ∧ ¬ q ∣ (30 * k + 19)) →
  (Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime})

def H2 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ 30 * k + 19 →
      ¬ q ∣ (30 * k + 11) ∧ ¬ q ∣ (30 * k + 13) ∧ ¬ q ∣ (30 * k + 17) ∧ ¬ q ∣ (30 * k + 19)

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_prime_quadruplets.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1

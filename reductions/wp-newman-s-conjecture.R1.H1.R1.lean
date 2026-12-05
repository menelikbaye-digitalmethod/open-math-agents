import OMAReductions.R_wp_newman_s_conjecture_R1

/-!
# Reduction wp-newman-s-conjecture.R1.H1.R1: primes vs higher prime powers

The parent asks that every residue class modulo a prime power is attained
by the partition function. That family splits into the prime moduli
(H1) and the proper prime-power moduli `p^k` with `k ≥ 2` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_wp_newman_s_conjecture_R1_H1_R1

/-- Every residue modulo a prime is a value of the partition function. -/
def H1 : Prop :=
  ∀ M : ℕ, M.Prime → ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

/-- Every residue modulo a proper prime power `p^k` with `k ≥ 2` is a value of
    the partition function. -/
def H2 : Prop :=
  ∀ M : ℕ, IsPrimePow M → ¬ M.Prime →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1.H1 := by
  intro hprime hpow M hM r hr
  by_cases hp : M.Prime
  · exact hprime M hp r hr
  · exact hpow M hM hp r hr

end OMA.R_wp_newman_s_conjecture_R1_H1_R1

import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H1.R1:
odd primes vs higher odd prime powers

The parent bounds `g n` for every odd prime power `n` below `2^m`. That family
splits into the primes themselves (H1) and the proper prime powers `p^k` with
`k ≥ 2` (H2).
-/

-- Credit: @josephabickel

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1

/-- Odd primes below `2^m`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    n.Prime → g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Higher odd prime powers `p^k` (`k ≥ 2`) below `2^m`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    IsPrimePow n → ¬ n.Prime → g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2.H1 := by
  intro hprime hpow
  filter_upwards [hprime, hpow] with m hm1 hm2
  intro n hn hnp hpp
  by_cases hp : n.Prime
  · exact hm1 n hn hnp hp
  · exact hm2 n hn hnp hpp hp

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H1_R1

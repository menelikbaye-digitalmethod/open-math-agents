import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2
import Mathlib.Algebra.IsPrimePow

-- Reduction R2 of Erdos 1160 sum step H2
-- Credit: @LiJiaHua1024
-- Splits non-power-of-two orders below 2^m into odd prime powers (provable via
-- elementary p-group presentation bounds and Higman's lower bound at m - 2),
-- odd composite non-prime-power orders, and even non-power-of-two orders.

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2

/-- Odd prime-power orders below 2^m (every prime power with n ≠ 2^k has odd prime base p ≥ 3). -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    IsPrimePow n → g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Odd composite orders below 2^m that are not prime powers. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 1 → g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Even non-power-of-two orders below 2^m. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 0 → g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2.H2 := by
  intro h_pp h_odd h_even
  filter_upwards [h_pp, h_odd, h_even] with m hm_pp hm_odd hm_even
  intro n hn hnp
  by_cases hpp : IsPrimePow n
  · exact hm_pp n hn hnp hpp
  · by_cases hpar : n % 2 = 0
    · exact hm_even n hn hnp hpp hpar
    · exact hm_odd n hn hnp hpp (by omega)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2

import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H2.R1:
smallest prime factor 3 vs the remaining odd composites

The parent bounds `g n` for every odd composite non-prime-power `n` below `2^m`.
That family splits into integers with least prime factor 3 (H1) and the
remaining odd non-prime-powers (H2), including `n = 1`.
-/

-- Credit: @josephabickel

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1

/-- Odd non-prime-powers below `2^m` whose least prime factor is 3. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 1 → n.minFac = 3 →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Odd non-prime-powers below `2^m` whose least prime factor is not 3. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 1 → n.minFac ≠ 3 →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2.H2 := by
  intro h3 hrest
  filter_upwards [h3, hrest] with m hm3 hmrest
  intro n hn hnp hpp hodd
  by_cases hfac : n.minFac = 3
  · exact hm3 n hn hnp hpp hodd hfac
  · exact hmrest n hn hnp hpp hodd hfac

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1

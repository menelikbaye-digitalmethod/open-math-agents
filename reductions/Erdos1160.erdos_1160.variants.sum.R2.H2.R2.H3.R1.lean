import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2

/-!
# Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R1:
even orders ≡ 2 (mod 4) vs orders divisible by 4

The parent bounds `g n` for every even non-power-of-two (and non-prime-power)
order below `2^m`. That family splits into integers with exactly one factor of
2, i.e. `n ≡ 2 (mod 4)` (H1), and integers divisible by 4 (H2).
-/

-- Credit: @josephabickel

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1

/-- Even non-prime-powers below `2^m` with `n ≡ 2 (mod 4)`. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 0 → n % 4 = 2 →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Even non-prime-powers below `2^m` that are divisible by 4. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
    ¬ IsPrimePow n → n % 2 = 0 → n % 4 = 0 →
      g n ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2.H3 := by
  intro h2 h4
  filter_upwards [h2, h4] with m hm2 hm4
  intro n hn hnp hpp heven
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h
  · exact hm4 n hn hnp hpp heven h
  · exact hm2 n hn hnp hpp heven h

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1

import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1

-- Reduction HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1 of step HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1
-- Credit: @Oceanswave

/-!
# Subtraction-Free Odd-Prime Geometric-Sum Normalization (`HyperperfectNumber`)

Normalizes the power-shift branch of
`OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1.H1` by writing every odd prime
`p ≥ 3` as `2 * r + 3`, unfolding `B ≤ max p e` to `B ≤ 2 * r + 3 ∨ B ≤ e`, and replacing the
truncated subtraction `p ^ (e + 1) - (p - 1)` by the exact identity
`(2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + 1`.
-/

namespace OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

def H1 : Prop :=
  (∀ B : ℕ,
    (∃ t : ℕ, B ≤ t ∧ (6 * t + 5).Prime ∧ (12 * t + 13).Prime) ∨
    (∃ r e : ℕ, 1 ≤ e ∧ (B ≤ 2 * r + 3 ∨ B ≤ e) ∧ (2 * r + 3).Prime ∧
      ((2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + 1).Prime)) →
  (∀ B : ℕ,
    (∃ t : ℕ, B ≤ t ∧ (6 * t + 5).Prime ∧ (12 * t + 13).Prime) ∨
    (∃ p e : ℕ, 3 ≤ p ∧ 1 ≤ e ∧ B ≤ max p e ∧
      p.Prime ∧ (p ^ (e + 1) - (p - 1)).Prime))

def H2 : Prop :=
  ∀ B : ℕ,
    (∃ t : ℕ, B ≤ t ∧ (6 * t + 5).Prime ∧ (12 * t + 13).Prime) ∨
    (∃ r e : ℕ, 1 ≤ e ∧ (B ≤ 2 * r + 3 ∨ B ≤ e) ∧ (2 * r + 3).Prime ∧
      ((2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + 1).Prime)

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

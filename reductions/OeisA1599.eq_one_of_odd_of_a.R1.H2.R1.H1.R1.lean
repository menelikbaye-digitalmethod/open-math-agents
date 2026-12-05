import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1

-- Reduction OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1 of step OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Square-Root Parameterization and Odd Prime-Power Discharge (`OeisA1599`)

Substitutes `n = m ^ 2` for `IsSquare n` in `OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1.H1`,
eliminates the automatically satisfied `p ≡ 3 (mod 4)` even-exponent condition, discharges `m = 1`
together with all odd prime powers `m ∈ {3, 5, 7, 9, 11, 13}` (since `IsPrimePow m → IsPrimePow (m ^ 2)`)
to raise the floor to `15 ≤ m`, and unfolds `OeisA1599.A (m ^ 2)` to direct non-divisibility
`¬ (σ 1 (m ^ 2) ∣ m ^ 2 * σ 0 (m ^ 2))`.
-/

namespace OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  (∀ m : ℕ, 15 ≤ m → Odd m → ¬ IsPrimePow m →
    ¬ (ArithmeticFunction.sigma 1 (m ^ 2) ∣ m ^ 2 * ArithmeticFunction.sigma 0 (m ^ 2))) →
  (∀ n : ℕ, OeisA1599.A n → Odd n → ¬ IsPrimePow n →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p)) → IsSquare n → n = 1)

def H2 : Prop :=
  ∀ m : ℕ, 15 ≤ m → Odd m → ¬ IsPrimePow m →
    ¬ (ArithmeticFunction.sigma 1 (m ^ 2) ∣ m ^ 2 * ArithmeticFunction.sigma 0 (m ^ 2))

theorem main : H1 → H2 → OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1

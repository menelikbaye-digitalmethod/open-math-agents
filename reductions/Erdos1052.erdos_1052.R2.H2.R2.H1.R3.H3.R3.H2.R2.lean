import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3
import Mathlib

/-!
# The 2-adic budget of the balance equation as an extra premise

Reduces `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H2` to:

1. `H1`: the 2-adic budget of the balance equation: with `b = 2 ^ a * c`, `c` odd, `a ≥ 1` and
   primes `p ∈ S` not dividing `b`, `u * ∏ (1 + p) = 2 b * ∏ p` forces
   `v₂(u) + ∑ v₂(1 + p) = a + 1` (take 2-adic valuations; `c` and `∏ p` are odd).
2. `H2`: the step itself with this 2-adic budget identity available as an additional premise,
   right after the balance equation.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R2

/-- The 2-adic budget of the balance equation `u * ∏ (1 + p) = 2 b * ∏ p`, `b = 2 ^ a * c`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 1 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2
      + ∑ p ∈ S, (1 + p).factorization 2 = a + 1

/-- The step with the 2-adic budget identity as an additional premise. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      4 ∣ a →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) < 2 * a →
        2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        (∃ d ∈ Finset.range a, d ∣ a ∧ Odd (a / d) ∧ p ∣ 2 ^ d + 1) →
        p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.H2 := by
  intro h1 h2 c hp1 hp2
  obtain ⟨B, hB⟩ := h2 c hp1 hp2
  refine ⟨B, fun a S => ?_⟩
  intro b u hq0 hq1 hq2 hq3 hq4
  exact hB a S hq0 hq1 hq2 hq3 hq4 (h1 c a S hp1 (by omega) hq3 hq4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R2

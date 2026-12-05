import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1
import Mathlib

/-!
# The 2-adic budget of the balance equation as an extra premise

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R1.H3` to:

1. `H1`: the 2-adic budget of the balance equation: with `b = 2 ^ a * c`, `c` odd, `a ≥ 1` and
   primes `p ∈ S` not dividing `b`, `u * ∏ (1 + p) = 2 b * ∏ p` forces
   `v₂(u) + ∑ v₂(1 + p) = a + 1` (take 2-adic valuations; `c` and `∏ p` are odd).
2. `H2`: the step itself with this 2-adic budget identity available as an additional premise,
   right after the balance equation.

`main` proves the premise from `H1` and applies `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R3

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
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      ∀ p ∈ S, (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H3 := by
  intro h1 h2 c hp1 hp2
  obtain ⟨L, hB⟩ := h2 c hp1 hp2
  refine ⟨L, fun a S => ?_⟩
  intro b u hq0 hq1 hq2 hq3 hq4
  exact hB a S hq0 hq1 hq2 hq3 hq4 (h1 c a S hp1 (by omega) hq3 hq4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R3

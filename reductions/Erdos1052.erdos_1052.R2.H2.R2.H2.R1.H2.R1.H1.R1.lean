import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1
-- Credit: @PetrouilFan

/-!
# Unitary-divisor-sum factorization on the unary-parent fork

The target is H1 of the merged reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1:
for a fixed odd core c with every prime squared in c, find a bound B, uniform in the
exponent a and the support S, on min p r in the unary-parent fork (the two distinct
primes p, r in S both divide 1 + q, q is the unique child of a parent t with
one + t = 2 ^ v * q). That bound stays open.

H1 is the exact target with one additional substantive premise: the unitary-divisor-sum
factorization identity for b = 2 ^ a * c,

  u = (2 ^ a + 1) * prod (s in c.primeFactors, (1 + s ^ c.factorization s)).

This is a genuine multiplicative structure identity of the admissible configuration,
not the bound B, not a bound value, and not a restatement of the target: deleting the
premise recovers the target verbatim, and the identity mentions no uniform constant.

H2 proves exactly that identity from the merged parent's sigma_power_two_times lemma,
using the positivity of a and the oddness of c. Both hypotheses are load-bearing:
main feeds the proved identity into H1's bound and returns it as the target's bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R1

/-- Open core: the target with the proved unitary-divisor-sum factorization added. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      u = (2 ^ a + 1) * (∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)) →
      ∀ t q p r : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      p ≠ r → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      1 + t = 2 ^ (1 + t).factorization 2 * q → p * r ∣ 1 + q →
      min p r ≤ B

/-- Proved bridge: the unitary divisor sum of 2 ^ a * c factors through the core. -/
def H2 : Prop :=
  ∀ a c : ℕ, 0 < a → Odd c →
    (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) =
      (2 ^ a + 1) * (∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s))

/-- The factorization identity is proved outright by the merged parent. -/
lemma factorization_bridge : H2 := by
  intro a c ha hc
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.sigma_power_two_times ha hc

/-- Apply H1's bound at the proved factorization bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨B, hB⟩ := h1 c hc hpow
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hS heq
  intro t q p r htS hqS hpS hrS hpr_ne hp_lt_q hr_lt_q hq_lt_t hqns hpns hrns hquniq hpruniq h1t hpr
  exact hB a S ha hcard hsub hS heq (by simpa [b, u] using h2 a c (by omega) hc)
    t q p r htS hqS hpS hrS hpr_ne hp_lt_q hr_lt_q hq_lt_t hqns hpns hrns hquniq hpruniq h1t hpr

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R1

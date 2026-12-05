import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

/-!
# Exact 2-Adic Valuation Conservation, Odd-Part Budget, and Mod-4 Shift Parity (`R2`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1` by isolating three unconditional structural laws of the unitary-perfect
balance identity and equipping the target bound with all three:
1. `H1`: Exact 2-adic valuation sum `a + 1 = ∑_c v_2(1 + q^e) + ∑_S v_2(1 + p)`.
2. `H2`: Exact odd-part balance divisibility `(2 ^ a + 1) * ∏_S ordCompl[2] (1 + q) ∣ c * ∏_S q`.
3. `H3`: Mod-4 classification of 2-adic shift valuations `v_2(1 + p)` for odd primes `p`.
4. `H4`: Target bound `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1` refined with all three global and local invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2

open scoped Classical
open Finset

/-- Exact 2-adic valuation conservation identity from the unitary-perfect balance equation. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    a + 1 = (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2)

/-- Exact odd-part divisibility budget separating `(2 ^ a + 1)` and shift odd parts from `2 ^ (a + 1)`. -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q)

/-- Exact mod-4 classification of 2-adic shift valuations `v_2(1 + p)` for odd primes `p`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    1 ≤ (1 + p).factorization 2 ∧
      (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
      (p % 4 = 1 → (1 + p).factorization 2 = 1)

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1` equipped with exact 2-adic conservation, odd-part divisibility budget, and mod-4 shift parity. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a + 1 = (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ p ∈ S, (1 + p).factorization 2) →
      (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q) →
      (∀ p ∈ S, 1 ≤ (1 + p).factorization 2 ∧
        (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
        (p % 4 = 1 → (1 + p).factorization 2 = 1)) →
      Odd a → 2^a.primeFactors.card ≤ c.primeFactorsList.length+1 →
      a.factorization 3 ≤ c.primeFactorsList.length+4 →
      (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
        (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2)) →
      (2^a+1).primeFactorsList.countP (fun q=>decide (q%24=1)) ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal =>
    hK a S ha hS4 hSsub hpS hbal
      (h1 c a S hc ha hpS hbal)
      (h2 c a S hc ha hbal)
      (fun p hp => h3 p (hpS p hp).1 (Finset.mem_Icc.mp (hSsub hp)).1)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2

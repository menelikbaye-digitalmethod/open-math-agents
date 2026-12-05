import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4
import Mathlib

/-!
# Core 2-adic valuation invariance, exceptional-jump budget, and modular lower bounds

In any balanced completion (2^a * c, S) with Odd c and 5 <= a, u.factorization 2 depends
only on c. Every exceptional internal jump q in J satisfies 6 <= (1 + q).factorization 2
(and >= 7 whenever d (d q) != 3), sharpening the 2-adic budget to J.card + 4 * E.card + S.card
+ u.factorization 2 <= a + 1. Moreover, every q in J satisfies q % 3 = 1, q % 31 != 0,
d q % 31 != 0, and 6079 <= q.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R1

open Finset
open scoped BigOperators

/-- Core-only 2-adic valuation of u, sharpened exceptional-jump budget, and modular and size
invariants on exceptional internal jumps J. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let d := fun q : ℕ => ordCompl[2] (1 + q)
    let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
    let J := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    u.factorization 2 = (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 ∧
    J.card + 4 * E.card + S.card + u.factorization 2 ≤ a + 1 ∧
    (∀ q ∈ J, q % 3 = 1 ∧ q % 31 ≠ 0 ∧ d q % 31 ≠ 0 ∧ 6079 ≤ q ∧
      6 ≤ (1 + q).factorization 2 ∧ (d (d q) ≠ 3 → 7 ≤ (1 + q).factorization 2))

/-- Uniform exceptional internal-jump bound enriched with core-only 2-adic valuation, sharpened
exceptional-jump budget, and modular and size invariants on J. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      let J := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      u.factorization 2 = (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 →
      J.card + 4 * E.card + S.card + u.factorization 2 ≤ a + 1 →
      (∀ q ∈ J, q % 3 = 1 ∧ q % 31 ≠ 0 ∧ d q % 31 ≠ 0 ∧ 6079 ≤ q ∧
        6 ≤ (1 + q).factorization 2 ∧ (d (d q) ≠ 3 → 7 ≤ (1 + q).factorization 2)) →
      J.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u d E ha hcard hsub hS hbal hcons hbud
  obtain ⟨hu2, hjbud, hinv⟩ := h1 c a S hc ha hsub hS hbal
  exact hK a S ha hcard hsub hS hbal hcons hbud hu2 hjbud hinv

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4_H2_R1

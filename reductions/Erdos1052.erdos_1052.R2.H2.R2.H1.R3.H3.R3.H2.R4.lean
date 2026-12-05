import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3
import Mathlib

/-!
# Mod-8 rigidity, small-seed exclusion, and squarefree source structure (imprimitive divisor)

Reduction of `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H2` (`4 ∣ a`, `p * r ∣ 2^a + 1`, imprimitive divisor).

- `H1`: factors `u` and establishes the exact 2-adic budget and mod-4 count bound
  `S.card + (S.filter (· % 4 = 3)).card ≤ a + 1`.
- `H2`: proves small-prime seed exclusion `¬ 3 ∣ 2 ^ a + 1` and `¬ 5 ∣ 2 ^ a + 1` together with
  the mod-8 congruences `p % 8 = 1` and `r % 8 = 1` whenever `4 ∣ a` and `p * r ∣ 2 ^ a + 1`.
- `H3`: proves squarefree seed occurrence (`¬ p ^ 2 ∣ 2 ^ a + 1`, `¬ r ^ 2 ∣ 2 ^ a + 1`),
  core-shift disjointness (`¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)` and similarly
  for `r`), and the uniform mod-3 count bound `(S.filter (· % 3 = 2)).card ≤ c.factorization 3 + 1`.
- `H4`: reduces the target to the structurally enriched regime with all derived invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4

open scoped BigOperators

def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
    u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
    u = (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧
    (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ q ∈ S, (1 + q).factorization 2) = a + 1 ∧
    S.card + (S.filter (fun q => q % 4 = 3)).card ≤ a + 1

def H2 : Prop :=
  ∀ a p r : ℕ, 5 ≤ a → 4 ∣ a → p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 →
    ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 ∧ p % 8 = 1 ∧ r % 8 = 1

def H3 : Prop :=
  ∀ c a p r : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
    u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
    p ∈ S → r ∈ S → p * r ∣ 2 ^ a + 1 →
    ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ ¬ r ^ 2 ∣ 2 ^ a + 1 ∧
    ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧
    ¬ r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧
    (S.filter (fun s => s % 3 = 2)).card ≤ c.factorization 3 + 1

def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      4 ∣ a → ¬ 3 ∣ 2 ^ a + 1 → ¬ 5 ∣ 2 ^ a + 1 →
      S.card + (S.filter (fun q => q % 4 = 3)).card ≤ a + 1 →
      (S.filter (fun s => s % 3 = 2)).card ≤ c.factorization 3 + 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
        p % 8 = 1 → r % 8 = 1 → ¬ p ^ 2 ∣ 2 ^ a + 1 → ¬ r ^ 2 ∣ 2 ^ a + 1 →
        ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) →
        ¬ r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) < 2 * a →
        2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        (∃ d ∈ Finset.range a, d ∣ a ∧ Odd (a / d) ∧ p ∣ 2 ^ d + 1) →
        p ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.H2 := by
  intro h1 h2 h3 h4 c hc_odd hc_pow
  obtain ⟨B, hB⟩ := h4 c hc_odd hc_pow
  refine ⟨B, ?_⟩
  intro a S
  dsimp only
  intro ha hScard hSsub hS hbal h4a p r hpS hrS hlt hpr hnp hnr hordlt hp2v hr2v hdex
  have h1' := h1 c a S hc_odd ha hS hbal
  have h2' := h2 a p r ha h4a (hS p hpS).1 (hS r hrS).1 hpr
  have h3' := h3 c a p r S hc_odd ha hS hbal hpS hrS hpr
  exact hB a S ha hScard hSsub hS hbal h4a h2'.1 h2'.2.1 h1'.2.2 h3'.2.2.2.2
    p r hpS hrS hlt hpr h2'.2.2.1 h2'.2.2.2 h3'.1 h3'.2.1 h3'.2.2.1 h3'.2.2.2.1
    hnp hnr hordlt hp2v hr2v hdex

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2

/-!
# Support-closure and sole-path halving for large shift prime pairs

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H1` by separating two structural facts
from the remaining boundedness step:
1. `H1`: any prime pair `p * r ∣ 1 + q` exceeding `max 2 c` lies entirely inside the support
   `S` and satisfies `2 * (p * r) ∣ 1 + q`.
2. `H2`: every sole-child path `t →* q` remains in `S` and strictly halves at any non-trivial step.
3. `H3`: boundedness of `min p r` under these enriched support-closure and halving hypotheses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1

open scoped BigOperators

/-- Large prime pairs dividing a support shift belong to `S` and satisfy `2 * (p * r) ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
        p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q

/-- Sole-child paths stay in `S`, decrease monotonically, and halve at any nontrivial step. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, ∀ q : ℕ, Relation.ReflTransGen sole t q →
        q ∈ S ∧ q ≤ t ∧ (t = q ∨ 2 * q ≤ 1 + t)

/-- Bounding support-closed shift pairs along halved sole-child paths. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        q ≤ t → (t = q ∨ 2 * q ≤ 1 + t) →
        ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → 2 * (p * r) ∣ 1 + q → min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 c hc hcore
  obtain ⟨B₀, hB₀⟩ := h3 c hc hcore
  refine ⟨max B₀ (max 2 c), ?_⟩
  intro a S b u ha hcard hsub hS hbal edge sole t ht htseed q hq hpath p r hp hr hdiv
  by_cases hle : min p r ≤ max 2 c
  · exact le_trans hle (le_max_right _ _)
  · have hgt : max 2 c < min p r := lt_of_not_ge hle
    obtain ⟨hpS, hrS, h2pr⟩ := h1 c hc hcore a S ha hcard hsub hS hbal q hq p r hp hr hdiv hgt
    obtain ⟨_, hqt, hhalf⟩ := h2 c hc hcore a S ha hcard hsub hS t ht q hpath
    exact le_trans (hB₀ a S ha hcard hsub hS hbal t ht htseed q hq hpath hqt hhalf p r hp hr hpS hrS h2pr)
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1

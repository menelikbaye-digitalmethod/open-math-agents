import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2

/-!
# Exponential decay across the first fork and odd-part shift divisibility

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H2` by combining:
1. `H1`: geometric decay across the pre-fork `sole` segment, six-fold drop at the fork `f → h`,
   and geometric decay along the post-fork `largest` segment yield `6 * 2 ^ (k₁ + k₂) * (q - 1) ≤ t - 1`.
2. `H2`: any odd prime pair `p * r ∣ 1 + q` divides `ordCompl[2] (1 + q)` with `2 * (min p r) ^ 2 ≤ 1 + q`.
3. `H3`: bounding `min p r` under combined exponential decay and odd-part divisibility.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2

open scoped BigOperators

/-- Combined pre-fork and post-fork exponential decay with six-fold fork contraction. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, ∀ f h q : ℕ,
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        ∃ k₁ k₂ : ℕ, 6 * 2 ^ (k₁ + k₂) * (q - 1) ≤ t - 1

/-- Odd prime pairs dividing `1 + q` divide `ordCompl[2] (1 + q)` and satisfy
`2 * (min p r) ^ 2 ≤ 1 + q`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → 3 ≤ min p r →
        p * r ∣ ordCompl[2] (1 + q) ∧ 2 * (min p r) ^ 2 ≤ 1 + q

/-- Post-fork pair bound under exponential fork decay and odd-part divisibility. -/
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
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        (∃ k₁ k₂ : ℕ, 6 * 2 ^ (k₁ + k₂) * (q - 1) ≤ t - 1) →
        ∀ p r : ℕ, p.Prime → r.Prime → 3 ≤ min p r →
          p * r ∣ ordCompl[2] (1 + q) → 2 * (min p r) ^ 2 ≤ 1 + q → min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 c hc hcore
  obtain ⟨B₀, hB₀⟩ := h3 c hc hcore
  refine ⟨max B₀ 2, ?_⟩
  intro a S b u ha hcard hsub hS hbal edge sole largest t ht htseed f h q hq htf hfh hfork hhq p r hp hr hdiv
  by_cases hle : min p r ≤ 2
  · exact le_trans hle (le_max_right _ _)
  · have h3m : 3 ≤ min p r := by omega
    have hdec := h1 c hc hcore a S ha hcard hsub hS t ht f h q htf hfh hfork hhq
    obtain ⟨hoc, hsq⟩ := h2 c hc hcore a S ha hcard hsub hS q hq p r hp hr hdiv h3m
    exact le_trans
      (hB₀ a S ha hcard hsub hS hbal t ht htseed f h q hq htf hfh hfork hhq hdec p r hp hr h3m hoc hsq)
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2

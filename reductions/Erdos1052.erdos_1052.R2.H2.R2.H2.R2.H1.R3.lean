import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2

/-!
# Terminal-fork vs repeated-square dichotomy and seed bound on sole-child paths

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H1` by splitting large prime pairs into
distinct support children (forcing `q` to have no outgoing sole-child edge) versus repeated
squares `2 * p ^ 2 ∣ 1 + q`, combined with the seed bound `3 ≤ q ≤ t ≤ 2 ^ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3

open scoped BigOperators

/-- A large shift prime pair `p * r ∣ 1 + q` either makes `q` a terminal fork (two distinct
support children, hence no outgoing `sole` edge) or gives a repeated square `2 * p ^ 2 ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
        (p ≠ r ∧ edge q p ∧ edge q r ∧ ∀ y, ¬ sole q y) ∨
        (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q)

/-- Every vertex `q` reached by a sole-child path from a seed divisor `t ∣ 2 ^ a + 1`
satisfies `3 ≤ q ≤ t ≤ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        3 ≤ q ∧ q ≤ t ∧ t ≤ 2 ^ a + 1

/-- Bounding large prime pairs at terminal forks or repeated-square shifts bounded by `2 ^ a + 1`. -/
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
        3 ≤ q → q ≤ t → t ≤ 2 ^ a + 1 →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q →
          ((p ≠ r ∧ edge q p ∧ edge q r ∧ ∀ y, ¬ sole q y) ∨
            (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q)) →
          min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 c hc hcore
  obtain ⟨B₀, hB₀⟩ := h3 c hc hcore
  refine ⟨max B₀ (max 2 c), ?_⟩
  intro a S b u ha hcard hsub hS hbal edge sole t ht htseed q hq hpath p r hp hr hdiv
  by_cases hle : min p r ≤ max 2 c
  · exact le_trans hle (le_max_right _ _)
  · have hgt : max 2 c < min p r := lt_of_not_ge hle
    have hsplit := h1 c hc hcore a S ha hcard hsub hS hbal q hq p r hp hr hdiv hgt
    obtain ⟨hq3, hqt, hta⟩ := h2 c hc hcore a S ha hcard hsub hS t ht htseed q hq hpath
    exact le_trans (hB₀ a S ha hcard hsub hS hbal t ht htseed q hq hpath hq3 hqt hta p r hp hr hdiv hsplit)
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3

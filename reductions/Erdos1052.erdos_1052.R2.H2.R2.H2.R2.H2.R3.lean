import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2

/-!
# Post-fork containment and fork-versus-square dichotomy

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H2` by establishing:
1. `H1`: post-fork containment `5 ≤ h`, `q ≤ h < f ≤ 2 ^ a + 1`, and `6 * q ≤ 2 ^ a + 2`.
2. `H2`: any large prime pair `p * r ∣ 1 + q` either produces two distinct support edges from `q`
   or a repeated square `2 * p ^ 2 ∣ 1 + q`.
3. `H3`: bounding `min p r` on post-fork endpoints under these containment and dichotomy properties.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3

open scoped BigOperators

/-- Every post-fork endpoint satisfies `5 ≤ h`, `q ≤ h < f ≤ 2 ^ a + 1`, and `6 * q ≤ 2 ^ a + 2`. -/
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
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        5 ≤ h ∧ q ≤ h ∧ h < f ∧ f ≤ 2 ^ a + 1 ∧ 6 * q ≤ 2 ^ a + 2

/-- Any large prime pair dividing `1 + q` splits into either two distinct support edges or a
repeated square `2 * p ^ 2 ∣ 1 + q`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
        (p ≠ r ∧ edge q p ∧ edge q r) ∨ (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q)

/-- Post-fork pair bound given seed-containment inequalities and the distinct-edge vs square split. -/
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
        5 ≤ h → q ≤ h → h < f → f ≤ 2 ^ a + 1 → 6 * q ≤ 2 ^ a + 2 →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q →
          ((p ≠ r ∧ edge q p ∧ edge q r) ∨ (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q)) →
          min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 c hc hcore
  obtain ⟨B₀, hB₀⟩ := h3 c hc hcore
  refine ⟨max B₀ (max 2 c), ?_⟩
  intro a S b u ha hcard hsub hS hbal edge sole largest t ht htseed f h q hq htf hfh hfork hhq p r hp hr hdiv
  by_cases hle : min p r ≤ max 2 c
  · exact le_trans hle (le_max_right _ _)
  · have hgt : max 2 c < min p r := lt_of_not_ge hle
    obtain ⟨hh5, hqh, hhf, hfa, h6q⟩ :=
      h1 c hc hcore a S ha hcard hsub hS t ht htseed f h q hq htf hfh hfork hhq
    have hsplit := h2 c hc hcore a S ha hcard hsub hS hbal q hq p r hp hr hdiv hgt
    exact le_trans
      (hB₀ a S ha hcard hsub hS hbal t ht htseed f h q hq htf hfh hfork hhq hh5 hqh hhf hfa h6q p r hp hr hdiv hsplit)
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3

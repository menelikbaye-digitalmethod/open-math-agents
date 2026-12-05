import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2

/-!
# Odd-part divisibility and geometric decay along sole-child paths

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H1` by extracting:
1. `H1`: any odd prime pair `p * r ∣ 1 + q` divides `ordCompl[2] (1 + q)` and satisfies
   `2 * (min p r) ^ 2 ≤ 1 + q`.
2. `H2`: any sole-child path `t →* q` exhibits geometric decay `2 ^ k * (q - 1) ≤ t - 1`
   with depth `k ≤ Nat.log 2 t`.
3. `H3`: bounding `min p r` for odd prime pairs dividing `ordCompl[2] (1 + q)` at geometrically
   decayed sole-path depth.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2

open scoped BigOperators

/-- Odd prime pairs dividing `1 + q` divide its odd part `ordCompl[2] (1 + q)` and satisfy
the quadratic bound `2 * (min p r) ^ 2 ≤ 1 + q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → 3 ≤ min p r →
        p * r ∣ ordCompl[2] (1 + q) ∧ 2 * (min p r) ^ 2 ≤ 1 + q

/-- Every sole-child path `t →* q` has a depth `k ≤ Nat.log 2 t` satisfying
`2 ^ k * (q - 1) ≤ t - 1`. -/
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
        ∃ k : ℕ, k ≤ Nat.log 2 t ∧ 2 ^ k * (q - 1) ≤ t - 1

/-- Bounding odd prime pairs dividing `ordCompl[2] (1 + q)` along geometrically decaying
sole-child paths. -/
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
        (∃ k : ℕ, k ≤ Nat.log 2 t ∧ 2 ^ k * (q - 1) ≤ t - 1) →
        ∀ p r : ℕ, p.Prime → r.Prime → 3 ≤ min p r →
          p * r ∣ ordCompl[2] (1 + q) → 2 * (min p r) ^ 2 ≤ 1 + q → min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 c hc hcore
  obtain ⟨B₀, hB₀⟩ := h3 c hc hcore
  refine ⟨max B₀ 2, ?_⟩
  intro a S b u ha hcard hsub hS hbal edge sole t ht htseed q hq hpath p r hp hr hdiv
  by_cases hle : min p r ≤ 2
  · exact le_trans hle (le_max_right _ _)
  · have h3m : 3 ≤ min p r := by omega
    obtain ⟨hoc, hsq⟩ := h1 c hc hcore a S ha hcard hsub hS q hq p r hp hr hdiv h3m
    have hdec := h2 c hc hcore a S ha hcard hsub hS t ht q hpath
    exact le_trans (hB₀ a S ha hcard hsub hS hbal t ht htseed q hq hpath hdec p r hp hr h3m hoc hsq)
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R2

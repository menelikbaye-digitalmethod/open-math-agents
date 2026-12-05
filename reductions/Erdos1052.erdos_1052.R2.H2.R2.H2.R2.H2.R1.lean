import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2

/-!
# Fork six-fold drop and support-closure for post-fork largest-child paths

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H2` by isolating:
1. `H1`: at a fork `f → h` with sibling `z ≠ h`, `2 * z * h ∣ 1 + f` and hence `6 * h ≤ 1 + f`.
2. `H2`: support-closure of large prime pairs `p * r ∣ 1 + q` together with `q ≤ h` and `f ≤ t`.
3. `H3`: bounding `min p r` along post-fork paths with the six-fold fork drop and support-closure.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1

open scoped BigOperators

/-- A genuine fork `f → h` with a smaller support sibling `z < h` enforces `2 * z * h ∣ 1 + f`
and the six-fold drop `6 * h ≤ 1 + f`. -/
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
      ∀ t ∈ S, ∀ f h : ℕ,
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) →
        f ∈ S ∧ h ∈ S ∧ ∃ z ∈ S, 3 ≤ z ∧ z < h ∧ 2 * z * h ∣ 1 + f ∧ 6 * h ≤ 1 + f

/-- Support-closure of large prime pairs on post-fork endpoints together with path monotonicity. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
      ∀ t ∈ S, ∀ f h q : ℕ, q ∈ S →
        Relation.ReflTransGen sole t f → largest f h → Relation.ReflTransGen largest h q →
        ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q ∧ q ≤ h ∧ f ≤ t

/-- Post-fork pair bound with six-fold fork drop `6 * h ≤ 1 + f` and support-closed factors. -/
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
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, f ∈ S → h ∈ S → q ∈ S →
        Relation.ReflTransGen sole t f → largest f h →
        (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
        6 * h ≤ 1 + f → q ≤ h → f ≤ t →
        ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → 2 * (p * r) ∣ 1 + q → min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 c hc hcore
  obtain ⟨B₀, hB₀⟩ := h3 c hc hcore
  refine ⟨max B₀ (max 2 c), ?_⟩
  intro a S b u ha hcard hsub hS hbal edge sole largest t ht htseed f h q hq htf hfh hfork hhq p r hp hr hdiv
  by_cases hle : min p r ≤ max 2 c
  · exact le_trans hle (le_max_right _ _)
  · have hgt : max 2 c < min p r := lt_of_not_ge hle
    obtain ⟨hfS, hhS, _, _, _, _, _, h6⟩ := h1 c hc hcore a S ha hcard hsub hS t ht f h htf hfh hfork
    obtain ⟨hpS, hrS, h2pr, hqh, hft⟩ :=
      h2 c hc hcore a S ha hcard hsub hS hbal t ht f h q hq htf hfh hhq p r hp hr hdiv hgt
    exact le_trans
      (hB₀ a S ha hcard hsub hS hbal t ht htseed f h q hfS hhS hq htf hfh hfork hhq h6 hqh hft p r hp hr hpS hrS h2pr)
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1

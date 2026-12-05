import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos1160.erdos_1160.variants.sum.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @scott-cmd11

/-!
Eliminates the set difference `X \ C` via Lagrange's theorem on `lowerCentralSeries 2`, splitting
the remaining groups of order `2 ^ m` into two clean regimes:
1. `H1`: 2-groups of nilpotency class at least 4 (`¬ (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.center G`).
2. `H2`: 2-groups of nilpotency class 3 (`(⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.center G`)
   whose third lower-central subgroup has order `2 ^ k` with `2 ≤ k ≤ m` and `m < 100000000 * (k + 5) ^ 2 + 10000000`.
-/

open CategoryTheory Filter

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

private lemma card_lowerCentralSeries_two_eq_pow_two {m : ℕ} (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ m) (hgt : 2 < Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ^ k := by
  have hdvd : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) ∣ 2 ^ m := by
    rw [← hG]
    exact Subgroup.card_subgroup_dvd_card ((⊤ : Subgroup G).lowerCentralSeries 2)
  obtain ⟨k, hkm, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 1 := by omega
    have hpow : 2 ^ k ≤ 2 := by
      interval_cases k <;> decide
    omega
  exact ⟨k, hk2, hkm, hk⟩

/-- 2-groups of nilpotency class at least 4 (`γ₂(G) ≰ Z(G)`). -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  let X₁ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} |
    Nat.card G = 2 ^ m ∧ ¬ ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G ∧
    2 < Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)}
  (32 * X₁.ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

/-- 2-groups of nilpotency class 3 (`γ₂(G) ≤ Z(G)`) with `|γ₂(G)| = 2 ^ k` above the `C` threshold. -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop,
  let X₂ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} |
    Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ Subgroup.center G ∧
    ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G ∧
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧ m < 100000000 * (k + 5) ^ 2 + 10000000 ∧
      Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ^ k}
  (32 * X₂.ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with m h₁ h₂
  let C : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    ⋃ k ∈ (Finset.range (m + 1)).filter (fun k => 1 ≤ k ∧ 100000000 * (k + 5) ^ 2 + 10000000 ≤ m),
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧
        Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ^ k ∧
        ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G}
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ m ∧
    ¬ commutator G ≤ Subgroup.center G ∧ 2 < Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)}
  let X₁ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} |
    Nat.card G = 2 ^ m ∧ ¬ ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G ∧
    2 < Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)}
  let X₂ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} |
    Nat.card G = 2 ^ m ∧ ¬ commutator G ≤ Subgroup.center G ∧
    ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G ∧
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧ m < 100000000 * (k + 5) ^ 2 + 10000000 ∧
      Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ^ k}
  have hX₁ : X₁.Finite :=
    (OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1.finite_order_classes (2 ^ m)).subset
      (by rintro _ ⟨G, ⟨hG, _, _⟩, rfl⟩; exact ⟨G, hG, rfl⟩)
  have hX₂ : X₂.Finite :=
    (OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1.finite_order_classes (2 ^ m)).subset
      (by rintro _ ⟨G, ⟨hG, _, _, _⟩, rfl⟩; exact ⟨G, hG, rfl⟩)
  have hsub : X \ C ⊆ X₁ ∪ X₂ := by
    rintro z ⟨⟨G, ⟨hG, hcomm, hgt⟩, rfl⟩, hnotC⟩
    by_cases hcent : ((⊤ : Subgroup G).lowerCentralSeries 2) ≤ Subgroup.center G
    · right
      obtain ⟨k, hk2, hkm, hkcard⟩ := card_lowerCentralSeries_two_eq_pow_two G hG hgt
      have hbig : m < 100000000 * (k + 5) ^ 2 + 10000000 := by
        by_contra hle
        push_neg at hle
        apply hnotC
        refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨?_, ⟨G, ⟨hG, hkcard, hcent⟩, rfl⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hle⟩
      exact ⟨G, ⟨hG, hcomm, hcent, k, hk2, hkm, hbig, hkcard⟩, rfl⟩
    · left
      exact ⟨G, ⟨hG, hcent, hgt⟩, rfl⟩
  have hbound : (X \ C).ncard ≤ X₁.ncard + X₂.ncard :=
    (Set.ncard_le_ncard hsub (hX₁.union hX₂)).trans (Set.ncard_union_le ..)
  change (32 * X₁.ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3) at h₁
  change (32 * X₂.ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3) at h₂
  change (16 * (X \ C).ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)
  by_cases h : 16 * (X \ C).ncard ≤ 32 * X₁.ncard
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 27)).trans h₁
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 16 * (X \ C).ncard ≤ 32 * X₂.ncard) 27)).trans h₂

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

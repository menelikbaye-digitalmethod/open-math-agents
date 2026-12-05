import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1

open Filter

/-- At density above 2^(-t), a single block of quasipolynomial length
in the reciprocal density forces a progression. -/
def H1 : Prop :=
  ∀ k : ℕ, k.Prime → 3 ≤ k → ∃ C : ℕ, ∀ᶠ t : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ (t ^ C)) →
      2 ^ (t ^ C) < A.card * 2 ^ t → ¬ (A : Set ℕ).IsAPOfLengthFree k

/-- Translate a densest block of an exact partition into the first block. -/
def H2 : Prop :=
  ∀ k M B : ℕ, 0 < M → 0 < B → ∀ S : Finset ℕ,
    S ⊆ Finset.Icc 1 (B * M) → (S : Set ℕ).IsAPOfLengthFree k →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 M ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      S.card ≤ B * A.card

/-- The local block exponent fits inside the ambient exponent. -/
def H3 : Prop :=
  ∀ C : ℕ, ∀ᶠ j : ℕ in atTop, (3 * j) ^ C ≤ 2 ^ j

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2.H1 := by
  intro hlocal hblock hgrowth k hk hk3
  obtain ⟨C, hC⟩ := hlocal k hk hk3
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  filter_upwards [eventually_ge_atTop T, hgrowth C] with j hj hfit
  intro S hS hfree
  let e := (3 * j) ^ C
  let B := 2 ^ (2 ^ j - e)
  have hlen : B * 2 ^ e = 2 ^ (2 ^ j) := by
    dsimp [B]
    rw [← pow_add, Nat.sub_add_cancel hfit]
  obtain ⟨A, hA, hf, hc⟩ := hblock k (2 ^ e) B (by positivity)
    (by dsimp [B]; positivity) S (hlen.symm ▸ hS) hfree
  have ha : A.card * 2 ^ (3 * j) ≤ 2 ^ e :=
    le_of_not_gt fun h => hT (3 * j) (by omega) A hA h hf
  calc
    S.card * (2 ^ j) ^ 3 = S.card * 2 ^ (3 * j) := by rw [← pow_mul, Nat.mul_comm j 3]
    _ ≤ (B * A.card) * _ := Nat.mul_le_mul_right _ hc
    _ = B * (A.card * _) := Nat.mul_assoc _ _ _
    _ ≤ B * 2 ^ e := Nat.mul_le_mul_left _ ha
    _ = _ := hlen

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1

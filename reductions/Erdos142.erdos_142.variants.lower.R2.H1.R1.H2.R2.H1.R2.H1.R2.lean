import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2
import Mathlib

/-!
# Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R2

Decomposes the small-sumset integer-model extraction subgoal H1 of
Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2 by unconditionally
eliminating the cubic-sparse regime A.card ^ 3 <= N via the global 1-dimensional
linear embedding, proving the strict quadratic density bound N < A.card ^ 2 from
injectivity of the 3-progression parameterization into A x A, and splitting the
remaining N < A.card ^ 3 regime into Freiman bounded-doubling (H1) and
super-constant doubling (H2).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2

open Finset Erdos142

theorem ap3_card_le_sq (N : ℕ) (A : Finset ℕ) :
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤
      A.card ^ 2 := by
  have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + p.2)) := by
    rintro ⟨a1, t1⟩ ⟨a2, t2⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact Prod.ext rfl (Nat.add_left_cancel h2)
  have hsub :
      (((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).image
        (fun p => (p.1, p.1 + p.2))) ⊆ A ×ˢ A := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp1, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp1).1, hp2⟩
  calc ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card
      = (((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).image
          (fun p => (p.1, p.1 + p.2))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (A ×ˢ A).card := Finset.card_le_card hsub
    _ = A.card ^ 2 := by rw [Finset.card_product, sq]

theorem linear_model_of_cubic_sparse {N K : ℕ} {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hcubic : A.card ^ 3 ≤ N) (h1K : 1 ≤ K) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        K * N * B.card ^ 3 := by
  refine ⟨A, Subset.rfl, hA_ne, 1, fun x _ => (x : ℤ), ∅, ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    have h0 : (x : ℤ) = (y : ℤ) := congrFun hxy ⟨0, Nat.zero_lt_one⟩
    exact Int.ofNat.inj h0
  · intro a t _ _ _ _ hnot
    exfalso
    apply hnot
    intro _
    push_cast
    ring
  · have himg : (A.image (fun x : ℕ => ∑ _i : Fin 1, (x : ℤ) ^ 2)).card ≤ A.card :=
      Finset.card_image_le
    calc A.card ^ 3 * ((A.image (fun x : ℕ => ∑ _i : Fin 1, (x : ℤ) ^ 2)).card) ^ 2 *
          (A.card + (∅ : Finset (ℕ × ℕ)).card)
        = A.card ^ 3 * ((A.image (fun x : ℕ => ∑ _i : Fin 1, (x : ℤ) ^ 2)).card) ^ 2 * A.card := by
            rw [Finset.card_empty, add_zero]
      _ ≤ A.card ^ 3 * A.card ^ 2 * A.card :=
            Nat.mul_le_mul_right A.card (Nat.mul_le_mul_left (A.card ^ 3) (Nat.pow_le_pow_left himg 2))
      _ = A.card ^ 3 * A.card ^ 3 := by ring
      _ ≤ N * A.card ^ 3 := Nat.mul_le_mul_right (A.card ^ 3) hcubic
      _ = 1 * N * A.card ^ 3 := by ring
      _ ≤ K * N * A.card ^ 3 :=
            Nat.mul_le_mul_right (A.card ^ 3) (Nat.mul_le_mul_right N h1K)

def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    N < A.card ^ 2 →
    N < A.card ^ 3 →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤ 4 * A.card →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        K * N * B.card ^ 3

def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    N < A.card ^ 2 →
    N < A.card ^ 3 →
    4 * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        K * N * B.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max 1 (max K1 K2), fun N A hN hA hfree hflat hr hd => ?_⟩
  have hN_sq : N < A.card ^ 2 := lt_of_lt_of_le hr (ap3_card_le_sq N A)
  have hA_ne : A.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hz : A.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hN_sq
    norm_num at hN_sq
  by_cases hcubic : A.card ^ 3 ≤ N
  · exact linear_model_of_cubic_sparse hA_ne hcubic (le_max_left 1 (max K1 K2))
  · have hcubic_lt : N < A.card ^ 3 := lt_of_not_ge hcubic
    by_cases hdoub : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤ 4 * A.card
    · obtain ⟨B, hBA, hB, d, φ, E, hinj, hbad, hcost⟩ :=
        h1 N A hN hA hfree hflat hr hd hN_sq hcubic_lt hdoub
      have hK1 : K1 ≤ max 1 (max K1 K2) :=
        (le_max_left K1 K2).trans (le_max_right 1 (max K1 K2))
      exact ⟨B, hBA, hB, d, φ, E, hinj, hbad,
        hcost.trans (Nat.mul_le_mul_right (B.card ^ 3) (Nat.mul_le_mul_right N hK1))⟩
    · obtain ⟨B, hBA, hB, d, φ, E, hinj, hbad, hcost⟩ :=
        h2 N A hN hA hfree hflat hr hd hN_sq hcubic_lt (lt_of_not_ge hdoub)
      have hK2 : K2 ≤ max 1 (max K1 K2) :=
        (le_max_right K1 K2).trans (le_max_right 1 (max K1 K2))
      exact ⟨B, hBA, hB, d, φ, E, hinj, hbad,
        hcost.trans (Nat.mul_le_mul_right (B.card ^ 3) (Nat.mul_le_mul_right N hK2))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2

import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1

-- Reduction Erdos396.erdos_396.R2.H2.R5.H2.R1.H1.R2 of step Erdos396.erdos_396.R2.H2.R5.H2.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2

open Finset
open scoped Classical

/-- Blocks hit by primes above the squared cutoff, with one extra error allowance. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ a : ℕ,
    ∃ s T : ℕ, a ≤ s ∧ B ≤ 2 ^ s ∧ (2 ^ s) ^ (4 * s + 1) ≤ T ∧
      let products := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ (2 ^ s) ^ 2 < p ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
      (products.image (fun x => x / M)).card + (k + 2) * (T / B) + T / (2 ^ s) < T

/-- Uniform sparsity of carry-free products in the intermediate prime range. -/
def H2 : Prop :=
  ∀ M B : ℕ, 2 ≤ B → ∃ a : ℕ, ∀ s T : ℕ, a ≤ s →
    (2 ^ s) ^ (4 * s + 1) ≤ T →
    ((range (M * T)).filter fun x => ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
      p ≤ (2 ^ s) ^ 2 ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j).card ≤ T / B

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1.H1 := by
  classical
  intro hlarge hmid k
  obtain ⟨B, hB, hk, h⟩ := hlarge k
  refine ⟨B, hB, hk, fun M hM hsm a => ?_⟩
  obtain ⟨b, hb⟩ := hmid M B hB
  obtain ⟨s, T, hs, hQ, hT, hcount⟩ := h M hM hsm (max a b)
  refine ⟨s, T, by omega, hQ, hT, ?_⟩
  let mid := (range (M * T)).filter fun x => ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
    p ≤ (2 ^ s) ^ 2 ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let hits := fun L : ℕ => (range (M * T)).filter fun x =>
    M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ L < p ∧
      x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let block := fun x : ℕ => x / M
  have hsub : (hits (2 ^ s)).image block ⊆
      (hits ((2 ^ s) ^ 2)).image block ∪ mid.image block := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨hr, hend, p, q, hp, hcut, heq, hd⟩ := mem_filter.mp hx
    by_cases hsmall : p ≤ (2 ^ s) ^ 2
    · exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr
        ⟨hr, p, q, hp, hcut, hsmall, heq, hd⟩, rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr
        ⟨hr, hend, p, q, hp, by omega, heq, hd⟩, rfl⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hm : mid.card ≤ T / B := hb s T (by omega) hT
  have hi : (mid.image block).card ≤ mid.card := card_image_le
  change ((hits ((2 ^ s) ^ 2)).image block).card + (k + 2) * (T / B) + T / (2 ^ s) < T at hcount
  change ((hits (2 ^ s)).image block).card + (k + 1) * (T / B) + T / (2 ^ s) < T
  rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at hcount
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2

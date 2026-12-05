import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R1

open Finset
open scoped Classical

/-- Count products before projection. In the middle prime range the lower
half digit restriction persists for many digits at the minimum scale. -/
def H1 : Prop :=
  ∀ k M : ℕ, ∃ a : ℕ, ∀ s T : ℕ, a ≤ s → (2 ^ s) ^ (4 * s + 1) ≤ T →
    let middle := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧ p ≤ (2 ^ s) ^ 2 ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
    middle.card ≤ T / (2 ^ s)

/-- Count occupied blocks from the remaining primes, allowing two cutoff
errors so the middle range can be restored after projection. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ a : ℕ,
    ∃ s T : ℕ, a ≤ s ∧ B ≤ 2 ^ s ∧ (2 ^ s) ^ (4 * s + 1) ≤ T ∧
      let upper := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ (2 ^ s) ^ 2 < p ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
      (upper.image (fun x => x / M)).card + (k + 1) * (T / B) + 2 * (T / (2 ^ s)) < T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1.H1 := by
  classical
  intro hm hu k
  obtain ⟨B, hB, hk, h⟩ := hu k
  refine ⟨B, hB, hk, fun M hM hprime a => ?_⟩
  obtain ⟨b, hb⟩ := hm k M
  obtain ⟨s, T, hs, hQ, hT, hupper⟩ := h M hM hprime (max a b)
  refine ⟨s, T, by omega, hQ, hT, ?_⟩
  let mid := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧ p ≤ (2 ^ s) ^ 2 ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let hi := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ (2 ^ s) ^ 2 < p ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let allHits := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  let block := fun x : ℕ => x / M
  have hmid : mid.card ≤ T / (2 ^ s) := hb s T (by omega) hT
  change (hi.image block).card + (k + 1) * (T / B) + 2 * (T / (2 ^ s)) < T at hupper
  change (allHits.image block).card + (k + 1) * (T / B) + T / (2 ^ s) < T
  have hsub : allHits.image block ⊆ mid.image block ∪ hi.image block := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨hr, hend, p, q, hp, hcut, he, hd⟩ := mem_filter.mp hx
    by_cases hsq : p ≤ (2 ^ s) ^ 2
    · exact mem_union_left _ (mem_image.mpr ⟨x,
        mem_filter.mpr ⟨hr, hend, p, q, hp, hcut, hsq, he, hd⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨x,
        mem_filter.mpr ⟨hr, hend, p, q, hp, by omega, he, hd⟩, rfl⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have him : (mid.image block).card ≤ mid.card := card_image_le
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R1

import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R2

/-! Split the prime-product sieve by cofactor length. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R2_H2_R1

open Finset
open scoped Classical

/-- Count individual products in the many-digit range, before grouping by block. -/
def H1 : Prop :=
  ∀ M B : ℕ, 0 < B → ∃ S : ℕ, ∀ s ≥ S, ∃ N : ℕ, ∀ T ≥ N,
    ((range (M * T)).filter fun x => ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
      p ^ s ≤ M * T ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q / p ^ j % p) < p).card ≤ T / B

/-- Short cofactor expansions leave a positive proportion of blocks uncovered,
uniformly in the smooth modulus. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ S : ℕ,
    ∃ s ≥ S, B ≤ 2 ^ s ∧ ∀ N : ℕ, ∃ T ≥ N,
      let short := (range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
          M * T < p ^ s ∧ x = p * q ∧ ∀ j < s, 2 * (q / p ^ j % p) < p
      (short.image (fun x => x / M)).card + (k + 4) * (T / B) < T

/-- Absorb the square-root boundary and exponential tail into two spare shares. -/
def H3 : Prop :=
  ∀ k M B : ℕ, 0 < B → ∃ S : ℕ, ∀ s ≥ S, ∃ N : ℕ, ∀ T ≥ N,
    (k + 1) * (Nat.sqrt (M * T) + 1) +
      2 * 2 ^ (4 * s + 1) * 2 ^ s * T / 3 ^ (4 * s + 1) ≤ 2 * (T / B)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R2.H2 := by
  classical
  intro long short tail k
  obtain ⟨B, hB, hk, h⟩ := short k
  refine ⟨B, hB, hk, fun M hM hp s₀ => ?_⟩
  obtain ⟨A, ha⟩ := long M B (by omega)
  obtain ⟨C, hc⟩ := tail k M B (by omega)
  obtain ⟨s, hs, hb, ht⟩ := h M hM hp (max s₀ (max A C))
  obtain ⟨U, hu⟩ := ha s (by omega)
  obtain ⟨V, hv⟩ := hc s (by omega)
  obtain ⟨T, hT, hshort⟩ := ht (max ((2 ^ s) ^ (4 * s + 1)) (max U V))
  specialize hu T (by omega)
  specialize hv T (by omega)
  refine ⟨s, T, by omega, hb, by omega, ?_⟩
  dsimp only at hshort ⊢
  generalize hL : ((range (M * T)).filter fun x => ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
      p ^ s ≤ M * T ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q / p ^ j % p) < p) = L at hu
  generalize hF : ((range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
          M * T < p ^ s ∧ x = p * q ∧ ∀ j < s, 2 * (q / p ^ j % p) < p) = F at hshort
  generalize hG : ((range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q / p ^ j % p) < p) = G
  let f := fun x : ℕ => x / M
  have sub : G.image f ⊆ F.image f ∪ L.image f := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    rw [← hG] at hx
    obtain ⟨hr, hw, p, q, hprime, hlarge, heq, hd⟩ := mem_filter.mp hx
    by_cases hl : p ^ s ≤ M * T
    · apply mem_union_right
      apply mem_image_of_mem
      rw [← hL]
      exact mem_filter.mpr ⟨hr, p, q, hprime, hlarge, hl, heq, hd⟩
    · apply mem_union_left
      apply mem_image_of_mem
      rw [← hF]
      exact mem_filter.mpr ⟨hr, hw, p, q, hprime, hlarge, by omega, heq, fun j _ => hd j⟩
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have him : (L.image f).card ≤ L.card := card_image_le
  change (F.image f).card + _ < T at hshort
  change (G.image f).card + _ < T
  rw [show T / B + Nat.sqrt (M * T) + 1 = T / B + (Nat.sqrt (M * T) + 1) by omega,
    Nat.mul_add]
  rw [Nat.add_mul] at hshort ⊢
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R2_H2_R1

import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
Cofactor carry lifting, Legendre floor-jump, and residue-to-divisibility bridge for Wave-2 [41].R3.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

open Finset

def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → p ^ j ≤ 2 * ((n / p) % p ^ j) → p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))

def H2 : Prop :=
  ∀ c p j : ℕ, 0 < p → 2 * (c / p ^ j) < (2 * c) / p ^ j → p ^ j ≤ 2 * (c % p ^ j)

def H3 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧
          2 * (((M * (t + 1) - 1) / p) / p ^ j) < (2 * ((M * (t + 1) - 1) / p)) / p ^ j

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hBk, hM⟩ := h4 k
  refine ⟨B, hBk, fun M hkM hMs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hMs
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hmod => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hdvd := h3 (M * (t + 1) - 1) p i (by omega) (by omega) hmod
  obtain ⟨j, hj1, hjump⟩ := hgood t ht p hp hBp i hi hdvd
  exact ⟨j + 1, by omega, h1 (M * (t + 1) - 1) p j hp.pos (h2 ((M * (t + 1) - 1) / p) p j hp.pos hjump)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

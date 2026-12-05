import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
Cofactor smoothness criterion and explicit scale domination for Erdos396 [39].R2.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i

def H2 : Prop :=
  ∀ n p i : ℕ, i ≤ n → p ∣ n - i → p ≤ 2 * ((n - i) / p) → p ^ 2 ≤ 2 * n

def H3 : Prop :=
  ∀ k D M B T : ℕ, 0 < D → 8 * D * (k + 1) ≤ B →
    64 * D ^ 2 * (k + 1) ^ 2 * M ≤ T → 8 * D * (k + 1) < T →
    D * (2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T

def H4 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 8 * D * (k + 1) ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, 64 * D ^ 2 * (k + 1) ^ 2 * M ≤ T ∧ 8 * D * (k + 1) < T ∧
      T ≤ D * ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          p ∣ M * (t + 1) - 1 - i → p ≤ 2 * ((M * (t + 1) - 1 - i) / p))).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 k
  obtain ⟨D, hD, hB⟩ := h4 k
  let B := max 2 (8 * D * (k + 1))
  have hB8 : 8 * D * (k + 1) ≤ B := le_max_right _ _
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB2k : 2 * k ≤ B := by
    have : 2 * k ≤ 8 * D * (k + 1) := by nlinarith
    exact this.trans hB8
  refine ⟨B, hB2, hB2k, fun M hkM hMs => ?_⟩
  obtain ⟨T, hT1, hT2, hTcard⟩ := hB B hB8 M hkM hMs
  have hsub : ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i → p ≤ 2 * ((M * (t + 1) - 1 - i) / p))) ⊆
    ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))) := by
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, fun p hp hBp i hi hmod => ?_⟩
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hdvd := h1 (M * (t + 1) - 1) p i (by omega) (by omega) hmod
    exact h2 (M * (t + 1) - 1) p i (by omega) hdvd (ht.2 p hp hBp i hi hdvd)
  have hcard_le := Finset.card_le_card hsub
  have hdom := h3 k D M B T hD hB8 hT1 hT2
  have hlt : D * (2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
      D * ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card :=
    lt_of_lt_of_le hdom (hTcard.trans (Nat.mul_le_mul_left D hcard_le))
  exact ⟨T, Nat.lt_of_mul_lt_mul_left hlt⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

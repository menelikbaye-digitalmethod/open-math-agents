import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
Square-smoothness upper-bound elimination via Nat.sqrt and Finset complement for Erdos396 [39].R3.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n p : ℕ, p ≤ Nat.sqrt (2 * n) → p ^ 2 ≤ 2 * n

def H2 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i

def H3 : Prop :=
  ∀ T C : ℕ, ∀ E : Finset ℕ, E ⊆ Finset.range T → E.card + C < T →
    C < (Finset.range T \ E).card

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + 2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i → p ≤ Nat.sqrt (2 * (M * (t + 1) - 1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hB2k, hM⟩ := h4 k
  refine ⟨B, hB2, hB2k, fun M hkM hMs => ?_⟩
  obtain ⟨T, E, hE, hEcard, hgood⟩ := hM M hkM hMs
  have hsub : (Finset.range T \ E) ⊆ (Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) := by
    intro t ht
    obtain ⟨htR, htE⟩ := Finset.mem_sdiff.mp ht
    refine Finset.mem_filter.mpr ⟨htR, fun p hp hBp i hi hmod => ?_⟩
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hdvd := h2 (M * (t + 1) - 1) p i (by omega) (by omega) hmod
    exact h1 (M * (t + 1) - 1) p (hgood t (Finset.mem_range.mp htR) htE p hp hBp i hi hdvd)
  have hlt := h3 T (2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) E hE hEcard
  exact ⟨T, lt_of_lt_of_le hlt (Finset.card_le_card hsub)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3

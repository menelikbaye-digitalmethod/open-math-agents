import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1

/-! Shifting to the factor preserves the carry count above twice the
    offset. A single factor below that cutoff has a first carry. -/

open Finset

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3

def H1 : Prop :=
  ∀ n i p : ℕ, p.Prime → i < n → i < p → p ∣ n - i →
    (2*i < p → ((Icc 1 (Nat.log p (2 * (n - i)))).filter fun j => p ^ j ≤ 2 * ((n - i) % p ^ j)).card = ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (p ≤ 2*i → ¬ p^2 ∣ n - i → padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (2*i < p → padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * (n - i)))).filter fun j => p ^ j ≤ 2 * ((n - i) % p ^ j)).card) ∧
      (p ≤ 2*i → p^2 ∣ n - i → padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1.H2 := by
  intro hTransfer hConstruct K
  obtain ⟨k, hK, n, hkn, hSmall, hLarge⟩ := hConstruct K
  refine ⟨k, hK, n, hkn, hSmall, ?_⟩
  intro p hp hkp i hi hdiv
  have hLocal := hTransfer n i p hp (hi.trans_lt hkn) (by omega) hdiv
  have hEntry := hLarge p hp hkp i hi hdiv
  by_cases hCut : 2*i < p
  · exact (hEntry.1 hCut).trans (le_of_eq (hLocal.1 hCut))
  · have hpCut : p ≤ 2*i := le_of_not_gt hCut
    by_cases hSquare : p^2 ∣ n - i
    · exact hEntry.2 hpCut hSquare
    · exact hLocal.2 hpCut hSquare

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3

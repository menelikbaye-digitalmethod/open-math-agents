import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4
import Mathlib

/-! # Cofactor Legendre-Jump & Carry-to-Digit Reduction (`R3`) for `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2` -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3
open Finset

def H1 : Prop :=
  ∀ p n i d : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    (((n - i) / p) / p ^ d) % p = (n / p ^ (d + 1)) % p

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ 2 * (q / p ^ j) < (2 * q) / p ^ j) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)

def H3 : Prop :=
  ∀ p q j : ℕ, p.Prime → 2 < p → 1 ≤ j → p ^ j ≤ 2 * (q % p ^ j) →
    ∃ d : ℕ, p < 2 * ((q / p ^ d) % p)

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧
          2 * (((M * (t + 1) - 1 - i) / p) / p ^ j) <
            (2 * ((M * (t + 1) - 1 - i) / p)) / p ^ j

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h4 k
  refine ⟨B, hB2, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hjump⟩ := hM_all M hM hMsmooth
  refine ⟨T, E, hET, hEcard, fun t ht htE p hp hpB i hik hpdvd => ?_⟩
  obtain ⟨j, hj1, hjc⟩ := h2 p ((M * (t + 1) - 1 - i) / p) hp (hjump t ht htE p hp hpB i hik hpdvd)
  obtain ⟨d, hd⟩ := h3 p ((M * (t + 1) - 1 - i) / p) j hp (by omega) hj1 hjc
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  rw [h1 p (M * (t + 1) - 1) i d hp (by omega) (by omega) hpdvd] at hd
  exact Or.inr ⟨d + 1, Nat.succ_pos d, hd⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3

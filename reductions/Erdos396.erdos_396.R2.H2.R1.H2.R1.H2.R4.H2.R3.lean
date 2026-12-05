import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4
import Mathlib

/-! # Cofactor Central-Binomial & Legendre-Jump Reduction (`R3`) for `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2` -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3
open Finset

def H1 : Prop :=
  ∀ p n i j : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i → 1 ≤ j →
    p ^ j ≤ 2 * (((n - i) / p) % p ^ j) → p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))

def H2 : Prop :=
  ∀ p q j : ℕ, p.Prime → 1 ≤ j → 2 * (q / p ^ j) < (2 * q) / p ^ j →
    p ^ j ≤ 2 * (q % p ^ j)

def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → p ∣ q.centralBinom →
    ∃ j : ℕ, 1 ≤ j ∧ 2 * (q / p ^ j) < (2 * q) / p ^ j

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h4 k
  refine ⟨B, hB2, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hcb⟩ := hM_all M hM hMsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hpB i hik hpdvd => ?_⟩
  obtain ⟨j, hj1, hjump⟩ := h3 p ((M * (t + 1) - 1 - i) / p) hp (hcb t ht p hp hpB i hik hpdvd)
  have hcarry := h2 p ((M * (t + 1) - 1 - i) / p) j hp hj1 hjump
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact Or.inr ⟨j + 1, by omega, h1 p (M * (t + 1) - 1) i j hp (by omega) (by omega) hpdvd hj1 hcarry⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3

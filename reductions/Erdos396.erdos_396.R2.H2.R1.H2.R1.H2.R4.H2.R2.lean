import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4
import Mathlib

/-! # Complementary Bad-Set & Cofactor Upper-Half Digit Reduction (`R2`) for `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2` -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2
open Finset

def H1 : Prop :=
  ∀ p n i j : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i → 1 ≤ j →
    p ^ j ≤ 2 * (((n - i) / p) % p ^ j) → p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))

def H2 : Prop :=
  ∀ p q d : ℕ, p.Prime → p ≤ 2 * ((q / p ^ d) % p) →
    p ^ (d + 1) ≤ 2 * (q % p ^ (d + 1))

def H3 : Prop :=
  ∀ (T m : ℕ) (E : Finset ℕ), E ⊆ range T → E.card + m < T →
    m < (range T \ E).card

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ d : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ d) % p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h4 k
  refine ⟨B, hB2, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hdig⟩ := hM_all M hM hMsmooth
  refine ⟨T, range T \ E, sdiff_subset, h3 T _ E hET hEcard, fun t ht p hp hpB i hik hpdvd => ?_⟩
  obtain ⟨htr, htE⟩ := mem_sdiff.mp ht
  obtain ⟨d, hd⟩ := hdig t (mem_range.mp htr) htE p hp hpB i hik hpdvd
  have hcarry_q := h2 p ((M * (t + 1) - 1 - i) / p) d hp hd
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact Or.inr ⟨d + 2, by omega,
    h1 p (M * (t + 1) - 1) i (d + 1) hp (by omega) (by omega) hpdvd (Nat.succ_pos d) hcarry_q⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2

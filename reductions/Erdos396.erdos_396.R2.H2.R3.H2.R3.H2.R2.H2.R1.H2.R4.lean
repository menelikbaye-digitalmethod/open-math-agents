import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1
import Mathlib

/-! # Kummer Central-Binomial Divisibility Reduction (`R4`) for `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2` -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R4
open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → p ∣ n.centralBinom → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
        p ∣ (M * (t + 1) - 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hM_all⟩ := h2 k
  refine ⟨B, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hcb⟩ := hM_all M hM hMsmooth
  exact ⟨T, G, hGT, hcard, fun t ht p hp hpB i hik hcond => h1 p (M * (t + 1) - 1) hp (hcb t ht p hp hpB i hik hcond)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R4

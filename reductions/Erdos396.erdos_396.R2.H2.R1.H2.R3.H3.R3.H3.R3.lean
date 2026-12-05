import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3
import Mathlib

/-! # Legendre Digit-Sum Drop Reduction (`R3`) for `Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H3` -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3
open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum →
    ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)

def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (Nat.digits p (2 * (M * (t + 1) - 1))).sum < 2 * (Nat.digits p (M * (t + 1) - 1)).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H3 := by
  intro h1 h2 _ _ _ _ k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hdrop⟩ := hM_all M hM hMsmooth
  exact ⟨T, G, hGT, hcard, fun t ht p hp hpB i hik hpdvd =>
    h1 p (M * (t + 1) - 1) hp (hdrop t ht p hp hpB i hik hpdvd)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3

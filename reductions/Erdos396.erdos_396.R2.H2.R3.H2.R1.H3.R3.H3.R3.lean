import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3
import Mathlib

/-! # Higher Base-`p` Digit Carry Reduction (`R3`) for `Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H3` -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R3
open Finset

def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → 1 ≤ r → p ≤ 2 * ((n / p ^ r) % p) →
    ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3.H3 := by
  intro h1 h2 _ _ k
  obtain ⟨B, hkB, hM_all⟩ := h2 k
  refine ⟨B, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hdig⟩ := hM_all M hM hMsmooth
  refine ⟨T, E, hET, hEcard, fun t ht htE p hp hpB i hik hpdvd => ?_⟩
  obtain ⟨r, hr1, hrd⟩ := hdig t ht htE p hp hpB i hik hpdvd
  exact h1 p (M * (t + 1) - 1) r hp hr1 hrd

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R3

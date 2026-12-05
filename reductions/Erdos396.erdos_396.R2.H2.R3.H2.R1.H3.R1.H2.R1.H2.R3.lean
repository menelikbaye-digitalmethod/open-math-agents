import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

def H3 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p / p ^ r) % p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB, hM⟩ := h4 k
  refine ⟨B, hB, fun M hMk hMp => ?_⟩
  obtain ⟨T, E, hEsub, hEcard, hEprop⟩ := hM M hMk hMp
  refine ⟨T, E, hEsub, hEcard, ?_⟩
  intro t ht htE p hp hBp i hi hd
  have hge : i ≤ M * (t + 1) - 1 := by
    have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    omega
  have hmod : (M * (t + 1) - 1) % p = i := h3 _ p i (by omega) hge hd
  obtain ⟨r, hr⟩ := hEprop t ht htE p hp hBp i hi hmod
  rw [h2 _ p i hmod]
  exact h1 _ p r hp hr

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

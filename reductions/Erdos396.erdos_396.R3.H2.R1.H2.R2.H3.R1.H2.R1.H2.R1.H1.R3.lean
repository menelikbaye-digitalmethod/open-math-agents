import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

def H3 : Prop :=
  ∀ B k u : ℕ, 1 ≤ k → k + 1 ≤ B → k < B.factorial ^ (k + 1) * (u + 1) - 1

def H4 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, 2 ≤ C ∧ ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ, S ⊆ Finset.range T ∧ T < C * S.card ∧ ∀ u ∈ S, let n := B.factorial ^ (k + 1) * (u + 1) - 1
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, n % p = i → ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨C, hC, hB⟩ := h4 k hk
  refine ⟨C, hC, fun B₀ => ?_⟩
  have hk1 : 1 ≤ k := hk
  obtain ⟨B, hBge, hT⟩ := hB B₀
  refine ⟨B, hBge, fun T₀ => ?_⟩
  obtain ⟨T, hTge, S, hSsub, hScard, hSprop⟩ := hT T₀
  refine ⟨T, hTge, S, hSsub, hScard, fun u hu => ?_⟩
  dsimp only
  intro p hp hBp i hi hd
  have hlt_n : k < B.factorial ^ (k + 1) * (u + 1) - 1 := h3 B k u hk1 (by omega)
  have hmod : (B.factorial ^ (k + 1) * (u + 1) - 1) % p = i := h2 _ p i (by omega) (by omega) hd
  obtain ⟨r, hr⟩ := hSprop u hu p hp hBp i hi hmod
  exact h1 _ p r hp hr

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

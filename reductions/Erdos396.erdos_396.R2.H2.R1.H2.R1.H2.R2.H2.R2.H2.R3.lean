import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
Cofactor quotient normalization and Legendre-jump sieve for Erdos396 [41].R3.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

open Finset

def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

def H2 : Prop :=
  ∀ p c : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (c % p ^ j)) →
    ∃ r : ℕ, p ≤ 2 * ((c / p ^ r) % p)

def H3 : Prop :=
  ∀ c p j : ℕ, 0 < p → 2 * (c / p ^ j) < (2 * c) / p ^ j → p ^ j ≤ 2 * (c % p ^ j)

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧
          2 * (((M * (t + 1) - 1) / p) / p ^ j) < (2 * ((M * (t + 1) - 1) / p)) / p ^ j

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hBk, hM⟩ := h4 k
  refine ⟨B, by omega, by omega, fun M hkM hMs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hMs
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hmod => ?_⟩
  obtain ⟨j, hj1, hjump⟩ := hgood t ht p hp hBp i hi hmod
  have hcarry := h3 ((M * (t + 1) - 1) / p) p j hp.pos hjump
  obtain ⟨r, hr⟩ := h2 p ((M * (t + 1) - 1) / p) hp ⟨j, hj1, hcarry⟩
  right
  refine ⟨r, ?_⟩
  rw [h1 (M * (t + 1) - 1) p i hmod]
  exact hr

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

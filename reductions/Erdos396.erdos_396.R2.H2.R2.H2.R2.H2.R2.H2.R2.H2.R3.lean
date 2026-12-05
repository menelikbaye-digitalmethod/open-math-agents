import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
Good-set duality, residue-to-divisibility bridge, and base-p high-digit sieve for Erdos396 [46].R3.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

open Finset

def H1 : Prop :=
  ∀ T C : ℕ, ∀ G : Finset ℕ, G ⊆ Finset.range T → C < G.card →
    ∃ E : Finset ℕ, E ⊆ Finset.range T ∧ E.card + C < T ∧ ∀ t < T, t ∉ E → t ∈ G

def H2 : Prop :=
  ∀ p c r : ℕ, p.Prime → p ≤ 2 * ((c / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (c % p ^ (r + 1))

def H3 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p / p ^ r) % p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hBk, hM⟩ := h4 k
  refine ⟨B, by omega, by omega, fun M hkM hMs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hMs
  obtain ⟨E, hE, hEcard, hEmem⟩ := h1 T ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) G hG hcard
  refine ⟨T, E, hE, hEcard, fun t ht htE p hp hBp => ?_⟩
  refine ⟨fun hp2k => by omega, fun _ i hi hmod => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hdvd := h3 (M * (t + 1) - 1) p i (by omega) (by omega) hmod
  obtain ⟨r, hr⟩ := hgood t (hEmem t ht htE) p hp hBp i hi hdvd
  exact ⟨r + 1, by omega, h2 p ((M * (t + 1) - 1) / p) r hp hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

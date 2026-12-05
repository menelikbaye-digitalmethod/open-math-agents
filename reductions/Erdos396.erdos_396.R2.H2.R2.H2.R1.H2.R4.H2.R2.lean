import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4
import Mathlib

/-! # Cofactor Digit-Sum Drop & Kummer Carry Reduction (`R2`) for `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2` -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R2
open Finset

def H1 : Prop :=
  ∀ p n i d : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    (((n - i) / p) / p ^ d) % p = (n / p ^ (d + 1)) % p

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → (Nat.digits p (2 * q)).sum < 2 * (Nat.digits p q).sum →
    p ∣ q.centralBinom

def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → 2 < p → p ∣ q.centralBinom →
    ∃ d : ℕ, p < 2 * ((q / p ^ d) % p)

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (Nat.digits p (2 * ((M * (t + 1) - 1 - i) / p))).sum <
          2 * (Nat.digits p ((M * (t + 1) - 1 - i) / p)).sum

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h4 k
  refine ⟨B, hB2, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hdrop⟩ := hM_all M hM hMsmooth
  refine ⟨T, E, hET, hEcard, fun t ht htE p hp hpB i hik hpdvd => ?_⟩
  have hcb := h2 p ((M * (t + 1) - 1 - i) / p) hp (hdrop t ht htE p hp hpB i hik hpdvd)
  obtain ⟨d, hd⟩ := h3 p ((M * (t + 1) - 1 - i) / p) hp (by omega) hcb
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  rw [h1 p (M * (t + 1) - 1) i d hp (by omega) (by omega) hpdvd] at hd
  exact Or.inr ⟨d + 1, Nat.succ_pos d, hd⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R2

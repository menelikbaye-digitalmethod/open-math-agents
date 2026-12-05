import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1
import Mathlib

/-!
# Cofactor Central-Binomial Divisibility Reduction (`R5`) for `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2`

We decouple the higher-digit carry sieve into:
1. (`H1`) Kummer digit extraction: for any prime `p` and `q : ℕ`, `p ∣ q.centralBinom` implies
   `q` has an upper-half base-`p` digit `p ≤ 2 * ((q / p ^ d) % p)`.
2. (`H2`) Cofactor digit lifting: whenever `p.Prime`, `i < p`, `i ≤ n`, and `p ∣ n - i`,
   digit `d` of `(n - i) / p` equals digit `d + 1` of `n`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R5

open Finset

/-- Kummer digit extraction: `p ∣ q.centralBinom` implies `q` has an upper-half base-`p` digit. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → p ∣ q.centralBinom → ∃ d : ℕ, p ≤ 2 * ((q / p ^ d) % p)

/-- Cofactor digit shift: when `p ∣ n - i`, `i < p`, `i ≤ n`, digit `d` of `(n - i) / p`
equals digit `d + 1` of `n`. -/
def H2 : Prop :=
  ∀ p n i d : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    (((n - i) / p) / p ^ d) % p = (n / p ^ (d + 1)) % p

/-- Open core: dense cofactor central-binomial divisibility candidates along smooth progressions. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h3 k
  refine ⟨B, hB2, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hcb⟩ := hM_all M hM hMsmooth
  refine ⟨T, G, hGT, hcard, fun t htG p hp hpB i hik hpdvd => ?_⟩
  obtain ⟨d, hd⟩ := h1 p ((M * (t + 1) - 1 - i) / p) hp (hcb t htG p hp hpB i hik hpdvd)
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  rw [h2 p (M * (t + 1) - 1) i d hp (by omega) (by omega) hpdvd] at hd
  exact Or.inr ⟨d + 1, Nat.succ_pos d, hd⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R5

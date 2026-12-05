import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2

open Finset

-- Localize a prime divisor to a single factor and strip the units digit.
def H1 : Prop :=
  ∀ n k p : ℕ, k ≤ n → k < p → p.Prime →
    p ∣ n.descFactorial (k + 1) →
    ∃ i ≤ k, ∃ q : ℕ, n = p * q + i ∧
      ((∃ r : ℕ, p < 2 * ((n / p ^ r) % p)) ↔
        p < 2 * i ∨ ∃ s : ℕ, p < 2 * ((q / p ^ s) % p))

-- Count indices with a bad cofactor in one of the shifted linear forms.
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, ∀ i ≤ k, ∀ p q : ℕ, p.Prime → B < p →
        M * (t + 1) = p * q + i + 1 → 2 * i ≤ p →
        (∀ s : ℕ, 2 * ((q / p ^ s) % p) ≤ p) → t ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4.H2 := by
  intro hlocal hcount k
  obtain ⟨B, hB, hkB, hM⟩ := hcount k
  refine ⟨B, hB, hkB, ?_⟩
  intro M hkM hsmooth
  obtain ⟨T, E, hsub, hcard, hbad⟩ := hM M hkM hsmooth
  refine ⟨T, E, hsub, hcard, ?_⟩
  intro t ht hgood p hp hBp hdvd
  have hsize : M ≤ M * (t + 1) := by
    rw [Nat.mul_succ]
    omega
  have hone : 1 ≤ M * (t + 1) := by omega
  obtain ⟨i, hi, q, heq, hdigits⟩ :=
    hlocal (M * (t + 1) - 1) k p (by omega) (by omega) hp hdvd
  have hlinear : M * (t + 1) = p * q + i + 1 := by
    rw [← heq, Nat.sub_add_cancel hone]
  apply hdigits.mpr
  by_contra! h
  exact hgood (hbad t ht i hi p q hp hBp hlinear h.1 h.2)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2

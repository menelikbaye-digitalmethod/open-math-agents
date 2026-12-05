import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
import Mathlib

/-!
# Cofactor Carry-Lifting & Legendre Jump Reduction (`R5`) for `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2`

We translate the higher-position (`j ≥ 2`) carry obligation on `n = M * (t + 1) - 1` directly
into a Legendre quotient jump on the cofactor `q = (n - i) / p`:
1. (`H1`) Cofactor carry lifting: whenever `p ∣ n - i`, `i < p`, `i ≤ n`, and
   `p ^ j ≤ 2 * (((n - i) / p) % p ^ j)` (`1 ≤ j`), we have `p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))`.
2. (`H2`) Legendre quotient jump implies Kummer remainder carry:
   `2 * (q / p ^ j) < (2 * q) / p ^ j` implies `p ^ j ≤ 2 * (q % p ^ j)`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R5

open Finset

/-- Cofactor carry lifting: a carry at scale `j ≥ 1` of `(n - i) / p` lifts to scale `j + 1 ≥ 2` of `n`. -/
def H1 : Prop :=
  ∀ p n i j : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i → 1 ≤ j →
    p ^ j ≤ 2 * (((n - i) / p) % p ^ j) → p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))

/-- Legendre quotient jump implies Kummer remainder carry at the same prime power `p ^ j`. -/
def H2 : Prop :=
  ∀ p q j : ℕ, p.Prime → 1 ≤ j → 2 * (q / p ^ j) < (2 * q) / p ^ j →
    p ^ j ≤ 2 * (q % p ^ j)

/-- Open core: complementary exceptional-set bound for cofactor Legendre quotient jumps. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧
          2 * (((M * (t + 1) - 1 - i) / p) / p ^ j) <
            (2 * ((M * (t + 1) - 1 - i) / p)) / p ^ j

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, hM_all⟩ := h3 k
  refine ⟨B, hB2, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hjump⟩ := hM_all M hM hMsmooth
  refine ⟨T, E, hET, hEcard, fun t ht htE p hp hpB i hik hpdvd => ?_⟩
  obtain ⟨j, hj1, hjlt⟩ := hjump t ht htE p hp hpB i hik hpdvd
  have hcarry_q := h2 p ((M * (t + 1) - 1 - i) / p) j hp hj1 hjlt
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact Or.inr ⟨j + 1, by omega,
    h1 p (M * (t + 1) - 1) i j hp (by omega) (by omega) hpdvd hj1 hcarry_q⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R5

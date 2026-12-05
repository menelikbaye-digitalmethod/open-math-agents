import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41
import Mathlib

/-!
# Cofactor Digit-Lifting Reduction (`R2`) for `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3`

We rewrite the higher-scale (`j ≥ 2`) Legendre quotient jump condition on `n = M * (t + 1) - 1`
directly as an upper-half base-`p` digit condition on the cofactor `(n - i) / p`:
1. (`H1`) Every upper-half base-`p` digit of `n` at position `r ≥ 1` (`p ≤ 2 * ((n / p ^ r) % p)`)
   forces a Legendre quotient jump `2 * (n / p ^ (r + 1)) < (2 * n) / p ^ (r + 1)` at scale
   `j = r + 1 ≥ 2`.
2. (`H2`) Whenever `p ∣ n - i` with `i < p` and `i ≤ n`, the `s`-th base-`p` digit of the cofactor
   `q = (n - i) / p` coincides with the `(s + 1)`-st base-`p` digit of `n`:
   `(((n - i) / p) / p ^ s) % p = (n / p ^ (s + 1)) % p`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2

open Finset

/-- Upper-half base-`p` digit at index `r ≥ 1` forces a Legendre jump at `j = r + 1 ≥ 2`. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → 1 ≤ r → p ≤ 2 * ((n / p ^ r) % p) →
    2 * (n / p ^ (r + 1)) < (2 * n) / p ^ (r + 1)

/-- Cofactor digit shift: when `p ∣ n - i` and `i < p`, digit `s` of `(n - i) / p` equals
digit `s + 1` of `n`. -/
def H2 : Prop :=
  ∀ p n i s : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    (((n - i) / p) / p ^ s) % p = (n / p ^ (s + 1)) % p

/-- Open core: digit-sieve core with higher-scale jumps restated via upper-half base-`p` digits
of the cofactor `(n - i) / p`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T Y : ℕ, ∃ R : ℕ → ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Y < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ s : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ s) % p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H3 := by
  intro h1 h2 h3 k
  obtain ⟨B, hkB, hM_all⟩ := h3 k
  refine ⟨B, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, Y, R, G, hGT, hcard, hdig⟩ := hM_all M hM hMsmooth
  refine ⟨T, Y, R, G, hGT, hcard, fun t htG p hp hpB hpY i hik hpdvd => ?_⟩
  obtain ⟨s, hs⟩ := hdig t htG p hp hpB hpY i hik hpdvd
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hin : i ≤ M * (t + 1) - 1 := by omega
  have hshift := h2 p (M * (t + 1) - 1) i s hp (by omega) hin hpdvd
  rw [hshift] at hs
  exact ⟨s + 2, by omega, h1 p (M * (t + 1) - 1) (s + 1) hp (by omega) hs⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R2

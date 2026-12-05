import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2
import Mathlib

/-!
# Falling-Factorial Cofactor Digit-Carry Reduction (`R5`) for `Erdos396.erdos_396.R2.H2.R2.H2`

We reduce the complementary exceptional-set Kummer remainder-carry target into:
1. (`H1`) Falling-factorial prime location & cofactor digit shift: any prime `p > 2 * k`
   dividing `n.descFactorial (k + 1)` (`k < n`) divides some block entry `n - i` (`i ≤ k`),
   and every base-`p` digit `r` of the cofactor `(n - i) / p` equals the `(r + 1)`-st base-`p`
   digit of `n`.
2. (`H2`) Base-`p` upper-half digit to Kummer carry: `p ≤ 2 * ((n / p ^ r) % p)` forces
   `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5

open Finset

/-- Falling-factorial prime location and cofactor base-`p` digit shift. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → k < n → 2 * k < p → p ∣ n.descFactorial (k + 1) →
    ∃ i ≤ k, p ∣ n - i ∧ ∀ r : ℕ, (((n - i) / p) / p ^ r) % p = (n / p ^ (r + 1)) % p

/-- Upper-half base-`p` digit implies a Kummer prime-power remainder carry at `j = r + 1`. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) →
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))

/-- Open core: complementary exceptional-set bound for cofactor upper-half base-`p` digits
at primes `p > B` (`2 * k + 2 ≤ B`). -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hkB, hM_all⟩ := h3 k
  refine ⟨B, by omega, by omega, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hdig⟩ := hM_all M hM hMsmooth
  refine ⟨T, E, hET, hEcard, fun t ht htE p hp hpB hpdvd => ?_⟩
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hkn : k < M * (t + 1) - 1 := by omega
  obtain ⟨i, hik, hpni, hshift⟩ := h1 (M * (t + 1) - 1) k p hp hkn (by omega) hpdvd
  obtain ⟨r, hr⟩ := hdig t ht htE p hp hpB i hik hpni
  rw [hshift r] at hr
  exact ⟨r + 2, by omega, h2 p (M * (t + 1) - 1) (r + 1) hp hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5

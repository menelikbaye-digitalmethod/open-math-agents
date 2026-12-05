import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Primorial-Smoothed Window & Pomerance AP Squarefree Sieve (`R4`) for `Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2`

For `k ≥ 17`, lifting the alignment modulus from `(k + 2)! ^ 2` to
`M = (k + 2)! ^ 2 * ∏_{q ≤ B, prime} q` (`k + 2 ≤ B`) and setting `a = M * (t + 1) - (k + 3)`:
1. (`H1`) Primorial alignment & upper-half digit-to-carry certificate: `M` is `B`-smooth with
   `(k + 2)! ^ 2 ∣ M`, no prime `k + 2 < p ≤ B` divides any `a + j` (`1 ≤ j ≤ k + 2`), and any
   upper-half base-`p` digit of `m` produces at least one Kummer carry in `Ico 1 (Nat.log p (2 * m) + 1)`.
2. (`H2`) Pomerance AP squarefree sieve: outside an exceptional set `E ⊆ range T` of size at
   most `(k + 2) * (T / B + Nat.sqrt (M * T) + 1)`, no prime `p > B` divides `M * (t + 1) - 1 - i`
   (`i ≤ k + 1`) twice.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4

open Finset

/-- Primorial window lifting and base-`p` upper-half digit-to-carry lemma. -/
def H1 : Prop :=
  (∀ k B : ℕ, 17 ≤ k → k + 2 ≤ B →
    let M := (k + 2).factorial ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
    k + 3 < M ∧ (k + 2).factorial ^ 2 ∣ M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p → p ≤ B →
      ¬ p ∣ M * (t + 1) - (k + 3) + j) ∧
  (∀ m p r : ℕ, p.Prime → p ≤ 2 * ((m / p ^ r) % p) →
    1 ≤ ((Ico 1 (Nat.log p (2 * m) + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card)

/-- Pomerance AP squarefree sieve for the `k + 2` window offsets `M * (t + 1) - 1 - i`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k + 2 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ E : Finset ℕ, E ⊆ range T ∧ E.card ≤ (k + 2) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k + 1 →
        ¬ p ^ 2 ∣ M * (t + 1) - 1 - i

/-- Open core: dense upper-half base-`p` digit certificates for large primes `p > B`
dividing the window `M * (t + 1) - 1 - i` (`i ≤ k + 1`). -/
def H3 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ B : ℕ, k + 2 ≤ B ∧
    ∀ M : ℕ, k + 3 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 2) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, ∀ i : ℕ, i ≤ k + 1 → ∀ p : ℕ, p.Prime → B < p →
          p ∣ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p ^ r) % p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro ⟨hlift, hdig⟩ h2 h3 k hk _
  obtain ⟨B, hkB, hM_all⟩ := h3 k hk
  let M := (k + 2).factorial ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hM_gt, hfac_dvd_M, hM_smooth, hmid⟩ := hlift k B hk hkB
  obtain ⟨T, S, hST, hScard, hSdig⟩ := hM_all M hM_gt hM_smooth
  obtain ⟨E, _, hEcard, hsqfree⟩ := h2 k B M T (by omega) (by omega) hM_smooth
  have hnot_sub : ¬ S ⊆ E := fun hsub => by have := Finset.card_le_card hsub; omega
  obtain ⟨t, htS, htE⟩ := Finset.not_subset.mp hnot_sub
  have htT : t < T := mem_range.mp (hST htS)
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  let a := M * (t + 1) - (k + 3)
  refine ⟨a, ?_, ?_⟩
  · have ha_eq : a + (k + 2) + 1 = M * (t + 1) := by dsimp [a]; omega
    rw [ha_eq]
    exact hfac_dvd_M.trans (dvd_mul_right M (t + 1))
  · intro j hj hjL p hp hkp
    by_cases hpB : p ≤ B
    · have hnd : ¬ p ∣ a + j := hmid t j hj hjL p hp hkp hpB
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      exact Nat.zero_le _
    · have hpB' : B < p := by omega
      let i := k + 2 - j
      have hik : i ≤ k + 1 := by dsimp [i]; omega
      have haj_eq : a + j = M * (t + 1) - 1 - i := by dsimp [a, i]; omega
      rw [haj_eq]
      by_cases hpdvd : p ∣ M * (t + 1) - 1 - i
      · have hnsq : ¬ p ^ 2 ∣ M * (t + 1) - 1 - i := hsqfree t htT htE p hp hpB' i hik
        have hne : M * (t + 1) - 1 - i ≠ 0 := by omega
        have hval1 : (M * (t + 1) - 1 - i).factorization p ≤ 1 := by
          by_contra hgt
          exact hnsq ((hp.pow_dvd_iff_le_factorization hne).mpr (Nat.lt_of_not_ge hgt))
        obtain ⟨r, hr⟩ := hSdig t htS i hik p hp hpB' hpdvd
        exact hval1.trans (hdig (M * (t + 1) - 1 - i) p r hp hr)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
        exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4

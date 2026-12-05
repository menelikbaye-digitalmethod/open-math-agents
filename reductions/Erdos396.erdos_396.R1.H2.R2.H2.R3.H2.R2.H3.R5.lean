import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2
import Mathlib

/-!
# Primorial Lifting & Pomerance AP Squarefree Sieve (`R5`) for `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3`

We lift to an arbitrary smooth progression `M = (k + 1)! ^ 2 * ∏_{q ≤ B, prime} q` (`k + 1 ≤ B`):
1. (`H1`) Primorial lifting invariant: for every `t`, `n = M * (t + 1) - 1` discharges ALL
   primes `p ≤ k + 1` (via factorial-square stability) AND excludes ALL medium primes
   `k + 1 < p ≤ B` from dividing any block entry `n - i` (`i ≤ k`).
2. (`H2`) Pomerance AP squarefree sieve: outside an exceptional set `E ⊆ range T` of size at
   most `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`, no prime `p > B` divides `n - i` twice.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R5

open Finset

/-- Primorial lifting invariant: discharges all `p ≤ k + 1` and eliminates divisibility by
all primes `k + 1 < p ≤ B` across the entire block `n - i` (`i ≤ k`). -/
def H1 : Prop :=
  ∀ k B : ℕ, 5 ≤ k → k + 1 ≤ B →
    let M := (Nat.factorial (k + 1)) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t : ℕ,
      let n := M * (t + 1) - 1
      k + 1 ≤ n ∧
      (∀ p : ℕ, p.Prime → p ≤ k + 1 →
        (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
          ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
      (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ B → ∀ i : ℕ, i ≤ k → ¬ p ∣ n - i)

/-- Pomerance AP squarefree sieve on shifted progressions `M * (t + 1) - 1 - i`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ E : Finset ℕ, E ⊆ range T ∧ E.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        ¬ p ^ 2 ∣ M * (t + 1) - 1 - i

/-- Open core: dense single-carry candidates on smooth progressions `M` for primes `p > B`. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, k + 1 ≤ B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, let n := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
            ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2.H3 := by
  intro h1 h2 h3 _ _ k hk
  obtain ⟨B, hkB, hM_all⟩ := h3 k hk
  let M := (Nat.factorial (k + 1)) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hM_gt, hM_smooth, hlift⟩ := h1 k B hk hkB
  obtain ⟨T, S, hST, hScard, hcarry⟩ := hM_all M hM_gt hM_smooth
  obtain ⟨E, _, hEcard, hsqfree⟩ := h2 k B M T (by omega) hM_gt hM_smooth
  have hnot_sub : ¬ S ⊆ E := fun hsub => by have := Finset.card_le_card hsub; omega
  obtain ⟨t, htS, htE⟩ := Finset.not_subset.mp hnot_sub
  have htT : t < T := mem_range.mp (hST htS)
  let n := M * (t + 1) - 1
  obtain ⟨hkn, hsmall, hmid⟩ := hlift t
  refine ⟨n, hkn, hsmall, fun p hp hkp i hik => ?_⟩
  by_cases hpB : p ≤ B
  · have hnd : ¬ p ∣ n - i := hmid p hp hkp hpB i hik
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
  · by_cases hpdvd : p ∣ n - i
    · have hpB' : B < p := by omega
      have hnsq : ¬ p ^ 2 ∣ n - i := hsqfree t htT htE p hp hpB' i hik
      have hni_ne : n - i ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_lt hik (Nat.lt_of_succ_le hkn))
      have hval1 : (n - i).factorization p ≤ 1 := by
        by_contra hgt
        exact hnsq ((hp.pow_dvd_iff_le_factorization hni_ne).mpr (Nat.lt_of_not_ge hgt))
      obtain ⟨j, hj, hjlt⟩ := hcarry t htS p hp hpB' i hik hpdvd
      have hj1 : 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := Nat.sub_pos_of_lt hjlt
      exact hval1.trans (hj1.trans (Finset.single_le_sum
        (f := fun j => (2 * n) / p ^ j - 2 * (n / p ^ j)) (fun _ _ => Nat.zero_le _) hj))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R5

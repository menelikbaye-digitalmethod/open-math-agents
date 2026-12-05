import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Arbitrary-`B` Primorial Lifting, Kummer Divisibility & Pomerance Sieve (`R4`) for `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3`

We lift to an arbitrary smooth modulus `M = (k + 1)! ^ 2 * ∏_{q ≤ B, prime} q` (`2 * k ≤ B`):
1. (`H1`) Primorial lifting and Kummer single-carry certificate: discharges all primes
   `p ≤ k + 1`, eliminates all primes `k + 1 < p ≤ B` from dividing any `n - i` (`i ≤ k`),
   and proves that `p ∣ q.centralBinom` guarantees at least one Kummer carry in
   `Icc 1 (Nat.log p (2 * q))`.
2. (`H2`) Pomerance AP squarefree sieve: outside `E ⊆ range T` of size at most
   `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`, no prime `p > B` divides `M * (t + 1) - 1 - i` twice.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R4

open Finset

/-- Arbitrary-`B` primorial lifting combined with Kummer's single-carry theorem for `q.centralBinom`. -/
def H1 : Prop :=
  (∀ k B : ℕ, 5 ≤ k → 2 * k ≤ B →
    let M := (Nat.factorial (k + 1)) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t : ℕ,
      let n := M * (t + 1) - 1
      k + 1 ≤ n ∧
      (∀ p : ℕ, p.Prime → p ≤ k + 1 →
        (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
          ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
      (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ B → ∀ i : ℕ, i ≤ k → ¬ p ∣ n - i)) ∧
  (∀ p q : ℕ, p.Prime → p ∣ q.centralBinom →
    1 ≤ ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card)

/-- Pomerance AP squarefree sieve on shifted progressions `M * (t + 1) - 1 - i`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ E : Finset ℕ, E ⊆ range T ∧ E.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        ¬ p ^ 2 ∣ M * (t + 1) - 1 - i

/-- Open core: dense cofactor central-binomial divisibility candidates for primes `p > B` (`2 * k ≤ B`). -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, 2 * k ≤ B ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, let n := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
            p ∣ ((n - i) / p).centralBinom

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro ⟨hlift, hkum⟩ h2 h3 _ _ k hk
  obtain ⟨B, hkB, hM_all⟩ := h3 k hk
  let M := (Nat.factorial (k + 1)) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hM_gt, hM_smooth, hprog⟩ := hlift k B hk hkB
  obtain ⟨T, S, hST, hScard, hcb⟩ := hM_all M hM_gt hM_smooth
  obtain ⟨E, _, hEcard, hsqfree⟩ := h2 k B M T (by omega) hM_gt hM_smooth
  have hnot_sub : ¬ S ⊆ E := fun hsub => by have := Finset.card_le_card hsub; omega
  obtain ⟨t, htS, htE⟩ := Finset.not_subset.mp hnot_sub
  have htT : t < T := mem_range.mp (hST htS)
  let n := M * (t + 1) - 1
  obtain ⟨hkn, hsmall, hmid⟩ := hprog t
  refine ⟨n, hkn, hsmall, ?_, ?_⟩
  · intro p hp hkp hp2k i hik
    rw [Nat.factorization_eq_zero_of_not_dvd (hmid p hp hkp (by omega) i hik)]
    exact Nat.zero_le _
  · intro p hp hp2k i hik hpdvd
    by_cases hpB : p ≤ B
    · exact absurd hpdvd (hmid p hp (by omega) hpB i hik)
    · have hpB' : B < p := by omega
      have hnsq : ¬ p ^ 2 ∣ n - i := hsqfree t htT htE p hp hpB' i hik
      have hni_ne : n - i ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_lt hik (Nat.lt_of_succ_le hkn))
      have hval1 : (n - i).factorization p ≤ 1 := by
        by_contra hgt
        exact hnsq ((hp.pow_dvd_iff_le_factorization hni_ne).mpr (Nat.lt_of_not_ge hgt))
      exact hval1.trans (hkum p ((n - i) / p) hp (hcb t htS p hp hpB' i hik hpdvd))

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R4

import OMAReductions.R_Erdos396_erdos_396_R8
import Mathlib

/-!
# Erdős 396 (`R8.H2.R2`): Kummer Carry Criterion & Pomerance Squarefree Sieve in Arithmetic Progressions

We decompose the quadratic-smoothness core `R8.H2` into four distinct number-theoretic steps:
1. `H1`: Kummer's carry count identity for `(Nat.centralBinom n).factorization p`.
2. `H2`: Pomerance's squarefree sieve in arithmetic progressions `n = M * (t + 1) - 1` combined
   with single-divisor collapse for primes `p > B ≥ 2k`, bounding
   `(n.descFactorial (k + 1)).factorization p` by `1` (or `0` when `p ∤ n.descFactorial (k + 1)`).
3. `H3`: Smoothness and small-prime (`p ≤ B`) central-binomial domination for the
   factorial-primorial modulus `M = (k + 1)! * primorial(B)`.
4. `H4`: Finite quadratic-smooth carry-density core `G ⊆ range T` beating the sieve loss bound
   `(k + 1) * (T / B + √(M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R8_H2_R2

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → 2 * k ≤ B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ bad → ∀ p : ℕ, p.Prime → B < p →
        ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p ≤
          if p ∣ (M * (t + 1) - 1).descFactorial (k + 1) then 1 else 0

def H3 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → 2 * k ≤ B →
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
      ∀ t p : ℕ, p.Prime → p ≤ B →
        ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p ≤
          (Nat.centralBinom (M * (t + 1) - 1)).factorization p

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, let n := M * (t + 1) - 1
        (∀ p : ℕ, p.Prime → B < p → 2 * n < p ^ 2 → ¬ p ∣ n.descFactorial (k + 1)) ∧
        (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ 2 * n → p ∣ n.descFactorial (k + 1) →
          ∃ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R8.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, h2kB, T, G, hGT, hGcard, hGgood⟩ := h4 k
  let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hMlt, hMsmooth, hMsmall⟩ := h3 k B hB2 h2kB
  obtain ⟨bad, hbad_card, hbad_prop⟩ := h2 k B M T hB2 h2kB hMlt hMsmooth
  obtain ⟨t, htG, ht_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (hbad_card.trans_lt hGcard)
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  have hkn : k < n := by
    have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    dsimp [n]
    omega
  obtain ⟨hGbig, hGmed⟩ := hGgood t htG
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hrange
    by_cases hpB : p ≤ B
    · exact hMsmall t p hp hpB
    · have hBp : B < p := by omega
      have hsq : p ^ 2 ≤ 2 * n := hrange.resolve_left (by omega)
      have hvle := hbad_prop t htT ht_not_bad p hp hBp
      by_cases hpdvd : p ∣ n.descFactorial (k + 1)
      · have hpdvd' : p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
        rw [if_pos hpdvd'] at hvle
        obtain ⟨j, hjIcc, hjcarry⟩ := hGmed p hp hBp hsq hpdvd
        rw [h1 p n hp]
        have hpos :
            1 ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjIcc, hjcarry⟩⟩
        exact hvle.trans hpos
      · have hpdvd' : ¬ p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
        rw [if_neg hpdvd'] at hvle
        exact hvle.trans (Nat.zero_le _)
  · intro p hp h2kp hsq hpdvd
    by_cases hpB : p ≤ B
    · have hle := hMsmall t p hp hpB
      have hpos : 0 < (n.descFactorial (k + 1)).factorization p :=
        hp.factorization_pos_of_dvd (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega) hpdvd
      have hcb_pos : 0 < (Nat.centralBinom n).factorization p := lt_of_lt_of_le hpos hle
      rw [h1 p n hp] at hcb_pos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hcb_pos
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨⟨hj1, _⟩, hjc⟩ := hj
      have hj_eq_1 : j = 1 := by
        by_contra hne
        have hj2 : 2 ≤ j := by omega
        have hp2_le : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
        have hle2n : p ^ j ≤ 2 * n := hjc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
        omega
      rw [hj_eq_1, pow_one] at hjc
      rw [Nat.descFactorial_eq_prod_range] at hpdvd
      obtain ⟨i, hi, hidvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpdvd
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨q, hq⟩ := hidvd
      have hn_eq : n = p * q + i := by omega
      have hmod : n % p = i := by rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hjc
      omega
    · exact hGbig p hp (by omega) hsq hpdvd

end OMA.R_Erdos396_erdos_396_R8_H2_R2

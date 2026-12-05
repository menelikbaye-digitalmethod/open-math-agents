import OMAReductions.R_Erdos396_erdos_396_R9
import Mathlib

/-!
# Erdős 396 (`R9.H2.R3`): Odd-Prime Kummer Carry Criterion & Pomerance Squarefree Sieve

We decompose the binary-popcount / odd-prime core `R9.H2` into four distinct mathematical results:
1. `H1`: Kummer's carry count identity for `(Nat.centralBinom n).factorization p` at odd primes.
2. `H2`: Pomerance's squarefree sieve in arithmetic progressions `n = M * (t + 1) - 1` combined
   with single-divisor collapse for odd primes `p > B > k`.
3. `H3`: Simultaneous dyadic trailing-ones popcount satisfaction and small odd-prime (`p ≤ B`)
   domination for the factorial-primorial modulus `M = (k + 1)! * primorial(B)`.
4. `H4`: Finite odd-prime carry-density core `G ⊆ range T` beating the squarefree-sieve loss
   bound `(k + 1) * (T / B + √(M * T) + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R9_H2_R3

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → p ≠ 2 →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      (Nat.centralBinom n).factorization p

def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k < B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ bad → ∀ p : ℕ, p.Prime → p ≠ 2 → B < p →
        ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p ≤
          if p ∣ (M * (t + 1) - 1).descFactorial (k + 1) then 1 else 0

def H3 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → k < B →
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
      ∀ t : ℕ, let n := M * (t + 1) - 1
        ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) ≤ (Nat.digits 2 n).sum ∧
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B →
          (n.descFactorial (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → p ≠ 2 → B < p → p ∣ n.descFactorial (k + 1) →
          ∃ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R9.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hkB, T, G, hGT, hGcard, hGgood⟩ := h4 k
  let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hMlt, hMsmooth, hMsmall⟩ := h3 k B hB2 hkB
  obtain ⟨bad, hbad_card, hbad_prop⟩ := h2 k B M T hB2 hkB hMlt hMsmooth
  obtain ⟨t, htG, ht_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (hbad_card.trans_lt hGcard)
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  have hkn : k < n := by
    have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    dsimp [n]
    omega
  obtain ⟨htwo, hsmall_odd⟩ := hMsmall t
  refine ⟨n, hkn, htwo, ?_⟩
  intro p hp hp2
  by_cases hpB : p ≤ B
  · exact hsmall_odd p hp hp2 hpB
  · have hBp : B < p := by omega
    have hvle := hbad_prop t htT ht_not_bad p hp hp2 hBp
    by_cases hpdvd : p ∣ n.descFactorial (k + 1)
    · have hpdvd' : p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
      rw [if_pos hpdvd'] at hvle
      obtain ⟨j, hjIcc, hjcarry⟩ := hGgood t htG p hp hp2 hBp hpdvd
      rw [← h1 p n hp hp2]
      have hpos :
          1 ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjIcc, hjcarry⟩⟩
      exact hvle.trans hpos
    · have hpdvd' : ¬ p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
      rw [if_neg hpdvd'] at hvle
      exact hvle.trans (Nat.zero_le _)

end OMA.R_Erdos396_erdos_396_R9_H2_R3

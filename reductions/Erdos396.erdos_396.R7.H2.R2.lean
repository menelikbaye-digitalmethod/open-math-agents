import OMAReductions.R_Erdos396_erdos_396_R7
import Mathlib

/-!
# Erdős 396 (`R7.H2.R2`): Legendre–Kummer Carry Bridge & Arithmetic-Progression Squarefree Sieve

We decompose the Legendre base-`p` digit-sum core `R7.H2` into four distinct mathematical results:
1. `H1`: Exact Legendre–Kummer identity connecting the base-`p` digit-sum excess
   `2 * s_p(n) - s_p(2n)` to the count of base-`p` carries `j ∈ [1, log_p(2n)]` with
   `p ^ j ≤ 2 * (n % p ^ j)`.
2. `H2`: Pomerance-style squarefree sieve in arithmetic progressions `n = M * (t + 1) - 1`
   combined with single-divisor collapse for primes `p > B > k`.
3. `H3`: Primorial-factorial modulus smoothness and small-prime (`p ≤ B`) digit-sum satisfaction.
4. `H4`: Finite carry-density core requiring a subset `G ⊆ range T` beating the squarefree-sieve
   loss bound `(k + 1) * (T / B + √(M * T) + 1)` on which every large prime divisor `p ∣ n^(k+1)`
   triggers at least one base-`p` carry.
-/

namespace OMA.R_Erdos396_erdos_396_R7_H2_R2

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (p - 1) * ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card +
      (Nat.digits p (2 * n)).sum = 2 * (Nat.digits p n).sum

def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k < B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ bad → ∀ p : ℕ, p.Prime → B < p →
        ∑ i ∈ Finset.range (k + 1), padicValNat p (M * (t + 1) - 1 - i) ≤
          if p ∣ (M * (t + 1) - 1).descFactorial (k + 1) then 1 else 0

def H3 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → k < B →
    let M := (k + 1).factorial * (∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p)
    k + 1 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
      ∀ t p : ℕ, p.Prime → p ≤ B →
        let n := M * (t + 1) - 1
        (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
          (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    let M := (k + 1).factorial * (∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → p ≤ n → p ∣ n.descFactorial (k + 1) →
          ∃ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R7.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hkB, T, G, hGT, hGcard, hGgood⟩ := h4 k
  let M := (k + 1).factorial * (∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p)
  obtain ⟨hMlt, hMsmooth, hMsmall⟩ := h3 k B hB2 hkB
  obtain ⟨bad, hbad_card, hbad_prop⟩ := h2 k B M T hB2 hkB hMlt hMsmooth
  have hlt : bad.card < G.card := hbad_card.trans_lt hGcard
  obtain ⟨t, htG, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  have hkn : k < n := by
    have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    dsimp [n]
    omega
  refine ⟨n, hkn, ?_⟩
  intro p hp hpn
  by_cases hpB : p ≤ B
  · exact hMsmall t p hp hpB
  · have hBp : B < p := by omega
    have hvle := hbad_prop t htT ht_not_bad p hp hBp
    have hleg := h1 p n hp
    by_cases hpdvd : p ∣ n.descFactorial (k + 1)
    · have hpdvd' : p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
      rw [if_pos hpdvd'] at hvle
      obtain ⟨j, hjIcc, hjcarry⟩ := hGgood t htG p hp hBp hpn hpdvd
      have hcard_pos :
          1 ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjIcc, hjcarry⟩⟩
      have hmul :
          (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) ≤
            (p - 1) * ((Finset.Icc 1 (Nat.log p (2 * n))).filter
              (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
        Nat.mul_le_mul_left (p - 1) (hvle.trans hcard_pos)
      dsimp [n] at hmul hleg ⊢
      omega
    · have hpdvd' : ¬ p ∣ (M * (t + 1) - 1).descFactorial (k + 1) := hpdvd
      rw [if_neg hpdvd'] at hvle
      have hsum0 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
        Nat.eq_zero_of_le_zero hvle
      dsimp [n] at hsum0 hleg ⊢
      rw [hsum0, mul_zero, zero_add]
      omega

end OMA.R_Erdos396_erdos_396_R7_H2_R2

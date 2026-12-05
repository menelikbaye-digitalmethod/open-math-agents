import OMAReductions.R_Erdos396_erdos_396_R7
import Mathlib

/-!
# Erdős 396 (`R7.H2.R1`): Small-Prime Primorial Elimination & Single-Divisor Collapse

We decompose the Legendre base-`p` digit-sum core `R7.H2` into four genuinely distinct components:
1. `H1`: Exact `p`-adic valuation of the consecutive window `∏_{i ≤ k} (n - i)` whenever
   `p ^ (v_p((k + 1)!) + 1) ∣ n + 1`.
2. `H2`: Base-`p` digit-sum excess `(p - 1) * L + s_p(2n) ≤ 2 * s_p(n)` forced by `p ^ L ∣ n + 1`.
3. `H3`: Single-divisor collapse and digit-sum subadditivity for primes `p > k + 1`, where at most
   one term `n - i` (`0 ≤ i ≤ k`) is divisible by `p`.
4. `H4`: The genuinely reduced large-prime single-term core requiring the digit-sum inequality only
   at primes `B < p ≤ n` that divide some individual window entry `n - i`.
-/

namespace OMA.R_Erdos396_erdos_396_R7_H2_R1

open Finset

def H1 : Prop :=
  ∀ k n p : ℕ, p.Prime → k < n →
    p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (k + 1).factorial

def H2 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    (p - 1) * L + (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

def H3 : Prop :=
  ∀ k n p : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, p ∣ n - i →
      (p - 1) * padicValNat p (n - i) + (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum) →
    (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
      (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

def H4 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ, k + 1 ≤ B ∧ k < n ∧
    (k + 1).factorial * (∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p → p ≤ n →
      ∀ i ≤ k, p ∣ n - i →
        (p - 1) * padicValNat p (n - i) + (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R7.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, n, hBk, hkn, hdiv, hbig⟩ := h4 k
  refine ⟨n, hkn, ?_⟩
  intro p hp hpn
  by_cases hpB : p ≤ B
  · have hfact : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial :=
      pow_padicValNat_dvd
    have hprim : p ∣ ∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    have hpow1 : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul hfact hprim).trans hdiv
    have hpow0 : p ^ padicValNat p (k + 1).factorial ∣ n + 1 :=
      (Nat.pow_dvd_pow p (Nat.le_succ _)).trans hpow1
    rw [h1 k n p hp hkn hpow1]
    exact h2 p n (padicValNat p (k + 1).factorial) hp (by omega) hpow0
  · exact h3 k n p hp hkn (by omega) (hbig p hp (by omega) hpn)

end OMA.R_Erdos396_erdos_396_R7_H2_R1

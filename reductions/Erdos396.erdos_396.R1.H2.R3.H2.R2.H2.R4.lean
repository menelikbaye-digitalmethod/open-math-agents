import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2
import Mathlib

/-!
Small primes are free on one explicit progression.

If `n + 1` is divisible by `p ^ ((k + 1) ^ 2)` for every prime `p ≤ 2k`, then every
position `j ≤ (k + 1) ^ 2` is a carry of `n + n`, and every window term `n - i` has
`p`-valuation at most `k + 1`. Both comparisons for `p ≤ 2k` follow. The hypothesis
left open is the same progression together with the cofactor comparison for `p > 2k`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k → p ^ ((k + 1) ^ 2) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card)

def H2 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

lemma prefix_carries : H2 := by
  intro p n L hp hn hdiv
  let S := (Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)
  have hsub : Ico 1 (L + 1) ⊆ S := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := mem_Ico.mp hj
    have hjLe : j ≤ L := by omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, ?_⟩, ?_⟩
    · have hp2 : 2 ≤ p := hp.two_le
      have hpow : L < 2 ^ L := Nat.lt_two_pow_self
      have htwo : L + 1 ≤ 2 ^ L := by omega
      have hpL : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp2 L
      have hn1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
      have hLn : L ≤ 2 * n := by omega
      omega
    · have hjdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjLe).trans hdiv
      have hpj : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
      obtain ⟨t, ht⟩ := hjdvd
      have htpos : 0 < t := by
        have hmul : 0 < p ^ j * t := by omega
        exact Nat.pos_of_mul_pos_left hmul
      have ht_eq : t = (t - 1) + 1 := by omega
      rw [ht_eq, Nat.mul_add, Nat.mul_one] at ht
      have hn_eq : n = (p ^ j - 1) + p ^ j * (t - 1) := by omega
      have hmod : n % p ^ j = p ^ j - 1 := by
        rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
  have hcard : (Ico 1 (L + 1)).card = L := by simp
  simpa [hcard] using card_le_card hsub

lemma window_valuation_le {k n p i : ℕ} (hp : p.Prime) (hk : 5 ≤ k) (hkn : k < n)
    (hi : i ≤ k) (hdiv : p ^ ((k + 1) ^ 2) ∣ n + 1) :
    padicValNat p (n - i) ≤ k + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hgt
  have hge : k + 2 ≤ padicValNat p (n - i) := by omega
  have hni : n - i ≠ 0 := by omega
  have hdni : p ^ (k + 2) ∣ n - i :=
    (hp.pow_dvd_iff_le_factorization hni).mpr
      (by rw [Nat.factorization_def _ hp]; exact hge)
  have hpow : k + 2 ≤ (k + 1) ^ 2 := by nlinarith
  have hdn1 : p ^ (k + 2) ∣ n + 1 := (Nat.pow_dvd_pow p hpow).trans hdiv
  have hsub : p ^ (k + 2) ∣ (n + 1) - (n - i) := Nat.dvd_sub hdn1 hdni
  have hdiff : (n + 1) - (n - i) = i + 1 := by omega
  rw [hdiff] at hsub
  have hlt : i + 1 < p ^ (k + 2) := by
    have hp2 : 2 ≤ p := hp.two_le
    have hbase : k + 1 < 2 ^ (k + 2) := by
      have : k + 2 ≤ 2 ^ (k + 2) := Nat.lt_two_pow_self.le
      omega
    have hle : 2 ^ (k + 2) ≤ p ^ (k + 2) := Nat.pow_le_pow_left hp2 _
    omega
  have hpos : 0 < i + 1 := by omega
  exact not_le_of_gt hlt (Nat.le_of_dvd hpos hsub)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2.H2 := by
  intro h1 _h2 k hk
  obtain ⟨n, hkn, hmod, hlarge⟩ := h1 k hk
  refine ⟨n, hkn, ?_, ?_, hlarge⟩
  · intro p hp hpk
    let L : ℕ := (k + 1) ^ 2
    have hL : p ^ L ∣ n + 1 := hmod p hp (by omega)
    have hcard := prefix_carries p n L hp (by omega) hL
    have hsum : ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (k + 1) * (k + 1) := by
      calc
        ∑ i ∈ range (k + 1), padicValNat p (n - i)
            ≤ ∑ i ∈ range (k + 1), (k + 1) := by
              apply sum_le_sum
              intro i hi
              exact window_valuation_le hp hk hkn (Nat.lt_succ_iff.mp (mem_range.mp hi)) hL
        _ = (k + 1) * (k + 1) := by simp [Nat.mul_comm]
    have hsq : (k + 1) * (k + 1) = L := by simp [L, Nat.pow_two]
    exact hsum.trans (hsq.trans_le hcard)
  · intro p hp _hlo hhi i hi _hdvd
    let L : ℕ := (k + 1) ^ 2
    have hL : p ^ L ∣ n + 1 := hmod p hp hhi
    have hcard := prefix_carries p n L hp (by omega) hL
    have hv := window_valuation_le hp hk hkn hi hL
    have hsq : k + 1 ≤ L := by
      dsimp [L]
      nlinarith
    exact hv.trans (hsq.trans hcard)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4

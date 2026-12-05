import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1

def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → 1 ≤ m →
    ((Finset.Ico 1 (2 * m + 1)).filter (fun j => p ≤ 2 * ((m / p ^ (j - 1)) % p))).card ≤
      ((Finset.Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card

def H2 : Prop :=
  ∀ m p : ℕ, p.Prime → 1 ≤ m →
    ((Finset.Ico 1 (Nat.log p m + 2)).filter (fun j => p ≤ 2 * ((m / p ^ (j - 1)) % p))).card ≤
      ((Finset.Ico 1 (2 * m + 1)).filter (fun j => p ≤ 2 * ((m / p ^ (j - 1)) % p))).card

def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨n, hkn, hs, hm, hl⟩ := h3 k hk
  have hn1 : 1 ≤ n := by omega
  refine ⟨n, hkn,
    fun p hp hpk => (hs p hp hpk).trans ((h2 n p hp hn1).trans (h1 n p hp hn1)),
    fun p hp hkp hp2k i hik hdvd => (hm p hp hkp hp2k i hik hdvd).trans ((h2 n p hp hn1).trans (h1 n p hp hn1)),
    fun p hp hp2k i hik hdvd => ?_⟩
  haveI := Fact.mk hp
  have hpos : 0 < n - i := by omega
  have hdvd_pow : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
  have hle_pow : p ^ padicValNat p (n - i) ≤ n - i := Nat.le_of_dvd hpos hdvd_pow
  have hm1 : 1 ≤ (n - i) / p ^ padicValNat p (n - i) :=
    Nat.div_pos hle_pow (pow_pos hp.pos _)
  exact (hl p hp hp2k i hik hdvd).trans ((h2 _ p hp hm1).trans (h1 _ p hp hm1))

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (2 * n + 1)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Ico 1 (2 * n + 1)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card

def H3 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p (n - i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨n, hkn, hs, hl⟩ := h3 k hk
  have hn1 : 1 ≤ n := by omega
  exact ⟨n, hkn,
    fun p hp hpk => (hs p hp hpk).trans ((h2 n p hp hn1).trans (h1 n p hp hn1)),
    fun p hp hkp i hik hdvd => (hl p hp hkp i hik hdvd).trans ((h2 n p hp hn1).trans (h1 n p hp hn1))⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1

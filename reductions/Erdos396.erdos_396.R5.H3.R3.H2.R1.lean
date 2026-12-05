import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3

-- Reduction Erdos396.erdos_396.R5.H3.R3.H2.R1 of step Erdos396.erdos_396.R5.H3.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1

open Finset

-- A carry across a power of a prime contributes to the central binomial valuation.
def H1 : Prop :=
  ∀ p q d : ℕ, p.Prime → p ^ d ≤ 2 * (q % p ^ d) → p ∣ q.centralBinom

def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k < B ∧
    ∃ T Y : ℕ, B ≤ Y ∧ ∃ R : ℕ → ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (B.factorial ^ ((k + 1) ^ 2) * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ≤ k, p ∣ n - i →
          ∃ d : ℕ, 0 < d ∧
            p ^ d < 2 * (((n - i) / p) % p ^ d)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R3.H2 := by
  intro hcarry hsieve k
  obtain ⟨B, hB, hk, T, Y, hY, R, G, hG, hcard, hgood⟩ := hsieve k
  refine ⟨B, hB, hk, T, Y, hY, R, G, hG, hcard, ?_⟩
  intro t ht p hp hlarge n i hi hdvd
  obtain ⟨d, hd, hc⟩ := hgood t ht p hp hlarge i hi hdvd
  let q := (n - i) / p
  change p ^ d < 2 * (q % p ^ d) at hc
  have hpow : p ≤ p ^ d := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos hd
  have hrem := Nat.mod_le q (p ^ d)
  have hbound : p + 1 ≤ 2 * q := by omega
  have heq : p * q = n - i := Nat.mul_div_cancel' hdvd
  constructor
  · calc
      p * (p + 1) ≤ p * (2 * q) := Nat.mul_le_mul_left p hbound
      _ = 2 * (p * q) := by ring
      _ = 2 * (n - i) := by rw [heq]
  · exact fun _ => hcarry p q d hp hc.le

end OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
import Mathlib

/-!
# Kummer Base-p Carry Criterion for Self-Dividing Central Binomial Windows

We reduce `Erdos396.erdos_396.R1.H2.R1.H3.R3.H1` by replacing each divisibility
condition `m ∣ m.centralBinom` with its equivalent base-`p` Kummer carry inequality
across prime divisors `p ∣ m`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1

open scoped Classical

/-- Kummer carry sufficiency for `m ∣ m.centralBinom`: if every prime divisor `p ∣ m`
produces at least `m.factorization p` base-`p` carries when doubling `m`, then
`m ∣ m.centralBinom`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ p : ℕ, p.Prime → p ∣ m →
      m.factorization p ≤
        ((Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
          (fun j => p ^ j ≤ 2 * (m % p ^ j))).card) →
    m ∣ m.centralBinom

/-- Positive upper density of length-`(k+2)` windows satisfying the base-`p` Kummer
carry lower bound at every prime divisor of every entry in the window. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H1 := by
  intro h1 h2 k hk hw
  obtain ⟨d, hd, hfreq⟩ := h2 k hk hw
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hN, hcard⟩ := hfreq M
  refine ⟨N, hN, hcard.trans (Nat.mul_le_mul_left d ?_)⟩
  have hle :
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card).card ≤
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        a + i + 1 ∣ (a + i + 1).centralBinom).card := by
    apply Finset.card_le_card
    intro a ha
    have ha' : a ∈ Finset.range N ∧ ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card := by
      simpa only [Finset.mem_filter] using ha
    simpa only [Finset.mem_filter] using ⟨ha'.1, fun i hi => h1 (a + i + 1) (by omega) (ha'.2 i hi)⟩
  convert hle

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1

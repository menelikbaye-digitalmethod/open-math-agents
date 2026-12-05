import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R4 of step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2

/-!
# Kummer Carry Identity, Catalan-Primorial Elimination, and Cofactor Digit Injection (`R4`)

Reduces `OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H2` into four distinct components:
1. `H1`: Exact Kummer carry-count formula equating the `Icc 1 (Nat.log p (2 * n))` carry count
   with `n.centralBinom.factorization p`.
2. `H2`: Catalan-primorial small- and medium-prime elimination on `(k + 1)! * ∏_{q ≤ 2k} q ∣ n + 1`:
   handles both `p ≤ k + 1` (factorial + choose valuation ≤ centralBinom valuation) and
   `k + 1 < p ≤ 2 * k` (`(n - i).factorization p = 0`).
3. `H3`: Base-`p` upper-half digit-to-carry injection for cofactors `q ≥ 1`.
4. `H4`: Remaining large-prime (`p > 2 * k`) cofactor upper-half digit core on the primorial
   progression `(k + 1)! * ∏_{q ≤ 2k} q ∣ n + 1`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4

open Finset

/-- Exact Kummer carry-count formula for `n.centralBinom.factorization p`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      n.centralBinom.factorization p

/-- Catalan-primorial elimination handling both `p ≤ k + 1` and `k + 1 < p ≤ 2 * k`. -/
def H2 : Prop :=
  ∀ k n : ℕ, k + 1 ≤ n →
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 →
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → (n - i).factorization p = 0)

/-- Base-`p` upper-half digit-to-carry injection for cofactors `1 ≤ q`. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → 1 ≤ q →
    ((Finset.range (Nat.log p q + 1)).filter (fun r => p ≤ 2 * ((q / p ^ r) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card

/-- Remaining large-prime cofactor upper-half digit core on the Catalan-primorial progression. -/
def H4 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 k hk5
  obtain ⟨n, hnk, hdiv, hbig⟩ := h4 k hk5
  obtain ⟨hsmall, hmid⟩ := h2 k n hnk hdiv
  refine ⟨n, hnk, ?_, ?_, ?_⟩
  · intro p hp hpk
    rw [h1 p n hp]
    exact hsmall p hp hpk
  · intro p hp hpk hp2k i hik
    rw [hmid p hp hpk hp2k i hik]
    exact Nat.zero_le _
  · intro p hp h2kp i hik hpi
    have hq_pos : 1 ≤ (n - i) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpi) hp.pos
    exact (hbig p hp h2kp i hik hpi).trans (h3 p ((n - i) / p) hp hq_pos)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4

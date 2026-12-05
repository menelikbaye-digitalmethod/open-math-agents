import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

/-!
# Cofactor Valuation Lifting & Legendre Quotient-Difference Reduction (`R3`) for `Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H2`

We reduce the split valuation criterion into three distinct unconditional lemmas:
1. (`H1`) Factorial-square small-prime elimination: `(k + 1)! ^ 2 ∣ n + 1` discharges the
   entire small-prime (`p ≤ k + 1`) valuation inequality unconditionally.
2. (`H2`) Cofactor central-binomial valuation lifting: whenever `p ∣ n - i` (`i < p`, `i ≤ n`),
   `((n - i) / p).centralBinom.factorization p ≤ n.centralBinom.factorization p`.
3. (`H3`) Legendre quotient-difference sum on `q` is bounded by `q.centralBinom.factorization p`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3

open Finset

/-- Factorial-square small-prime elimination (`p ≤ k + 1`). -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → (k + 1).factorial ^ 2 ∣ n + 1 → p.Prime → p ≤ k + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p

/-- Cofactor central-binomial valuation lifting: carries of `(n - i) / p` lift to carries of `n`. -/
def H2 : Prop :=
  ∀ p n i : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    (Nat.centralBinom ((n - i) / p)).factorization p ≤ (Nat.centralBinom n).factorization p

/-- Legendre quotient-difference sum lower-bounds `(Nat.centralBinom q).factorization p`. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * q)), ((2 * q) / p ^ j - 2 * (q / p ^ j)) ≤
      (Nat.centralBinom q).factorization p

/-- Open core: factorial-square aligned `n > k` with large-prime cofactor Legendre sums. -/
def H4 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      let q := (n - i) / p
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * q)), ((2 * q) / p ^ j - 2 * (q / p ^ j))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨n, hkn, hfac, hlarge⟩ := h4 k
  refine ⟨n, hkn, fun p hp hpk => h1 k n p hkn hfac hp hpk, fun p hp hkp i hik => ?_⟩
  by_cases hpdvd : p ∣ n - i
  · exact (hlarge p hp hkp i hik hpdvd).trans
      ((h3 p ((n - i) / p) hp).trans (h2 p n i hp (by omega) (by omega) hpdvd))
  · rw [padicValNat.eq_zero_of_not_dvd hpdvd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3

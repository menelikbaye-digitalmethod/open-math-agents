import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

/-!
On the ordinary factorial progression the lower primes have no binomial-factor
excess, except possibly at the one index j=p for a prime K/2<p≤K.
The Catalan divisibility (n+1) ∣ C(2n,n) covers the factorial contribution.
This leaves a progression condition involving only genuinely exceptional upper-half
primes in addition to the large-prime condition of the parent.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2

open Finset

/-- Exact demand of the whole interval at every prime dividing K!. -/
def H1 : Prop :=
  ∀ K n p : ℕ, p.Prime → p ≤ K → K ≤ n → K.factorial ∣ n + 1 →
    ∑ i ∈ range K, padicValNat p (n - i) =
      K.factorial.factorization p +
        (if K < 2 * p then ((n + 1) / p - 1).factorization p else 0)

/-- Multipliers on the ordinary factorial progression whose exceptional upper-half
prime factors and whose large prime factors have their exact demand paid. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (k + 1).factorial ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → k + 1 < 2 * p → p ^ 2 ∣ n + 1 - p →
      (k + 1).factorial.factorization p + ((n + 1) / p - 1).factorization p ≤
        n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ n.centralBinom.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H2 := by
  intro classify residual k
  obtain ⟨n, hk, hd, hedge, hlarge⟩ := residual k
  refine ⟨n, hk, ?_, hlarge⟩
  intro p hp hpk
  rw [classify (k + 1) n p hp hpk (by omega) hd]
  have paid : (k + 1).factorial.factorization p ≤ n.centralBinom.factorization p :=
    ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.centralBinom_ne_zero _)).2
      (hd.trans (Nat.succ_dvd_centralBinom n))) p
  by_cases upper : k + 1 < 2 * p
  · rw [if_pos upper]
    by_cases extra : p ∣ (n + 1) / p - 1
    · have hdvd : p ∣ n + 1 := (Nat.dvd_factorial hp.pos hpk).trans hd
      have heq : n + 1 - p = p * ((n + 1) / p - 1) := by
        rw [Nat.mul_sub, mul_one, Nat.mul_comm p, Nat.div_mul_cancel hdvd]
      apply hedge p hp hpk upper
      rw [heq, pow_two]
      exact Nat.mul_dvd_mul_left p extra
    · simpa [Nat.factorization_eq_zero_of_not_dvd extra] using paid
  · simpa [upper] using paid

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2

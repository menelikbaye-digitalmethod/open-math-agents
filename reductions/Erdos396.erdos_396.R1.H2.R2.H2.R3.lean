import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2
import Mathlib

/-!
# Legendre Quotient-Difference Sum Reduction on `Icc 1 (Nat.log p (2 * n))` (`R1.H2.R2.H2.R3`)

Replaces the base-`p` remainder filter count on `Finset.Icc 1 (Nat.log p (2 * n))` by
Legendre's floor-quotient difference sum `∑_{j=1}^{⌊log_p(2n)⌋} (⌊2n / p^j⌋ - 2⌊n / p^j⌋)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3

open Finset

/-- Legendre floor-quotient difference sum lower-bounds the `Icc 1 (Nat.log p (2 * n))` carry count. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Solvability of the small-prime and large-prime Legendre quotient-difference bounds for `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

lemma le_trans_nat {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Nat.le_trans h1 h2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2.H2 := by
  intro h1 h2 k hk5
  obtain ⟨n, hnk, hsmall, hlarge⟩ := h2 k hk5
  refine ⟨n, hnk, fun p hp hpk => ?_, fun p hp hpk i hi => ?_⟩
  · exact le_trans_nat (hsmall p hp hpk) (h1 p n hp)
  · exact le_trans_nat (hlarge p hp hpk i hi) (h1 p n hp)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3

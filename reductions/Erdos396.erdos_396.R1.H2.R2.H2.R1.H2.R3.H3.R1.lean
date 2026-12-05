import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Erdős 396, step `R1.H2.R2.H2.R1.H2.R3.H3`: peel one factor `p` off the large-prime valuation

The step is the statement of `R1.H2.R2.H2.R1.H2` under two extra premises (which it does not
need). In its third clause a prime `p > 2 * k` divides `n - i` (`i ≤ k`), and the valuation
`(n - i).factorization p` must be at most the Kummer carry count of the quotient `(n - i) / p`.

* `H1` (a lemma, proved in a companion pull request): for a prime `p` and `0 < m` with `p ∣ m`,
  `m.factorization p = (m / p).factorization p + 1`.
* `H2` (the remaining core): the statement with the third clause stated for the quotient alone:
  `((n - i) / p).factorization p + 1` is at most the carry count of `(n - i) / p`.

Since `n ≥ k + 1 > i`, `n - i > 0`, so `H1` applies; `main` ignores the two premises of the step.
The same lemma is used in the companion reduction `R1.H2.R2.H2.R1.H2.R4` of the parent step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1

open Finset
open scoped BigOperators

/-- Dividing out one factor `p` lowers the `p`-adic valuation by exactly one. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 0 < m → p ∣ m → m.factorization p = (m / p).factorization p + 1

/-- The statement with the large-prime clause read on the quotient `(n - i) / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2 _ _ k hk5
  obtain ⟨n, hnk, hsmall, hmid, hbig⟩ := h2 k hk5
  refine ⟨n, hnk, hsmall, hmid, fun p hp hpk i hi hdvd => ?_⟩
  rw [h1 p (n - i) hp (by omega) hdvd]
  exact hbig p hp hpk i hi hdvd

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Erdős 396, step `R1.H2.R2.H2.R1.H2.R4.H2`: the quotient clause through the central binomial

The step asks for `n ≥ k + 1` satisfying three clauses. In the third, for a prime `p > 2 * k`
dividing `n - i` (`i ≤ k`), with `c = (n - i) / p`, the number `c.factorization p + 1` must be at
most the Kummer carry count of `c`: the number of `j ∈ [1, log_p (2 c)]` with
`p ^ j ≤ 2 * (c % p ^ j)`.

* `H1` (Kummer, via `Nat.factorization_choose'`; proved in a companion pull request): the
  valuation `c.centralBinom.factorization p` is at most that carry count (in fact equal).
* `H2` (the remaining core): the step with the third clause stated as
  `c.factorization p + 1 ≤ c.centralBinom.factorization p`. The first two clauses are unchanged.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1

/-- Kummer: the valuation of `centralBinom m` at `p` is at most the carry count of `m + m`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → m.centralBinom.factorization p ≤
    ((Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card

/-- The step with the quotient clause stated through `centralBinom ((n - i) / p)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤ ((n - i) / p).centralBinom.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 k hk5
  obtain ⟨n, hnk, hsmall, hmid, hbig⟩ := h2 k hk5
  exact ⟨n, hnk, hsmall, hmid, fun p hp hpk i hi hdvd =>
    (hbig p hp hpk i hi hdvd).trans (h1 p _ hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1

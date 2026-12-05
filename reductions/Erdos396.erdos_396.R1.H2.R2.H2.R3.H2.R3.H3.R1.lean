import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
# Erdős 396, step `R1.H2.R2.H2.R3.H2.R3.H3`: only the factors divisible by `p` matter

The step is the statement of `R1.H2.R2.H2.R3.H2` under two extra premises (which it does not
need). Its large-prime clause bounds `(n - i).factorization p` for every prime `p > k + 1` and
every `i ≤ k`.

* `H1` (a lemma, proved in a companion pull request): if `p` does not divide `m`, then
  `m.factorization p = 0`.
* `H2` (the remaining core): the statement with the large-prime clause asked only for the factors
  `n - i` that `p` divides; the other factors have valuation `0` by `H1`.

Given `H1`, `H2` is equivalent to the statement; `main` ignores the two premises of the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1

open Finset
open scoped BigOperators

/-- A prime that does not divide `m` does not occur in its factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → ¬ p ∣ m → m.factorization p = 0

/-- The statement with the large-prime clause restricted to the factors divisible by `p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3.H3 := by
  intro h1 h2 _ _ k hk5
  obtain ⟨n, hnk, hA, hB⟩ := h2 k hk5
  refine ⟨n, hnk, hA, fun p hp hpk i hi => ?_⟩
  by_cases hd : p ∣ n - i
  · exact hB p hp hpk i hi hd
  · rw [h1 p _ hp hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R1

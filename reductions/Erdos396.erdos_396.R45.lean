import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R45 of Erdős Problem 396

/-!
# De Polignac Floor-Sum Difference Representation and Binary Step Bounds (`R45`)

We reduce Erdős Problem 396 via **De Polignac's 1849 floor-sum difference representation** of both
`(n.centralBinom).factorization p` and `(n.descFactorial (k + 1)).factorization p`, together with
**exact binary step bounds (`∈ {0, 1}`)** across scales `j ≥ 1`:

1. **De Polignac Floor-Sum Laws & Binary Step Bounds (`H1`)**:
   for every prime `p` and all `k < n`:
   - **(De Polignac Central-Binomial Floor-Step Sum & Binary Indicator)**:
     `(n.centralBinom).factorization p = ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))`,
     where for every `j ≥ 1`,
     `(2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0`;
   - **(De Polignac Falling-Factorial Window-Jump Sum & Binary Jump Ceiling)**:
     `(n.descFactorial (k + 1)).factorization p = ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j)`,
     where for every `j ≥ 1` with `k + 1 < p ^ j`, `n / p ^ j - (n - (k + 1)) / p ^ j ≤ 1`;
   - **(Exact Floor-Sum Divisibility Equivalence)**:
     `n.descFactorial (k + 1) ∣ n.centralBinom` holds **if and only if** for every prime
     `p ∣ n.descFactorial (k + 1)`,
     `∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤ ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.
2. **De Polignac Floor-Sum Core (`main`)**:
   via `H1`, `Erdos396.erdos_396` reduces directly to De Polignac's floor-difference dominance across
   prime divisors.
-/

namespace OMA.R_Erdos396_erdos_396_R45

open Finset
open scoped BigOperators

/-- De Polignac's 1849 floor-sum difference formulas for `n.centralBinom` and
`n.descFactorial (k + 1)`, exact binary step bounds, and floor-sum divisibility equivalence. -/
def H1 : Prop :=
  (∀ p k n : ℕ, p.Prime → k < n →
    (∀ j : ℕ, 1 ≤ j →
      (2 * n) / p ^ j - 2 * (n / p ^ j) = (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) ∧
      (k + 1 < p ^ j → n / p ^ j - (n - (k + 1)) / p ^ j ≤ 1)) ∧
    (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ∧
    (n.descFactorial (k + 1)).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
          ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))))

/-- Core: existence of `n > k` satisfying De Polignac's floor-sum inequality at every prime divisor
of `n.descFactorial (k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_iff⟩ h2 k
  obtain ⟨n, hkn, hcond⟩ := h2 k
  exact ⟨n, (h_iff k n hkn).mpr hcond⟩

end OMA.R_Erdos396_erdos_396_R45

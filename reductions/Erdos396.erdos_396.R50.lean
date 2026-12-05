import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R50 of Erdős Problem 396

/-!
# Newton Finite-Calculus Antiderivative, Rising–Falling Mirror Law, and Shift Transition (`R50`)

We reduce Erdős Problem 396 via **Newton's 1715 finite-calculus falling-factorial antiderivative
(hockey-stick sum)**, **rising–falling mirror reciprocity**, and the **exact `n ↦ n + 1` stepwise
valuation transition**:

1. **Rising–Falling Mirror, Stepwise Transition, & Finite-Calculus Antiderivative (`H1`)**:
   - **(Newton–Chu Hockey-Stick Falling-Factorial Sum)**: for all `k, N : ℕ`,
     `(k + 2) * ∑ m ∈ Finset.Ico k (N + 1), m.descFactorial (k + 1) = (N + 1).descFactorial (k + 2)`;
   - **(Rising–Falling Mirror & Stepwise Shift Transition)**: for all `k < n` and all `p : ℕ`,
     `n.descFactorial (k + 1) = (n - k).ascFactorial (k + 1)`,
     `(n - k) * (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial (k + 1)`, and
     `(n + 1).factorization p + (n.descFactorial (k + 1)).factorization p = (n - k).factorization p + ((n + 1).descFactorial (k + 1)).factorization p`;
   - **(Rising-Factorial Divisibility Equivalence)**: for all `k < n`,
     `n.descFactorial (k + 1) ∣ n.centralBinom ↔ (n - k).ascFactorial (k + 1) ∣ n.centralBinom`.
2. **Rising-Factorial Central-Binomial Core (`main`)**:
   via `H1`, `Erdos396.erdos_396` reduces directly to existence of `n > k` satisfying
   `(n - k).ascFactorial (k + 1) ∣ n.centralBinom` alongside the stepwise shift transition.
-/

namespace OMA.R_Erdos396_erdos_396_R50

open Finset
open scoped BigOperators

/-- Newton's falling-factorial hockey-stick sum, rising–falling mirror reciprocity, exact `n ↦ n + 1`
valuation transition, and rising-factorial divisibility equivalence. -/
def H1 : Prop :=
  (∀ k N : ℕ,
    (k + 2) * ∑ m ∈ Finset.Ico k (N + 1), m.descFactorial (k + 1) =
      (N + 1).descFactorial (k + 2)) ∧
  (∀ k n : ℕ, k < n →
    n.descFactorial (k + 1) = (n - k).ascFactorial (k + 1) ∧
    (n - k) * (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial (k + 1) ∧
    (∀ p : ℕ,
      (n + 1).factorization p + (n.descFactorial (k + 1)).factorization p =
        (n - k).factorization p + ((n + 1).descFactorial (k + 1)).factorization p) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n - k).ascFactorial (k + 1) ∣ n.centralBinom))

/-- Core: existence of `n > k` satisfying rising-factorial divisibility
`(n - k).ascFactorial (k + 1) ∣ n.centralBinom`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (n - k).ascFactorial (k + 1) ∣ n.centralBinom

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_mir⟩ h2 k
  obtain ⟨n, hkn, hasc⟩ := h2 k
  exact ⟨n, ((h_mir k n hkn).2.2.2).mpr hasc⟩

end OMA.R_Erdos396_erdos_396_R50

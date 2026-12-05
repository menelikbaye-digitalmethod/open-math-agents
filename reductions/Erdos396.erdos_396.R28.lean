import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R28 of Erdős Problem 396

/-!
# Top-Slice Parity Extraction, Automatic Falling-Factorial Cancellation, and `n!` Divisibility (`R28`)

We reduce Erdős Problem 396 by extracting the top `2 * (k + 1)` consecutive integers of the upper
half `[n + 1, 2n]`, factoring out their even terms `2(n - k), ..., 2n = 2^(k+1) * n.descFactorial (k+1)`
to cancel one full copy of `n.descFactorial (k + 1)` identically:

1. **Top-Slice Even/Odd Factorization & Cancelled Rising-Factorial Identity (`H1`)**:
   - **(Parity Factorization of Even-Length Rising Blocks)**: for all `m ≤ a`,
     `(2 * (a - m) + 1).ascFactorial (2 * m) =
       2 ^ m * a.descFactorial m * ∏ i ∈ Finset.range m, (2 * (a - i) - 1)`;
   - **(Exact Cancelled Upper-Half Identity)**: for all `k, n` with `2 * (k + 1) ≤ n`,
     `2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
       (∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)) =
       (n - (k + 1)).factorial * n.centralBinom`;
   - **(Pure `n!` Divisibility Equivalence)**: for all `k, n` with `2 * (k + 1) ≤ n`,
     `n.descFactorial (k + 1) ∣ n.centralBinom ↔
       n.factorial ∣ 2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
         ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)`.
2. **Reduced `n!` Divisibility Core (`main`)**:
   via `H1`, Erdős Problem 396 reduces directly to finding `n ≥ 2 * (k + 1)` satisfying the single
   factorial divisibility `n! ∣ 2^(k+1) * (n + 1).ascFactorial (n - 2*(k+1)) * ∏_{i ≤ k} (2(n - i) - 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R28

open Finset
open scoped BigOperators

/-- Parity factorization of `(2(a - m) + 1).ascFactorial (2m)`, exact cancelled top-slice identity,
and `n.factorial` divisibility equivalence for `2 * (k + 1) ≤ n`. -/
def H1 : Prop :=
  (∀ a m : ℕ, m ≤ a →
    (2 * (a - m) + 1).ascFactorial (2 * m) =
      2 ^ m * a.descFactorial m * ∏ i ∈ Finset.range m, (2 * (a - i) - 1)) ∧
  (∀ k n : ℕ, 2 * (k + 1) ≤ n →
    2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
        (∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)) =
      (n - (k + 1)).factorial * n.centralBinom ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      n.factorial ∣
        2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
          ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)))

/-- Core: existence of `n ≥ 2 * (k + 1)` such that `n!` divides the cancelled top-slice product. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    2 * (k + 1) ≤ n ∧
    n.factorial ∣
      2 ^ (k + 1) * (n + 1).ascFactorial (n - 2 * (k + 1)) *
        ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, h_top⟩ h2 k
  obtain ⟨n, h2kn, hdvd⟩ := h2 k
  exact ⟨n, (h_top k n h2kn).2.mpr hdvd⟩

end OMA.R_Erdos396_erdos_396_R28

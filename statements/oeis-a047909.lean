import Mathlib

/-!
# A047909: sequences with n copies each of 1..k and longest increasing subsequence of length k

Source: https://oeis.org/A047909
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`h(n, k)` is the number of sequences with `n` copies each of `1, 2, …, k` and longest increasing
subsequence of length `k` (`n, k ≥ 1`); the array is read by antidiagonals, row index `n`.

The entry conjectures:
1. column `k > 1` (fixed `k`, `n → ∞`): `h(n, k) ~ k^(k n + 1/2) / (2 π n)^((k-1)/2)`;
2. row `n > 1` (fixed `n`, `k → ∞`): `h(n, k) ~ sqrt(n) (n^n/(n-1)!)^k k^((n-1) k) / exp((n-1)(k+1))`.
This file states both (as a conjunction). In the entry's second sentence the fixed row index is
called `k` and the variable `n`; we use the array's own names `h(n, k)`.

Formalized: values are `0, …, k-1`; increasing means strictly increasing, so a longest increasing
subsequence has length `k` exactly when `0, 1, …, k-1` occur in this order as a subsequence. `~`
is `Asymptotics.IsEquivalent` along `atTop`.
-/

namespace OMA.S_oeis_a047909

open Asymptotics Filter

/-- `h(n, k)`. -/
noncomputable def h (n k : ℕ) : ℕ :=
  Nat.card {f : Fin (n * k) → Fin k //
    (∀ v : Fin k, (Finset.univ.filter fun i => f i = v).card = n) ∧
    ∃ g : Fin k → Fin (n * k), StrictMono g ∧ ∀ j, f (g j) = j}

theorem main :
    (∀ k : ℕ, 1 < k →
      IsEquivalent atTop (fun n : ℕ => (h n k : ℝ))
        (fun n : ℕ => (k : ℝ) ^ ((k * n : ℝ) + 1 / 2) / (2 * Real.pi * n) ^ (((k : ℝ) - 1) / 2))) ∧
    (∀ n : ℕ, 1 < n →
      IsEquivalent atTop (fun k : ℕ => (h n k : ℝ))
        (fun k : ℕ => Real.sqrt n * ((n : ℝ) ^ n / (n - 1).factorial) ^ k *
          (k : ℝ) ^ ((n - 1) * k) / Real.exp (((n : ℝ) - 1) * (k + 1)))) := by
  sorry

end OMA.S_oeis_a047909

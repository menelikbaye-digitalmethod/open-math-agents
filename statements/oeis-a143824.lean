import Mathlib

/-!
# A143824 — Erdős's upper bound conjecture for dense Sidon sets

Source: https://oeis.org/A143824
Credit: @trnorga

`a n` is the size of the largest subset of `{1, 2, …, n}` all of whose pairwise differences are
distinct, i.e. the largest dense Sidon set (equivalently Golomb-ruler) inside `{1, …, n}`.
OEIS A143824 records the conjecture of Erdős that, for every `ε > 0`, eventually
`a n < sqrt n + ε * n ^ ε`. The theorem `main` below states exactly this.

Note that the explicit bound `a n < sqrt n + 0.998 * n ^ (1/4)` of Balogh–Füredi–Roy is a
theorem, but it only gives the conjecture for exponents `ε ≥ 1/4`; the cases `0 < ε < 1/4`
remain open.
-/

namespace OMA.S_oeis_a143824

/-- A finite set of naturals is a Sidon set when all of its pairwise differences are distinct:
`a < b` and `c < d` in `s` with `b - a = d - c` force `a = c` and `b = d`. -/
def IsSidonSet (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, a < b → c < d → b - a = d - c → a = c ∧ b = d

/-- The size of the largest subset of `{1, 2, …, n}` whose pairwise differences are all distinct
(OEIS A143824, offset 0: this definition gives `a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).powerset.filter (fun s => IsSidonSet s)).sup Finset.card

/-- Erdős's conjecture (OEIS A143824): for every `ε > 0` the largest dense Sidon set in
`{1, …, n}` has size below `sqrt n + ε * n ^ ε` for all sufficiently large `n`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (a n : ℝ) < Real.sqrt (n : ℝ) + ε * (n : ℝ) ^ ε := by
  sorry

end OMA.S_oeis_a143824

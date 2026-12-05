import Mathlib

/-!
# Inclusion-preserving bijections between k-subsets and (n-k)-subsets

For an `n`-element set `S` the question asks how many bijections `f` from the `k`-subsets of `S`
to the `(n-k)`-subsets of `S` satisfy `x ⊆ f x` (for `k ≤ n/2`). It remarks that for `k = 1`
the answer is the number of derangements of order `n`. Formalized here: this remark checked for
the first sizes `n = 3, 4, 5` with `k = 1` (the count of such bijections equals Mathlib's
`numDerangements n`); the case `n = 2k + 1` with `k ≥ 2` and the general count are not covered.

Source: https://mathoverflow.net/questions/262194
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_262194

/-- The `k`-element subsets of `Fin n`. -/
abbrev Lev (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- The number of bijections `f` from `k`-subsets to `(n-k)`-subsets with `x ⊆ f x`. -/
def cnt (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Lev n k ≃ Lev n (n - k) => ∀ x : Lev n k, x.1 ⊆ (f x).1)).card

theorem main : cnt 3 1 = numDerangements 3 ∧ cnt 4 1 = numDerangements 4 ∧
    cnt 5 1 = numDerangements 5 := by sorry

end OMA.S_mo_262194

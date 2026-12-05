import Mathlib.Data.Fin.Basic

/-!
# Existence of a Skolem sequence of quadruplets

Source: https://mathoverflow.net/questions/99012

A Skolem sequence of multiplicity `s` (here `s = 4`, quadruplets) and order `n` is a sequence of
length `4 * n` over `{1, ..., n}` such that each integer `k ∈ {1, ..., n}` appears four times at
evenly spaced positions `p, p + k, p + 2k, p + 3k` (equivalently, consecutive occurrences of `k`
have `k - 1` entries between them).

The source notes that Langford sequences of quadruplets (where consecutive occurrences of `k` have
`k` entries between them, i.e., spacing `k + 1`) are known to exist for `n = 24`, and asks whether
Skolem sequences of quadruplets exist. Excluding the trivial order `n = 1` sequence `(1, 1, 1, 1)`,
the answer is yes: shifting every entry of a Langford sequence of quadruplets of order `24` by `+1`
(so differences become `2, 3, ..., 25`) and prepending `(1, 1, 1, 1)` produces an explicit Skolem
sequence of quadruplets of order `n = 25` (length `100`).

Conventions:
* Positions are `0`-indexed via `Fin (4 * n)`.
* We require `2 ≤ n` to exclude the trivial `n = 1` sequence `(1, 1, 1, 1)`.
-/

namespace OMA.S_mo_99012

/-- A sequence `s : Fin (4 * n) → ℕ` is a Skolem sequence of quadruplets of order `n` if every
entry lies in `{1, ..., n}` and, for each `k ∈ {1, ..., n}`, the set of indices `i` with `s i = k`
is a 4-term arithmetic progression `p, p + k, p + 2 * k, p + 3 * k` inside `{0, ..., 4 * n - 1}`. -/
def IsSkolemQuadruplet (n : ℕ) (s : Fin (4 * n) → ℕ) : Prop :=
  (∀ i : Fin (4 * n), 1 ≤ s i ∧ s i ≤ n) ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ n →
    ∃ p : ℕ, p + 3 * k < 4 * n ∧
      ∀ i : Fin (4 * n),
        s i = k ↔ (i.val = p ∨ i.val = p + k ∨ i.val = p + 2 * k ∨ i.val = p + 3 * k)

/-- There exists a nontrivial (`n ≥ 2`) Skolem sequence of quadruplets. -/
theorem main :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ s : Fin (4 * n) → ℕ, IsSkolemQuadruplet n s := by
  sorry

end OMA.S_mo_99012

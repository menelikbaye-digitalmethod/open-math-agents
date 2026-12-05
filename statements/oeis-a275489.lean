import Mathlib

/-!
# OEIS A275489: Longest run of consecutive integers covered by APs with differences 3, 5, ..., 2n+1

Source: https://oeis.org/A275489
Credit: Sudharsan Rajendiran

A275489(n) is the largest number of consecutive integers that can be covered by `n` arithmetic
progressions with differences `2i+1`, `1 <= i <= n` (one progression for each difference); offset 1,
data `1, 2, 4, 6, 10, 13, ...`. Erdos and Selfridge conjectured that there is no covering system whose
moduli are distinct odd integers `> 1`; as noted in the entry, this is equivalent to saying that
`a(n)` is finite for all `n`. We state this form: for every `n`, the set of lengths of runs of
consecutive integers that can be so covered is bounded above.

Conventions: the progression with difference `2i+1` is indexed by `i : Fin n` (so its difference is
`2 * i.val + 3`, running over `3, 5, ..., 2n+1`) and is the residue class of `r i` modulo that
difference, with `r i : ℤ` arbitrary. A run of length `L` is `{s, s+1, ..., s+L-1} ⊆ ℤ`.
-/

namespace OMA.S_oeis_a275489

/-- The progressions `x == r i (mod 2i+3)`, `i : Fin n`, cover the `L` consecutive integers
`s, s+1, ..., s+L-1`. -/
def Covers (n : ℕ) (r : Fin n → ℤ) (s : ℤ) (L : ℕ) : Prop :=
  ∀ x ∈ Finset.Ico s (s + L), ∃ i : Fin n, x ≡ r i [ZMOD (2 * (i.val : ℤ) + 3)]

/-- The set of run lengths that can be covered using differences `3, 5, ..., 2n+1`;
A275489(n) is its supremum. -/
def runLengths (n : ℕ) : Set ℕ :=
  {L | ∃ r : Fin n → ℤ, ∃ s : ℤ, Covers n r s L}

theorem main : ∀ n : ℕ, BddAbove (runLengths n) := by
  sorry

end OMA.S_oeis_a275489

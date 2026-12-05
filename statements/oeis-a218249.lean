import Mathlib

/-!
# A218249: Difference sequence of A219096.

Source: https://oeis.org/A218249
Credit: @MBMMurad

A219096 lists the indices of the primes `p` such that the next two larger primes are `p + 6` and
`p + 12`, and A218249 is its difference sequence. Conjecture (stated in A218249): "Every positive
integer except 2 occurs infinitely many times."

Formalization notes:
* `IsStart j` says that the primes with 0-based indices `j, j + 1, j + 2` are `q, q + 6, q + 12`.
  A219096 uses 1-based indices (`prime(1) = 2`), i.e. it lists `j + 1` for these `j`; the shift does
  not change the differences, so the values of A218249 are the gaps between consecutive `j` with
  `IsStart j`. For example `j = 14` (the primes 47, 53, 59) and `j = 35` (151, 157, 163) give
  A219096(1) = 15, A219096(2) = 36 and A218249(1) = 21.
* "`d` occurs infinitely many times" says that infinitely many `j` with `IsStart j` have
  `IsStart (j + d)` and no `IsStart i` for `j < i < j + d`. (This also forces A219096 to be
  infinite.) The value 2 is excluded by the entry, and indeed it never occurs: starts at `j` and
  `j + 2` force a start at `j + 1`.
-/

namespace OMA.S_oeis_a218249

/-- The primes with 0-based indices `j, j + 1, j + 2` are `q, q + 6, q + 12`. -/
def IsStart (j : ℕ) : Prop :=
  Nat.nth Nat.Prime (j + 1) = Nat.nth Nat.Prime j + 6 ∧
    Nat.nth Nat.Prime (j + 2) = Nat.nth Nat.Prime j + 12

/-- Every positive integer other than 2 is infinitely often a gap between consecutive starts. -/
theorem main :
    ∀ d : ℕ, 0 < d → d ≠ 2 →
      {j : ℕ | IsStart j ∧ IsStart (j + d) ∧ ∀ i, j < i → i < j + d → ¬ IsStart i}.Infinite := by
  sorry

end OMA.S_oeis_a218249

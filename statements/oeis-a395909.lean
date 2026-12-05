import Mathlib

/-!
# OEIS A395909: optimal rulers and Wichmann rulers

Source: https://oeis.org/A395909
Credit: Sudharsan Rajendiran

A395909 lists, for each `n`, the marks of the lexicographically earliest `n`-mark optimal ruler.
A ruler of length `L` is a set of marks in `[0, L]` containing `0` and `L`; it is complete when every
distance `1, ..., L` is the difference of two marks; it is perfect when it is complete and no
complete ruler of the same length has fewer marks; it is optimal when it is perfect and no perfect
ruler with the same number of segments has a greater length. The entry records Peter Luschny's
conjecture that an optimal ruler with more than 13 segments is either a Wichmann ruler or the
mirror image of a Wichmann ruler.

Conventions: the number of segments of a ruler is its number of marks minus one. The Wichmann ruler
`W(r, s)` (`r, s ≥ 0`) has the segment lengths `1` (`r` times), `r + 1` (once), `2r + 1` (`r` times),
`4r + 3` (`s` times), `2r + 2` (`r + 1` times), `1` (`r` times), read from `0`; its marks are the
partial sums. The mirror image of a ruler `M` of length `L` is `{L - x | x ∈ M}`.
-/

namespace OMA.S_oeis_a395909

/-- `M` is a complete ruler of length `L`. -/
def IsComplete (L : ℕ) (M : Finset ℕ) : Prop :=
  0 ∈ M ∧ L ∈ M ∧ (∀ x ∈ M, x ≤ L) ∧ ∀ d ∈ Finset.Icc 1 L, ∃ a ∈ M, ∃ b ∈ M, a + d = b

/-- `M` is a perfect ruler of length `L`. -/
def IsPerfect (L : ℕ) (M : Finset ℕ) : Prop :=
  IsComplete L M ∧ ∀ M' : Finset ℕ, IsComplete L M' → M.card ≤ M'.card

/-- `M` is an optimal ruler of length `L`. -/
def IsOptimal (L : ℕ) (M : Finset ℕ) : Prop :=
  IsPerfect L M ∧ ∀ L' > L, ∀ M' : Finset ℕ, IsPerfect L' M' → M'.card ≠ M.card

/-- The segment lengths of the Wichmann ruler `W(r, s)`. -/
def wichSegs (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++ [r + 1] ++ List.replicate r (2 * r + 1) ++ List.replicate s (4 * r + 3) ++
    List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1

/-- The marks of the ruler with segment lengths `l`: all partial sums of `l`. -/
def marksOf (l : List ℕ) : Finset ℕ :=
  ((List.range (l.length + 1)).map fun i => (l.take i).sum).toFinset

theorem main : ∀ (L : ℕ) (M : Finset ℕ), IsOptimal L M → 13 < M.card - 1 →
    ∃ r s : ℕ, M = marksOf (wichSegs r s) ∨ M = (marksOf (wichSegs r s)).image (fun x => L - x) := by
  sorry

end OMA.S_oeis_a395909

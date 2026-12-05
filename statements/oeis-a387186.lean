import Mathlib

/-!
# OEIS A387186: dominance of adjacent top factorials

[Source](https://oeis.org/A387186)
[Companion sequence](https://oeis.org/A388851)
[Precise asymptotic conjecture, equation (1.5)](https://arxiv.org/abs/2603.27990)

The conjecture compares two counts of possible upper endpoints of a product of
three distinct factorials that is a square. In the smaller set the top
factorial arguments are consecutive, so squareness reduces to that of
`a! * k`. The two counts are conjectured to be asymptotically equivalent.
-/

namespace OMA.S_oeis_a387186

def AdjacentTop (k : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < k - 1 ∧ IsSquare (a.factorial * k)

def AnyThree (k : ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b < k ∧ IsSquare (a.factorial * b.factorial * k.factorial)

noncomputable def count (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter P).card

/-- The proportion of endpoints relative to the adjacent-top family tends to one. -/
theorem main :
    Filter.Tendsto (fun N : ℕ => (count AnyThree N : ℝ) / count AdjacentTop N)
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a387186

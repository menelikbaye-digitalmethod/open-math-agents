import Mathlib

/-!
# Descent tops and descent bottoms on 231-avoiders and 312-avoiders

Source: https://arxiv.org/abs/2306.08065 (Alexander Burstein), main result for 3-letter patterns
Credit: @marcusbuffett

A permutation of `[n] = {1, …, n}` is written in one-line notation, as a list `l` that is a
rearrangement of `1, 2, …, n`. It contains the pattern `231` if it has a subsequence `a, b, c`
with `c < a < b`, and the pattern `312` if it has a subsequence `a, b, c` with `b < c < a`;
otherwise it avoids the pattern. A descent is a pair of adjacent entries `x, y` (in this order)
with `y < x`; then `x` is a descent top and `y` a descent bottom.

The paper shows that the set of descent tops and the set of descent bottoms are jointly
equidistributed on the avoiders of `231` and on the avoiders of `312`: for every `n` and every
pair of sets `T, B`, the number of `231`-avoiders of length `n` whose descent tops form `T` and
whose descent bottoms form `B` equals the number of such `312`-avoiders.
-/

namespace OMA.S_arxiv_2306_08065

/-- `l` contains the pattern `231`: a subsequence `a, b, c` with `c < a < b`. -/
def Contains231 (l : List ℕ) : Prop :=
  ∃ a b c : ℕ, List.Sublist [a, b, c] l ∧ c < a ∧ a < b

/-- `l` contains the pattern `312`: a subsequence `a, b, c` with `b < c < a`. -/
def Contains312 (l : List ℕ) : Prop :=
  ∃ a b c : ℕ, List.Sublist [a, b, c] l ∧ b < c ∧ c < a

/-- The descent tops of `l`: entries immediately followed by a smaller entry. -/
def descentTops (l : List ℕ) : Set ℕ :=
  {x | ∃ y, List.IsInfix [x, y] l ∧ y < x}

/-- The descent bottoms of `l`: entries immediately preceded by a larger entry. -/
def descentBottoms (l : List ℕ) : Set ℕ :=
  {y | ∃ x, List.IsInfix [x, y] l ∧ y < x}

/-- The joint distribution of the descent-top set and the descent-bottom set is the same on the
`231`-avoiders and on the `312`-avoiders of length `n`. -/
theorem main : ∀ (n : ℕ) (T B : Set ℕ),
    {l : List ℕ | l.Perm (List.range' 1 n) ∧ ¬ Contains231 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard =
      {l : List ℕ | l.Perm (List.range' 1 n) ∧ ¬ Contains312 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard := by
  sorry

end OMA.S_arxiv_2306_08065

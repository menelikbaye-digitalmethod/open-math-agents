import Mathlib

/-!
# A190638: Numbers `n` with `x == y == 0 (mod n)` and `y - x = n`.

Source: https://oeis.org/A190638
Name: the numbers `n` such that, with `b = n*(2*n-1)`, the two remainders
`x = (2^(b-1) - 1) mod b` and `y = ((2*n-1)^(b-1) - 1) mod b` satisfy
`x == 0 (mod n)`, `y == 0 (mod n)`, and `y - x = n`.

Conjecture: all terms have the form `12*k + 5`.  The first 23 listed terms are
prime, and the first composite terms are `2^80 + 1` and `2^512 + 1`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The defining condition was simulated independently: all 23 listed terms satisfy
it, and the eight qualifying integers up to `200000`, namely
`5, 41, 257, 2309, 14621, 48821, 125429, 177269`, agree with the start of the
sequence.  Every qualifying integer found is congruent to `5` modulo `12`.
The body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a190638

/-- `isTerm n` says that `n` satisfies the three congruences defining
A190638, with `b = n*(2*n-1)` and the remainders taken in `[0, b)`. -/
def isTerm (n : ℕ) : Prop :=
  1 ≤ n ∧
    let b := n * (2 * n - 1)
    let x := (2 ^ (b - 1) - 1) % b
    let y := ((2 * n - 1) ^ (b - 1) - 1) % b
    x % n = 0 ∧ y % n = 0 ∧ y - x = n

/-- Conjecture: every term of the sequence has the form `12*k + 5`. -/
theorem main :
    ∀ n : ℕ, isTerm n → ∃ k : ℕ, n = 12 * k + 5 := by
  sorry

end OMA.S_oeis_a190638

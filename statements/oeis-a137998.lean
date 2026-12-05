import Mathlib
/-
# A137998: a decimal digit of 16^n in {1,2,4,8}

Source: https://oeis.org/A137998

For `n >= 1`, `a(n)` is the position, counting from the units digit,
of the least significant decimal digit of `16 ^ n` that lies in the
set `{1, 2, 4, 8}`, or `0` when no such digit occurs.  The entry
records the conjecture that `16 ^ 4 = 65536` is the only power of two
whose decimal expansion contains none of these four digits.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize the conjecture: apart from `n = 4`, every `16 ^ n`
contains at least one of the digits `1`, `2`, `4`, `8`.  We reproduced
all 105 terms of the b-file exactly and found no further exceptional
`n` up to `20000`.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a137998

theorem main :
    ∀ n : ℕ, n ≠ 4 →
      ∃ k : ℕ, (16 ^ n / 10 ^ k) % 10 = 1 ∨ (16 ^ n / 10 ^ k) % 10 = 2 ∨
        (16 ^ n / 10 ^ k) % 10 = 4 ∨ (16 ^ n / 10 ^ k) % 10 = 8 := by
  sorry

end OMA.S_oeis_a137998

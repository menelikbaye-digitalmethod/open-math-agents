import Mathlib
/-
# A278937: numbers whose cube has largest decimal digit 3

Source: https://oeis.org/A278937

The sequence lists the integers `k` such that the largest decimal digit of
`k ^ 3` is `3`, equivalently every digit is at most `3` and the digit `3`
occurs.  The first terms are 11, 101, 110, 1001, 1010, 1100, ...

Chai Wah Wu conjectures that the sequence equals A038444 (the sums of two
distinct powers of 10) together with the numbers `684917 * 10 ^ j` for
`j >= 0`; Giovanni Resta verified this up to `4.8 * 10 ^ 18`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We checked the property for all `k <= 10 ^ 8`: the solutions agree exactly
with the conjectured family, with no missing or extra term.  All 130 terms
of the b-file lie in the family.  The body remains `sorry` pending human
review.
-/
namespace OMA.S_oeis_a278937

theorem main :
    ∀ k : ℕ,
      ((∀ d ∈ Nat.digits 10 (k ^ 3), d ≤ 3) ∧
        ∃ d ∈ Nat.digits 10 (k ^ 3), d = 3) ↔
      ((∃ a b : ℕ, a < b ∧ k = 10 ^ a + 10 ^ b) ∨
        ∃ j : ℕ, k = 684917 * 10 ^ j) := by
  sorry

end OMA.S_oeis_a278937

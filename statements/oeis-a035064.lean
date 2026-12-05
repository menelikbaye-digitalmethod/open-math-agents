import Mathlib
/-
# A035064: exponents `k` such that `2 ^ k` contains no digit `9`

Source: https://oeis.org/A035064

The sequence lists those `k` whose power of two has no `9` among its
decimal digits.  The entry notes the set is probably finite and records
`2 ^ 108 = 324518553658426726783156020576256` as the conjecturally
largest power of two without a `9`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

An independent big-integer computation reproduced all 37 published
terms exactly and found no further exponent below `700`, consistent
with finiteness.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a035064

/-- `k` belongs to the sequence when no decimal digit of `2 ^ k` is `9`. -/
def noDigitNine (k : ℕ) : Prop := ∀ d ∈ Nat.digits 10 (2 ^ k), d ≠ 9

theorem main :
    Set.Finite {k : ℕ | noDigitNine k} := by
  sorry

end OMA.S_oeis_a035064

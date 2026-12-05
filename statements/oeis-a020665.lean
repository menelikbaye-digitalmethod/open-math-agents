import Mathlib
/-
# A020665: zeroless powers

Source: https://oeis.org/A020665

The entry `a(n)` records the conjectured maximal exponent `k` for
which the decimal expansion of `n ^ k` contains no digit `0`.  The
underlying conjecture is that for every `n > 1` only finitely many
exponents produce a zeroless power.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the finiteness assertion.  An independent big-integer scan
reproduced all `199` published values for `n <= 200` (searching
exponents up to `400`).  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a020665

/-- The powers `n ^ k` whose decimal expansion contains no digit `0`. -/
def zerolessPower (n k : ℕ) : Prop := ∀ d ∈ Nat.digits 10 (n ^ k), d ≠ 0

theorem main :
    ∀ n : ℕ, 1 < n → Set.Finite {k : ℕ | zerolessPower n k} := by
  sorry

end OMA.S_oeis_a020665

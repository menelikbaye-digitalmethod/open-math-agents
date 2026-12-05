import Mathlib

/-!
# OEIS A144812: ideal digital mean beyond base seven

Source: https://oeis.org/A144812
Credit: Reikku Kulon

The sequence consists of positive integers whose ordinary base-`b` digits have
arithmetic mean `(b - 1) / 2` for every base `b` from two through seven. The comments
conjecture that the analogous set through base eight is either empty or infinite,
and that if it is nonempty then the analogous set through base ten is nonempty.
-/

namespace OMA.S_oeis_a144812

/-- `n` has ideal digital mean simultaneously in bases `2, ..., B`. -/
def IdealThrough (B n : ℕ) : Prop :=
  0 < n ∧ ∀ b : ℕ, 2 ≤ b → b ≤ B →
    let digits := Nat.digits b n
    2 * digits.sum = (b - 1) * digits.length

/-- A single example through base eight implies infinitude and an example through base ten. -/
theorem main : (∃ n : ℕ, IdealThrough 8 n) →
    Set.Infinite {n : ℕ | IdealThrough 8 n} ∧ (∃ n : ℕ, IdealThrough 10 n) := by
  sorry

end OMA.S_oeis_a144812

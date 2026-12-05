import Mathlib

/-!
# OEIS A139003: reaching n from 3 with factorials and floor of square roots

Source: https://oeis.org/A139003
Credit: Sudharsan Rajendiran

A139003(n) is the number of operations `x -> x!` or `x -> floor(sqrt(x))` needed to get `n`,
starting with 3 (with `a(n) = -1` if `n` cannot be obtained). Knuth conjectured that every
positive integer can be obtained in this way starting from 4 (that is A139004); the entry
(M. F. Hasler) states that this seems also to be true using 3 as the starting value. We state this
variant for the starting value 3, which is the conjecture specific to this entry.

Conventions: one step is `x -> Nat.factorial x` or `x -> Nat.sqrt x` (the floor of the square
root) on natural numbers; `n` is obtainable when it is reachable from 3 by finitely many steps
(`Relation.ReflTransGen`).
-/

namespace OMA.S_oeis_a139003

/-- One operation: `y = x!` or `y = floor(sqrt(x))`. -/
def Step (x y : ℕ) : Prop :=
  y = Nat.factorial x ∨ y = Nat.sqrt x

/-- Conjecture: every positive integer is obtainable from 3. -/
theorem main : ∀ n : ℕ, 0 < n → Relation.ReflTransGen Step 3 n := by
  sorry

end OMA.S_oeis_a139003

import OMAStatements.S_oeis_a078444
import Mathlib

/-!
# Reduction oeis-a078444.R1: geometric and arithmetic means of consecutive primes, up to 50 and the open tail

The statement says that the geometric mean of consecutive primes exceeds their arithmetic mean
minus `1`, from the pair `3, 5` on. With `p < q` it is `(sqrt q - sqrt p) ^ 2 < 2`, a relative
of Andrica's conjecture, and it follows from the integer inequality `(p + q - 2) ^ 2 < 4 p q`.

* `H1`: `1 ≤ n ≤ 50`, the integer inequalities on the first `52` primes.
* `H2`: `n > 50`, the open tail.
-/

-- Reduction oeis-a078444.R1 of oeis-a078444
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a078444_R1

/-- The inequality for `1 ≤ n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → Real.sqrt ((Nat.nth Nat.Prime n : ℝ) * (Nat.nth Nat.Prime (n + 1) : ℝ)) > ((Nat.nth Nat.Prime n : ℝ) + (Nat.nth Nat.Prime (n + 1) : ℝ)) / 2 - 1

/-- The inequality for `n > 50`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → Real.sqrt ((Nat.nth Nat.Prime n : ℝ) * (Nat.nth Nat.Prime (n + 1) : ℝ)) > ((Nat.nth Nat.Prime n : ℝ) + (Nat.nth Nat.Prime (n + 1) : ℝ)) / 2 - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078444.main := by
  intro h1 h2 n hn
  by_cases c : n ≤ 50
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_oeis_a078444_R1

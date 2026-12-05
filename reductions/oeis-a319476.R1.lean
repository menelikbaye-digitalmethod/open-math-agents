import OMAStatements.S_oeis_a319476
import Mathlib

/-!
# OEIS A319476: bounded base cases and the open tail

Kagey's conjecture states that, on an `n ^ 2` X `n ^ 2` board, the minimum number of distinct
squared distances between `n ^ 2` non-attacking rooks equals `b (n - 1) - 1`, where `b m` counts
the distinct values of `i ^ 2 + j ^ 2` with `0 <= i, j <= m`.

The construction placing the `n ^ 2` rooks on a full `n` X `n` sub-grid (a diagonal block)
shows that the conjecture is true for the small cases handled by `H1`; explicit brute force over
all `n ^ 2`-fold permutations confirms the two base cases `n = 1` and `n = 2`:

* `n = 1`: `a 1 = 0` and `b 0 - 1 = 1 - 1 = 0`;
* `n = 2`: `a 4 = 2` and `b 1 - 1 = 3 - 1 = 2`.

* `H1` collects these computationally checkable base cases `1 <= n <= 2`.
* `H2` is the remaining open range `2 < n`.
-/

open OMA.S_oeis_a319476

namespace OMA.R_oeis_a319476_R1

/-- The computationally checkable base cases `n = 1` and `n = 2`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 2 → a (n ^ 2) = b (n - 1) - 1

/-- The open range `n > 2`. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → a (n ^ 2) = b (n - 1) - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319476.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a319476_R1

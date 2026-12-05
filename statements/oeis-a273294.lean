import Mathlib

/-!
# OEIS A273294: least m with n = x^2 + y^2 + z^2 + w^2 and x + 3y + 5z = m^2

Source: https://oeis.org/A273294
Credit: Sudharsan Rajendiran

A273294(n) (offset 0) is the least nonnegative integer `m` such that there are nonnegative integers
`x, y, z, w` with `x^2 + y^2 + z^2 + w^2 = n` and `x + 3y + 5z = m^2`. The entry notes that part (i)
of Zhi-Wei Sun's conjecture in A271518 (the 1-3-5 conjecture) implies that `a(n)` always exists.
(The 1-3-5 conjecture was reportedly proved by A. Machiavelo and N. Tsopanidis, 2021.)
We state that `a(n)` exists for every `n`, i.e. that the set whose least element defines `a(n)`
is nonempty for every `n ≥ 0`.

Conventions: all variables range over `ℕ`; `a n` is defined with `sInf` (junk value `0` if the set
were empty), and the statement is the nonemptiness of that set for all `n`.
-/

namespace OMA.S_oeis_a273294

/-- The set of `m` such that `n = x^2 + y^2 + z^2 + w^2` with `x + 3y + 5z = m^2`. -/
def S (n : ℕ) : Set ℕ :=
  {m | ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ x + 3 * y + 5 * z = m ^ 2}

/-- A273294(n): the least element of `S n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf (S n)

theorem main : ∀ n : ℕ, (S n).Nonempty := by
  sorry

end OMA.S_oeis_a273294

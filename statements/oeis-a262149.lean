import Mathlib

/-!
# OEIS A262149: Rocket sequence 50

Source: https://oeis.org/A262149
Credit: Sudharsan Rajendiran

A262149: `a(0) = 50`, `a(n) = A073846(a(n-1))`, where A073846 is the permutation of the positive
integers with `A073846(2n) = prime(n)` (A000040) and `A073846(2n-1) = ` the `n`-th nonprime
(A018252: 1, 4, 6, 8, 9, ...). The OEIS entry checks the sequence up to `a(98)` without reaching 50
again and conjectures that its period is infinite. Since A073846 is injective, the orbit of 50 is
periodic exactly when it returns to 50, so we state the conjecture as: `a(n) ≠ 50` for all `n ≥ 1`.

Conventions: `Nat.nth` is 0-indexed, so `prime(n) = Nat.nth Nat.Prime (n - 1)` and the `n`-th
nonprime is `Nat.nth (fun x => 0 < x ∧ ¬ x.Prime) (n - 1)`; `A073846(0)` is junk and never used.
-/

namespace OMA.S_oeis_a262149

/-- A073846(m) for `m ≥ 1`: `prime(m/2)` for even `m`, the `((m+1)/2)`-th nonprime for odd `m`. -/
noncomputable def f (m : ℕ) : ℕ :=
  if Even m then Nat.nth Nat.Prime (m / 2 - 1)
  else Nat.nth (fun x => 0 < x ∧ ¬ x.Prime) ((m + 1) / 2 - 1)

/-- A262149(n) = `f^[n] 50`. -/
noncomputable def a (n : ℕ) : ℕ := f^[n] 50

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 50 := by
  sorry

end OMA.S_oeis_a262149

import Mathlib

/-!
# A pattern in the numbers of conjugacy classes of `p`-groups

Source: https://math.stackexchange.com/questions/3589121
Credit: @jarrettbranch

From GAP data, the asker conjectures: *If there is a group of order `p^{2n}` with `k` conjugacy
classes then there is a group of order `p^{2n+1}` with `k + p - 1` conjugacy classes. The only
exception is `p = 2`, `n = 2`, `k = 7`.*

Conventions:
* Groups are finite groups on arbitrary types `G : Type`; the number of conjugacy classes is
  `Nat.card (ConjClasses G)`.
* `p` is a prime and `n ≥ 0`; `main` states the conjecture with the stated exception excluded.
-/

namespace OMA.S_mse_3589121

/-- There is a group of order `m` with exactly `k` conjugacy classes. -/
def HasGroup (m k : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = m ∧ Nat.card (ConjClasses G) = k

/-- The conjecture of mse-3589121. -/
theorem main : ∀ p n k : ℕ, p.Prime → HasGroup (p ^ (2 * n)) k → ¬ (p = 2 ∧ n = 2 ∧ k = 7) →
    HasGroup (p ^ (2 * n + 1)) (k + p - 1) := by
  sorry

end OMA.S_mse_3589121

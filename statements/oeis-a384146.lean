import Mathlib

/-!
# A384146: squarefree orders with exactly n groups

Source: https://oeis.org/A384146
Credit: @jarrettbranch

A384146 is the smallest squarefree order `m > 0` for which there are `n` nonisomorphic finite
groups of order `m`, or `0` if no such order exists: `1, 6, 609, 30, 273, 42, ...`. The entry
records: *It has been established that every n < 10000000 arises as the number of groups up to
isomorphism of some squarefree m. ... It is conjectured that 0 never appears in this sequence.*

Conventions:
* The number of groups of order `m` is the number of isomorphism classes of group structures on
  `Fin m` (as in the statement of A000001 here): every group of order `m` is isomorphic to one
  carried by `Fin m`, and the type `Group (Fin m)` is finite, so `Nat.card` of the quotient is the
  actual number.
* "`0` never appears" means that every `n ≥ 1` is the number of groups of some squarefree
  `m ≥ 1`.
-/

namespace OMA.S_oeis_a384146

/-- Two group structures on `Fin m` are isomorphic. -/
def IsoRel (m : ℕ) (G H : Group (Fin m)) : Prop :=
  Nonempty (@MulEquiv (Fin m) (Fin m) (letI := G; inferInstance) (letI := H; inferInstance))

/-- The number of groups of order `m` up to isomorphism. -/
noncomputable def gnu (m : ℕ) : ℕ := Nat.card (Quot (IsoRel m))

/-- OEIS A384146 conjecture: for every `n ≥ 1` there is a squarefree `m ≥ 1` with exactly `n`
groups of order `m` up to isomorphism. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ Squarefree m ∧ gnu m = n := by
  sorry

end OMA.S_oeis_a384146

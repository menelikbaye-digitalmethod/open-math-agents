import OMAStatements.S_oeis_a005563

/-!
# Reduction oeis-a005563.R1: the finite part of Brocard-Ramanujan

The target is Brocard's problem: `n^2 = k! + 1` only for `(n,k) = (5,4), (11,5), (71,7)`.
It is open. This reduction separates the part the kernel can decide from the open part.

* `H1` : the equation has no other solution with `k ≤ 7`. This is a finite check: for `k ≤ 7`,
  `k! ≤ 5040`, so `n ≤ 71`, and the 8 x 72 possibilities are decided by computation.
* `H2` : the equation has no solution with `k ≥ 8`. This is the open part (Brocard-Ramanujan;
  no such solution is known, and none is excluded by current mathematics).

`main` derives the target: the forward direction splits on `k ≤ 7` vs `k ≥ 8`, the backward
direction is the three explicit solutions `5^2 = 4! + 1`, `11^2 = 5! + 1`, `71^2 = 7! + 1`.
-/

namespace OMA.R_oeis_a005563_R1

/-- The finite part: below `8!` the only solutions are the three listed ones. -/
def H1 : Prop := ∀ n k : ℕ, k ≤ 7 → n ^ 2 = k.factorial + 1 →
    n = 5 ∧ k = 4 ∨ n = 11 ∧ k = 5 ∨ n = 71 ∧ k = 7

/-- The open part: no solutions with `k ≥ 8`. -/
def H2 : Prop := ∀ n k : ℕ, 8 ≤ k → n ^ 2 ≠ k.factorial + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005563.main := by
  intro h1 h2 n k
  constructor
  · intro h
    rcases Nat.lt_or_ge k 8 with hk | hk
    · exact h1 n k (by omega) h
    · exact absurd h (h2 n k hk)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

end OMA.R_oeis_a005563_R1

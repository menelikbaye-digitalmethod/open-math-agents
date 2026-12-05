import OMAStatements.S_oeis_a258661

-- Reduction oeis-a258661.R1 of A258661: Positive integers m such that none of the four consecutive numbers m, m+1, m+2, m+3 can be written as p^2 + q with p and q both pr
-- Credit: @perturbedmuffin

/-!
Separate the finite range `m ≤ 10^5` from the open tail.

* `H1` is the conjecture for `m ≤ 10^5`. It is a finite check: outside the six listed values and
  the windows starting at `36k^2 - 2` or `36k^2 - 3`, each window `m, m+1, m+2, m+3` with
  `m ≤ 10^5` contains a number `p^2 + q` with `p, q` prime.
* `H2` is the open core: every term above `10^5` has the form `36k^2 - 2` or `36k^2 - 3`. All
  listed exceptions are at most 21772, so no exception is excluded here. A direct check finds no
  other term below `10^6`.
-/

namespace OMA.R_oeis_a258661_R1

open OMA.S_oeis_a258661

/-- The conjecture for `m ≤ 10^5`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 100000 → InSeq m → m ∉ ({1, 2, 1009, 15051, 15052, 21772} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ (m + 2 = 36 * k ^ 2 ∨ m + 3 = 36 * k ^ 2)

/-- The open tail: every term above `10^5` is `36k^2 - 2` or `36k^2 - 3`. -/
def H2 : Prop :=
  ∀ m : ℕ, 100000 < m → InSeq m → ∃ k : ℕ, 0 < k ∧ (m + 2 = 36 * k ^ 2 ∨ m + 3 = 36 * k ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258661.main := by
  intro h1 h2 m hm hL
  by_cases hle : m ≤ 100000
  · exact h1 m hle hm hL
  · exact h2 m (by omega) hm

end OMA.R_oeis_a258661_R1

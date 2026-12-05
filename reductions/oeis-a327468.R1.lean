import OMAStatements.S_oeis_a327468

-- Reduction oeis-a327468.R1 of A327468: Numbers m that divide 8^m + 7.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a327468: the base k = 2, and the open bases k ≥ 3

The target says that for every `k > 1` infinitely many `m` divide `k ^ m + k - 1`. This splits off `k = 2`.

* `H1` (provable): `k = 2`, i.e. infinitely many `m ∣ 2 ^ m + 1`. Every `m = 3 ^ j` works: if `3 ^ j ∣ x + 1` with
  `x = 2 ^ (3 ^ j) ≡ 2 (mod 3)`, then `x ^ 3 + 1 = (x + 1) (x ^ 2 - x + 1)` and `3 ∣ x ^ 2 - x + 1`.
* `H2` (open): every `k ≥ 3`. The lifting `m ↦ m p` used for `k = 2` needs a prime `p ∣ k ^ m + k - 1` in a
  prescribed residue class, which nothing guarantees for `k ≥ 3`.

`main` combines them.
-/

namespace OMA.R_oeis_a327468_R1

/-- The base `k = 2`. -/
def H1 : Prop := Set.Infinite {m : ℕ | 0 < m ∧ m ∣ 2 ^ m + 2 - 1}

/-- Every base `k ≥ 3`. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → Set.Infinite {m : ℕ | 0 < m ∧ m ∣ k ^ m + k - 1}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327468.main := by
  intro h1 h2 k hk
  by_cases h : k = 2
  · subst h
    exact h1
  · exact h2 k (by omega)

end OMA.R_oeis_a327468_R1

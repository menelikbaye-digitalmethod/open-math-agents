import OMAStatements.S_oeis_a270966

-- Reduction oeis-a270966.R1 of A270966: Number of ways to write n as x^2 + y^2 + z*(3z+1)/2, where x, y and z are integers with 0 <= x <= y such that x or y has the form 
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a270966: the range n <= 1000, and the open tail

Part (i) of Sun's conjecture says `a n > 0` for every `n > 0`, and `a n = 1` only for `n = 1, 49, 608`. This splits it
at `n = 1000`.

* `H1` (finite, provable): the claim for `0 < n ≤ 1000`. The set of representations is finite, since every
  coordinate is at most `n` (generalized pentagonal numbers are `≥ 0`). So one explicit representation gives
  `a n > 0`, and two distinct ones give `a n ≠ 1`. The exceptional values `1, 49, 608` all lie in the range.
* `H2` (the open tail): the claim for `n > 1000`. This is Sun's conjecture proper. Representation counts of this
  mixed form with a prime condition on `x + 1` or `y + 1` have no known lower bound. My own check found no further
  `n` with `a n ≤ 1` up to 20000.

`main` combines them by cases on `n`.
-/

namespace OMA.R_oeis_a270966_R1

/-- The claim for `0 < n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 →
    0 < OMA.S_oeis_a270966.a n ∧ (OMA.S_oeis_a270966.a n = 1 → n ∈ ({1, 49, 608} : Finset ℕ))

/-- The claim for `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    0 < OMA.S_oeis_a270966.a n ∧ (OMA.S_oeis_a270966.a n = 1 → n ∈ ({1, 49, 608} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270966.main := by
  intro h1 h2 n hn
  have h : 0 < OMA.S_oeis_a270966.a n ∧
      (OMA.S_oeis_a270966.a n = 1 → n ∈ ({1, 49, 608} : Finset ℕ)) := by
    by_cases hle : n ≤ 1000
    · exact h1 n hn hle
    · exact h2 n (by omega)
  exact ⟨fun _ => h.1, h.2⟩

end OMA.R_oeis_a270966_R1

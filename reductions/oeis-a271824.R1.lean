import OMAStatements.S_oeis_a271824

-- Reduction oeis-a271824.R1 of A271824: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with (x+2*y)^2 + 8*z^2 + 40*w^2 a square, where x is a positive integer
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a271824: the range n ≤ 1000, and the open tail

Both parts of Sun's conjecture (the representation count `a n` is positive and equals `1` only on the listed
exceptions, and the second four-square representation exists) are split at `n = 1000`.

* `H1` (finite, provable): both parts for `0 < n ≤ 1000`. Every `n` there has a representation of each kind, and
  every `n` that is not an exception has two different representations of the first kind (own computation: below
  `1000` the exceptions are exactly the listed numbers and `4 ^ k * m` for `m ∈ {1, 22, 38, 278}`).
* `H2` (open): both parts for `n > 1000`. The families `4 ^ k * m` continue there.

`main` combines them.
-/

namespace OMA.R_oeis_a271824_R1

/-- Both parts for `0 < n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 1000 → (0 < OMA.S_oeis_a271824.a n ∧ (OMA.S_oeis_a271824.a n = 1 →
      n ∈ ({9, 11, 15, 23, 33, 71, 129, 167, 187, 473} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 22, 38, 278} : Finset ℕ) ∧ n = 4 ^ k * m))) ∧
    ∃ x y z w : ℕ, 0 < x ∧ IsSquare (9 * (x + 2 * y) ^ 2 + 16 * z ^ 2 + 24 * w ^ 2) ∧
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- Both parts for `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → (0 < OMA.S_oeis_a271824.a n ∧ (OMA.S_oeis_a271824.a n = 1 →
      n ∈ ({9, 11, 15, 23, 33, 71, 129, 167, 187, 473} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 22, 38, 278} : Finset ℕ) ∧ n = 4 ^ k * m))) ∧
    ∃ x y z w : ℕ, 0 < x ∧ IsSquare (9 * (x + 2 * y) ^ 2 + 16 * z ^ 2 + 24 * w ^ 2) ∧
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271824.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases hle : n ≤ 1000
    · exact (h1 n hn hle).1
    · exact (h2 n (by omega)).1
  · by_cases hle : n ≤ 1000
    · exact (h1 n hn hle).2
    · exact (h2 n (by omega)).2

end OMA.R_oeis_a271824_R1

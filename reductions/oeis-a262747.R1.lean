import OMAStatements.S_oeis_a262747

-- Reduction oeis-a262747.R1 of A262747: Number of ordered ways to write n as x^2 + y^2 + phi(z^2) with 0 <= x <= y, z > 0, 2 | x*y*z, and phi(k^2) < n for all 0 < k < z, 
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a262747: the range n <= 250, and the open tail

Sun's conjecture says `a n > 0` for every `n > 0`, and `a n = 1` only for the 27 listed values. This splits both parts
at `n = 250`.

* `H1` (finite, provable): both parts for `n ≤ 250`. Each `n` gets one explicit representation (`n` listed) or two
  distinct ones (`n` not listed), with `z ≤ 16`. Each membership in the defining `Finset.filter` is a small
  computation, and `a 0 = 0`.
* `H2` (the open tail): both parts for `n > 250` (ten of the listed values lie there). It needs sums of two squares
  among the values `n - z φ(z)`, which no method controls.

`main` combines them by cases on `n`.
-/

namespace OMA.R_oeis_a262747_R1

/-- Both parts for `n ≤ 250`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → (0 < n → 0 < OMA.S_oeis_a262747.a n) ∧ (OMA.S_oeis_a262747.a n = 1 →
    n ∈ ({1, 3, 4, 5, 8, 13, 16, 23, 32, 35, 39, 68, 75, 96, 215, 219, 243, 363, 471, 723, 759,
      923, 1443, 1551, 1839, 2739, 2883} : Finset ℕ))

/-- Both parts for `n > 250`. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 0 < OMA.S_oeis_a262747.a n ∧ (OMA.S_oeis_a262747.a n = 1 →
    n ∈ ({1, 3, 4, 5, 8, 13, 16, 23, 32, 35, 39, 68, 75, 96, 215, 219, 243, 363, 471, 723, 759,
      923, 1443, 1551, 1839, 2739, 2883} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262747.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases hle : n ≤ 250
    · exact (h1 n hle).1 hn
    · exact (h2 n (by omega)).1
  · by_cases hle : n ≤ 250
    · exact (h1 n hle).2 hn
    · exact (h2 n (by omega)).2 hn

end OMA.R_oeis_a262747_R1

import OMAStatements.S_oeis_a187142

-- Reduction oeis-a187142.R1 of A187142: Smallest number k such that the continued fraction expansion of sqrt(k) contains n distinct numbers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a187142: the listed range n <= 13, and the open tail

The conjecture says that for every `n ≥ 2` the least `k` whose expansion of `sqrt k` has exactly `n` distinct
numbers is `p`, `2p` or `4p` for a prime `p`. This splits it at the data listed in the statement.

* `H1` (finite, provable): the claim for `2 ≤ n ≤ 13`, where `a n` is
  `2, 7, 14, 19, 61, 94, 151, 211, 436, 604, 844, 919`, that is `2, 7, 2·7, 19, 61, 2·47, 151, 211, 4·109,
  4·151, 4·211, 919`. Proving it needs the expansion of `sqrt k` for every `k ≤ 919`: the periodic expansion of a
  non-square comes from the integer recurrence `m' = q d - m`, `d' = (k - m'^2) / d`, `q = (m + ⌊sqrt k⌋) / d`, and
  counting its distinct partial quotients over one period gives the value of `ncard` for each `k`.
* `H2` (the open tail): the claim for every `n > 13`. No structural reason is known why the minimizers should be
  of this form; the OEIS entry reports it for the first 528 terms only.

`main` combines them by cases on `n`.
-/

namespace OMA.R_oeis_a187142_R1

/-- The conjecture on the listed range `2 ≤ n ≤ 13`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 13 →
    ∃ p : ℕ, p.Prime ∧ (OMA.S_oeis_a187142.a n = p ∨ OMA.S_oeis_a187142.a n = 2 * p ∨
      OMA.S_oeis_a187142.a n = 4 * p)

/-- The conjecture beyond the listed range. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 < n →
    ∃ p : ℕ, p.Prime ∧ (OMA.S_oeis_a187142.a n = p ∨ OMA.S_oeis_a187142.a n = 2 * p ∨
      OMA.S_oeis_a187142.a n = 4 * p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187142.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 13
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a187142_R1

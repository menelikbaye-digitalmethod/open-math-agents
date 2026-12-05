import OMAStatements.S_oeis_a228430

-- Reduction oeis-a228430.R1 of A228430: Number of ways to write n = x + y (x, y > 0) with x^4 + y*(y+1)/2 prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a228430: the range n <= 300, and the open tail

Sun's conjecture says every `n ≥ 1` except `1, 6` is `x + y` with `x, y > 0` and `x^4 + y(y+1)/2` prime, and every `n`
except `1, 3, 14, 25` is such a sum with `x^3 + y(y+1)/2` prime. This splits both parts at `n = 300`.

* `H1` (finite, provable): both parts for `1 ≤ n ≤ 300`. There is one explicit witness per `n` (the least prime value is at
  most `40975931` for the quartic part and `1015051` for the cubic part), certified by `norm_num`, plus an exhaustive
  check that `n = 1, 6` have no quartic representation.
* `H2` (the open tail): existence of both representations for every `n > 300`. No method gives prime values of
  `x^4 + y(y+1)/2` along `x + y = n` for every `n`.

`main` combines them by cases on `n`.
-/

namespace OMA.R_oeis_a228430_R1

/-- Both parts of the conjecture for `1 ≤ n ≤ 300`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 300 →
    ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ↔ n ≠ 1 ∧ n ≠ 6)) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 300 → n ∉ ({1, 3, 14, 25} : Finset ℕ) →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime

/-- Existence of both representations for every `n > 300`. -/
def H2 : Prop :=
  (∀ n : ℕ, 300 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ∧
  ∀ n : ℕ, 300 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228430.main := by
  rintro ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
  refine ⟨fun n hn => ?_, fun n hn hnot => ?_⟩
  · by_cases hle : n ≤ 300
    · exact h1a n hn hle
    · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => h2a n (by omega)⟩
  · by_cases hle : n ≤ 300
    · exact h1b n hn hle hnot
    · exact h2b n (by omega)

end OMA.R_oeis_a228430_R1

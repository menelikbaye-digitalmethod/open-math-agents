import Mathlib

/-!
# MO 194467: Lower bound on the number of k-plexes in a Latin square

Source: https://mathoverflow.net/questions/194467
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `A` be an order-`n` Latin square. A `k`-plex of `A` is a set of entries, `k` from each row
and column and `k` from each symbol. The question: for a given `λ` (with `0 < λ ≤ 1` and
`k = λ n`), are there Latin squares, for every large enough `n`, with at least
`e^(-o(n^2)) * binom(n^2, λ n^2)` `λn`-plexes? We state the affirmative answer.

Conventions:
* A Latin square of order `n` is `L : Fin n → Fin n → Fin n` (row, column ↦ symbol) whose rows
  and columns are bijections. A `k`-plex is a set `S` of cells with exactly `k` cells in each
  row, `k` in each column and `k` carrying each symbol; `plexCount L k` is their number.
* In Lean `λ` is a keyword, so the parameter is called `t`.
* `k = λ n` must be an integer, so only the `n` with `λ n ∈ ℕ` are considered (for those,
  `λ n^2 = k n`).
* The bound `e^(-o(n^2))` is read as: for every `ε > 0` and all large enough such `n`, some Latin
  square of order `n` has at least `e^(-ε n^2) * binom(n^2, k n)` `k`-plexes. (Taking for each `n`
  a square with the most `k`-plexes, this is the same as a single sequence of squares with an
  `o(n^2)` loss.)
-/

namespace OMA.S_mo_194467

open Classical

/-- `L` is a Latin square: every row and every column is a bijection onto the symbols. -/
def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective fun i => L i j

/-- `S` is a `k`-plex of `L`: `k` cells in each row, in each column and with each symbol. -/
def IsPlex {n : ℕ} (L : Fin n → Fin n → Fin n) (k : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, (S.filter fun c => c.1 = i).card = k) ∧ (∀ j, (S.filter fun c => c.2 = j).card = k) ∧
    ∀ s, (S.filter fun c => L c.1 c.2 = s).card = k

/-- The number of `k`-plexes of `L`. -/
noncomputable def plexCount {n : ℕ} (L : Fin n → Fin n → Fin n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n × Fin n) => IsPlex L k S).card

/-- For every `0 < λ ≤ 1` there are Latin squares of every large order `n` (with `λ n ∈ ℕ`) having
at least `e^(-o(n^2)) * binom(n^2, λ n^2)` `λn`-plexes. -/
theorem main : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n →
    (k : ℝ) = t * n → ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      Real.exp (-ε * (n : ℝ) ^ 2) * ((n ^ 2).choose (k * n) : ℝ) ≤ (plexCount L k : ℝ) := by
  sorry

end OMA.S_mo_194467

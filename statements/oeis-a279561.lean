import Mathlib

/-!
# OEIS A279561: inversion sequences avoiding 101, 102, 201 and 210

Source: https://oeis.org/A279561
Credit: Sudharsan Rajendiran

A279561(n) is the number of length `n` inversion sequences avoiding the patterns 101, 102, 201 and
210, i.e. inversion sequences `e_1 ... e_n` (`0 ≤ e_i ≤ i - 1`) with no entries `e_i, e_j, e_k`,
`i < j < k`, such that `e_i > e_j` and `e_j ≠ e_k`. The OEIS entry states the conjecture that `a(n)`
also counts the length `n` inversion sequences with no entries `e_i, e_j, e_k` (`i < j < k`) such that
`e_i < e_j > e_k` and `e_i ≠ e_k` (the inversion sequences avoiding 021 and 120). We state that the
two counts agree for every `n ≥ 0`.

Conventions: an inversion sequence of length `n` is `e : Fin n → ℕ` with `e i ≤ i` (0-indexed
positions, so `e i ∈ Finset.range (i + 1)`).
-/

namespace OMA.S_oeis_a279561

/-- The inversion sequences of length `n`, 0-indexed: `e i ≤ i`. -/
def invSeq (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => Finset.range (i.val + 1)

/-- A279561(n): inversion sequences with no `i < j < k`, `e i > e j`, `e j ≠ e k`. -/
def a (n : ℕ) : ℕ :=
  ((invSeq n).filter fun e => ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e j < e i ∧ e j ≠ e k).card

/-- Inversion sequences with no `i < j < k`, `e i < e j > e k`, `e i ≠ e k`
(avoiding 021 and 120). -/
def b (n : ℕ) : ℕ :=
  ((invSeq n).filter fun e => ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e i < e j ∧ e k < e j ∧ e i ≠ e k).card

theorem main : ∀ n : ℕ, a n = b n := by
  sorry

end OMA.S_oeis_a279561

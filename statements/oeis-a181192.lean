import Mathlib

/-!
# OEIS A181192: n X 5 matrices with entries increasing along rows, columns, diagonals and antidiagonals

Source: https://oeis.org/A181192
Credit: Sudharsan Rajendiran

A181192(n) (offset 1) is the number of n X 5 matrices containing a permutation of 1..5n in
increasing order rowwise, columnwise, diagonally and (downwards) antidiagonally. Colin Barker
conjectured (Feb 27 2018) the g.f. `x(1 - 10x - 6x^2)/((1 - 2x)(1 - 22x - 4x^2))` and the closed form
`a(n) = 2^(n-2) + ((11 - 5 sqrt 5)^n (2 + sqrt 5) + (-2 + sqrt 5)(11 + 5 sqrt 5)^n)/(4 sqrt 5)`.
We state both, as a conjunction: the g.f. as an identity of formal power series over `ℚ` (denominator
multiplied across), and the closed form over `ℝ` for `n ≥ 1` (with `2^(n-2)` an integer power).

Conventions: a matrix is a bijection `f : Fin n × Fin 5 ≃ Fin (n * 5)` (entries shifted to `0..5n-1`,
which does not affect the order conditions). The entry at `p` must be smaller than the entry at `q`
whenever `q` is the right neighbour, the lower neighbour, the lower-right neighbour or the lower-left
neighbour of `p` (`below`). Since `a 0 = 1` (the empty matrix) but the sequence starts at offset 1,
the g.f. uses the coefficient sequence `if n = 0 then 0 else a n`.
-/

namespace OMA.S_oeis_a181192

/-- `below p q`: cell `q` is to the right of, directly below, below-right of, or below-left of
cell `p`. -/
abbrev below {n : ℕ} (p q : Fin n × Fin 5) : Prop :=
  (q.1.val = p.1.val ∧ q.2.val = p.2.val + 1) ∨
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val) ∨
  (q.1.val = p.1.val + 1 ∧ q.2.val = p.2.val + 1) ∨
  (q.1.val = p.1.val + 1 ∧ p.2.val = q.2.val + 1)

open Classical in
/-- A181192(n): the number of fillings of an `n × 5` matrix by `0..5n-1` (each once) increasing
rowwise, columnwise, diagonally and downwards antidiagonally. -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card {f : Fin n × Fin 5 ≃ Fin (n * 5) // ∀ p q, below p q → f p < f q}

open PowerSeries in
theorem main :
    ((PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - 2 * X) * (1 - 22 * X - 4 * X ^ 2)) =
      X * (1 - 10 * X - 6 * X ^ 2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 2) +
        ((11 - 5 * Real.sqrt 5) ^ n * (2 + Real.sqrt 5) +
          (-2 + Real.sqrt 5) * (11 + 5 * Real.sqrt 5) ^ n) / (4 * Real.sqrt 5) := by
  sorry

end OMA.S_oeis_a181192

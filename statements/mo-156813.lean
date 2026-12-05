import Mathlib

/-!
# Erdős-Fuchs Theorem for multivariate linear forms

Source: https://mathoverflow.net/questions/156813
(A. Sárközy and V. T. Sós, *On additive representation functions*, The Mathematics of Paul
Erdős I, Algorithms Combin. 13 (1997), 129-150, Problem 7.2).
Credit: @petepp2

For an infinite set `A` of positive integers, `r₂,₃(n)` is the number of ordered pairs
`(a, a')` with `a, a' ∈ A` and `2a + 3a' = n`. The question asks whether `r₂,₃` satisfies a
result of Erdős-Fuchs type. The classical Erdős-Fuchs theorem says that for `r(n)`, the number of
solutions of `a + a' = n`, and a constant `C`,
$$\sum_{m \le n} (r(m) - C) = o\left(n^{1/4} (\log n)^{-1/2}\right)$$
cannot hold.

We state the standard reading: the same estimate cannot hold for `r₂,₃`. As in the
formalisation of the classical theorem (`Erdos763.variants.erdos_fuchs` in formal-conjectures),
the constant is positive. With `C = 0` the estimate holds for sparse sets, such as the powers of
`2`, so the classical theorem also needs `C > 0`. The sum starts at `m = 0`, where `r₂,₃(0) = 0`.
-/

open Filter Asymptotics

namespace OMA.S_mo_156813

/-- `r₂,₃(A, n)`: the number of ordered pairs `(a, a')` with `a, a' ∈ A` and `2a + 3a' = n`. -/
noncomputable def r23 (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 2 * p.1 + 3 * p.2 = n}.ncard

/-- Sárközy-Sós Problem 7.2 (MathOverflow 156813): there is no infinite set `A` of positive
integers and no constant `C > 0` with
$\sum_{m \le n} (r_{2,3}(m) - C) = o\left(n^{1/4} (\log n)^{-1/2}\right)$. -/
theorem main : ¬ ∃ (A : Set ℕ) (C : ℝ), A ⊆ Set.Ioi 0 ∧ A.Infinite ∧ 0 < C ∧
    (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), ((r23 A m : ℝ) - C)) =o[atTop]
      fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n) := by
  sorry

end OMA.S_mo_156813

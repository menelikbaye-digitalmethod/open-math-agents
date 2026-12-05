import Mathlib

/-!
# OEIS A330404: Least nonsquare k that is a quadratic residue modulo n

Source: https://oeis.org/A330404
Credit: Sudharsan Rajendiran

A330404(n) (offset 1) is the least nonsquare `k` that is a quadratic residue modulo `n`, i.e. the
least `k` that is not a perfect square but is congruent to a perfect square modulo `n`.
The OEIS entry lists, as conjectured, the last term `m` with `a(m)/m ≥ 1/k` for `k = 1, ..., 10`:
16, 48, 240, 288, 720, 720, 720, 720, 1008, 1440. We state all ten values.

Conventions: following the examples and the PARI program on the OEIS page, `k` is a quadratic
residue modulo `n` when `x^2 ≡ k (mod n)` for some natural `x` (0 and non-coprime residues allowed,
`k` not restricted to be below `n`), and nonsquare means `¬ IsSquare k` in `ℕ`. The condition
`a(m)/m ≥ 1/k` is written without division as `m ≤ k * a m`, and the last such `m ≥ 1` is expressed
with `IsGreatest`, which also asserts that only finitely many `m` satisfy the condition.
-/

namespace OMA.S_oeis_a330404

/-- A330404(n): the least nonsquare `k` with `x^2 ≡ k (mod n)` for some `x`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ¬ IsSquare k ∧ ∃ x : ℕ, x ^ 2 ≡ k [MOD n]}

/-- The conjectured last terms, indexed by `k - 1` for `k = 1, ..., 10`. -/
def lastTerm : Fin 10 → ℕ := ![16, 48, 240, 288, 720, 720, 720, 720, 1008, 1440]

theorem main : ∀ i : Fin 10,
    IsGreatest {m : ℕ | 1 ≤ m ∧ m ≤ ((i : ℕ) + 1) * a m} (lastTerm i) := by
  sorry

end OMA.S_oeis_a330404

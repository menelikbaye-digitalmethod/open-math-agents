import Mathlib

/-!
# A054639: Asymptotic growth of Queneau numbers

Source: https://oeis.org/A054639
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A054639: Queneau numbers: numbers n such that the Queneau-Daniel permutation
{1, 2, 3, ..., n} -> {n, 1, n-1, 2, n-2, 3, ...} is of order n.

Statement:
Numerically, it is conjectured that a(n) ~ k * n * log(n) for some positive constant k
(around 1.122).

Conventions:
- On `Fin n` (0-indexed), the Queneau-Daniel permutation sends even `i` to `n - 1 - i / 2`
  and odd `i` to `i / 2`.
- `n` is a Queneau number iff this map has exact order `n` under iteration.
-/

namespace OMA.S_oeis_a054639

/-- The Queneau-Daniel map on `Fin n`. -/
def queneauStep (n : ℕ) (i : Fin n) : Fin n :=
  if i.val % 2 = 0 then ⟨n - 1 - i.val / 2, by omega⟩
  else ⟨i.val / 2, by omega⟩

/-- `n` is a Queneau number: the Queneau-Daniel permutation on `Fin n` has exact order `n`. -/
def IsQueneau (n : ℕ) : Prop :=
  0 < n ∧
  (∀ k : ℕ, 0 < k → k < n → ∃ i : Fin n, Nat.iterate (queneauStep n) k i ≠ i) ∧
  (∀ i : Fin n, Nat.iterate (queneauStep n) n i = i)

/-- The `m`-th Queneau number (0-indexed). -/
noncomputable def a (m : ℕ) : ℕ :=
  Nat.nth IsQueneau m

theorem main :
    ∃ k : ℝ, 0 < k ∧
      Filter.Tendsto (fun m : ℕ => (a m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)))
        Filter.atTop (nhds k) := by
  sorry

end OMA.S_oeis_a054639

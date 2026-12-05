import Mathlib

/-!
# A188115: strictly increasing arrangements of n nonzero numbers in -n..n with sum zero

Source: https://oeis.org/A188115
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`a(n)` (offset 1) is the number of strictly increasing arrangements of `n` nonzero numbers in
`-n..n` with sum zero, i.e. the number of `n`-element subsets of `{-n, ..., n} \ {0}` with sum
zero. The sequence starts 0, 2, 2, 8, 16, 52, 152, 484, 1536, 5064, ...

Formula conjectured by Vaclav Kotesovec (Nov 05 2026): `a(n) ~ sqrt(3) * 4^n / (Pi * n^2)`.
(The OEIS entry also records a proof announced by Christopher Beach, Nov 22 2026; the statement
below is the asymptotic formula itself.)

Formalization note: `~` is asymptotic equivalence as `n → ∞`
(`Asymptotics.IsEquivalent` along `Filter.atTop`).
-/

namespace OMA.S_oeis_a188115

/-- A188115(n): the number of `n`-subsets of `{-n, ..., n} \ {0}` with sum zero. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).powersetCard n).filter
    (fun s : Finset ℤ => ∑ x ∈ s, x = 0)).card

/-- `a(n) ~ sqrt(3) * 4^n / (π n^2)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.sqrt 3 * (4 : ℝ) ^ n / (Real.pi * (n : ℝ) ^ 2)) := by
  sorry

end OMA.S_oeis_a188115

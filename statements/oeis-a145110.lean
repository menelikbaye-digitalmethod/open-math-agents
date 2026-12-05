import Mathlib

/-!
# A145110: Granvik's conjectured values a(11)..a(30)

Source: https://oeis.org/A145110
Credit: @marcusbuffett

A145110: number of elements in the Redheffer matrix that contribute to the Moebius function.
The Redheffer matrix `R_n` has entry `1` at `(i,j)` when `j = 1` or `i ∣ j`, and `det R_n` is
the Mertens function `M(n)`. Expanding along the entry `(n,n)` gives
`det R_n = det R'_n + M(n-1)`, where `R'_n` is `R_n` with the entry `(n,n)` set to `0`, so
`mu(n) = M(n) - M(n-1) = det R'_n`. An entry contributes when it lies in a nonzero term of
the permutation expansion of `det R'_n`, i.e. when some permutation `σ` uses it and
`R'_n(k, σ k) = 1` for every `k`. (This reading reproduces the worked example `a(8) = 13`.)

Conjecture (Mats Granvik, 2008): a(11) to a(30) are 11, 23, 13, 18, 19, 25, 17, 29, 19, 30,
26, 26, 23, 45, 27, 30, 32, 39, 29, 48.
-/

namespace OMA.S_oeis_a145110

open Finset

/-- One-based row and column indices. -/
abbrev Index (n : ℕ) := ↥(Icc 1 n)

/-- The Redheffer matrix with its entry `(n,n)` removed. -/
def B (n : ℕ) : Matrix (Index n) (Index n) ℕ := fun i j =>
  if (j.1 = 1 ∨ i.1 ∣ j.1) ∧ ¬(i.1 = n ∧ j.1 = n) then 1 else 0

/-- Positions occurring in a nonzero permutation term of the determinant. -/
noncomputable def contributingPositions (n : ℕ) : Finset (Index n × Index n) := by
  classical
  exact univ.filter fun p => ∃ σ : Equiv.Perm (Index n),
    σ p.1 = p.2 ∧ ∀ k, B n k (σ k) = 1

/-- A145110(n): the number of contributing entries. -/
noncomputable def a (n : ℕ) : ℕ := (contributingPositions n).card

theorem main :
    a 11 = 11 ∧ a 12 = 23 ∧ a 13 = 13 ∧ a 14 = 18 ∧ a 15 = 19 ∧
    a 16 = 25 ∧ a 17 = 17 ∧ a 18 = 29 ∧ a 19 = 19 ∧ a 20 = 30 ∧
    a 21 = 26 ∧ a 22 = 26 ∧ a 23 = 23 ∧ a 24 = 45 ∧ a 25 = 27 ∧
    a 26 = 30 ∧ a 27 = 32 ∧ a 28 = 39 ∧ a 29 = 29 ∧ a 30 = 48 := by
  sorry

end OMA.S_oeis_a145110

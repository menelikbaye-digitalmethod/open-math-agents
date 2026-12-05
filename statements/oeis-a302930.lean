import Mathlib

/-!
# OEIS A302930: Maximum number of 6's in an infinite Minesweeper grid with n mines

Source: https://oeis.org/A302930
Credit: Sudharsan Rajendiran

A302930(n) (offset 1) is the maximum number of 6's possible in an infinite Minesweeper grid with
`n` mines. Zhuorui He conjectured (Jun 27 2026) that for `n >= 6`,
`a(n) = Max_{i=2..floor(n/2)} floor((n - 2i)(i - 1)/i) = n + 1 - floor(sqrt(8n - 1))`.
We state both equalities.

Conventions: the grid is `ℤ × ℤ`; the neighbours of a cell are the 8 cells at king-move distance 1.
A mine configuration is a finite set `M` of `n` cells; a 6 is a cell not in `M` having exactly 6
neighbours in `M` (such a cell is a neighbour of some mine, so the 6's form a finite set). The
number of 6's is at most `8n`, so the maximum is the `sSup` of a bounded set of naturals.
Divisions and the square root are floor operations on naturals (`/` and `Nat.sqrt`).
-/

namespace OMA.S_oeis_a302930

/-- The 8 neighbours of a cell of `ℤ × ℤ`. -/
noncomputable def nbhd (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (c.1 - 1) (c.1 + 1) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 1)).erase c

/-- The 6's of the mine configuration `M`: non-mine cells with exactly 6 neighbouring mines. -/
noncomputable def sixes (M : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  ((M.biUnion nbhd) \ M).filter fun c => ((nbhd c).filter (· ∈ M)).card = 6

/-- A302930(n): the maximum number of 6's over all configurations of `n` mines. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (ℤ × ℤ), M.card = n ∧ (sixes M).card = k}

theorem main :
    ∀ n : ℕ, 6 ≤ n →
      a n = (Finset.Icc 2 (n / 2)).sup (fun i => (n - 2 * i) * (i - 1) / i) ∧
      (a n : ℤ) = n + 1 - Nat.sqrt (8 * n - 1) := by
  sorry

end OMA.S_oeis_a302930

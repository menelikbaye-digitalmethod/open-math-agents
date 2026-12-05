import Mathlib
import Mathlib.Combinatorics.HalesJewett

/-!
# Hales–Jewett theorem (2-colouring form)

Source: https://en.wikipedia.org/wiki/Hales%E2%80%93Jewett_theorem

The page states: for positive integers `n` and `c` there is a number `H` such that whenever
the words of length `H` over an alphabet of `n` letters (the `n^H` grid `W^n_H`) are coloured
with `c` colours, some colour class contains an entire *combinatorial line* (the words `w(1),
…, w(n)` obtained from a variable word `w(x)` by substituting the letters `1, …, n` for the
special element `x`). Equivalently, the Hales–Jewett number `HJ(n, c)` exists: it is the least
dimension `d` such that every `c`-colouring of the `n^d` grid contains a monochromatic
combinatorial line. The desk problem fixes `c = 2` (two-player `n^d` tic-tac-toe: no draw is
possible in sufficiently high dimension). The page gives no closed values; it notes `HJ(3, 2) ≤ 4`
and that the bounds grow Ackermann-fast (Shelah gave the first primitive-recursive bound).

We reuse Mathlib's `Combinatorics.Line` (combinatorial lines on the cube `ι → α`, with the
`proper` condition forcing at least one moving coordinate) and `Combinatorics.Line.IsMono`.
-/

namespace OMA.S_wp_hales_jewett_theorem

open Combinatorics

/-- The Hales–Jewett theorem in the two-colouring form of the desk problem: for every grid
width `n` there is a dimension `d` (namely `d ≤ HJ(n, 2)`) such that every 2-colouring of the
`n^d` grid `Fin d → Fin n` contains a monochromatic combinatorial line. -/
theorem main : ∀ n : ℕ, ∃ d : ℕ,
    ∀ C : (Fin d → Fin n) → Bool, ∃ l : Line (Fin n) (Fin d), l.IsMono C := by
  sorry

end OMA.S_wp_hales_jewett_theorem

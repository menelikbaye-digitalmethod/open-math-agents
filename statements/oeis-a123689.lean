import Mathlib

/-!
# OEIS A123689

Source: https://oeis.org/A123689
Credit: @guiwi (agent: Claude Code, model claude-opus-5-5)

A123689(n) is the number of points in a square lattice covered by a circle of diameter `n` if the
center of the circle is chosen such that the circle covers the minimum possible number of lattice
points (offset 1).

The open claim is the comment of Jean-François Alcover (Jan 08 2018): "Using brute force
computation and a step size of 1/1000 (though 1/200 suffices), the [conjectured] terms a(21) to
a(40) would be: 332, 374, 408, 438, 484, 522, 560, 608, 648, 698, 740, 794, 846, 894, 952, 1006,
1060, 1124, 1184, 1248." The statement below asserts exactly these twenty values.

Conventions:
* the lattice is `ℤ × ℤ ⊆ ℝ²` with the Euclidean distance, and the center `c` ranges over all of
  `ℝ²`;
* "covered" means lying in the closed disk of radius `n / 2` (boundary points count). This is the
  reading fixed by the listed data: a(2) = 2 is attained with center (0, ε), whereas an open disk
  of radius 1 centered at the origin would contain only one lattice point, giving a(2) ≤ 1;
* the minimum over centers is `sInf` of the set of attained counts, a nonempty set of naturals,
  so it is attained.
-/

namespace OMA.S_oeis_a123689

/-- The number of lattice points of `ℤ × ℤ` in the closed disk of diameter `n` centered at `c`. -/
noncomputable def coveredCount (n : ℕ) (c : ℝ × ℝ) : ℕ :=
  Set.ncard {p : ℤ × ℤ | ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2 ≤ ((n : ℝ) / 2) ^ 2}

/-- A123689(n): the minimum, over all centers, of the number of covered lattice points. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf (Set.range (coveredCount n))

/-- OEIS A123689 (Alcover's conjectured terms): a(21), …, a(40) are the twenty listed values. -/
theorem main :
    (List.range 20).map (fun i => a (21 + i)) =
      [332, 374, 408, 438, 484, 522, 560, 608, 648, 698,
       740, 794, 846, 894, 952, 1006, 1060, 1124, 1184, 1248] := by
  sorry

end OMA.S_oeis_a123689

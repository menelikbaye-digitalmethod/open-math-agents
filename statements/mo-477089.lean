import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Insert

/-!
# For which lattices L does the cluster of Voronoi regions abutting that of the origin have a lattice tiling of euclidean space?

Source: https://mathoverflow.net/questions/477089 (2024).
Credit: @yhay81

For a lattice `L`, let `C` be the union of the Voronoi region of `0` and the Voronoi regions
sharing a facet with it. The question asks which `L` have a sublattice `L'` whose translates of
`C` tile space, and gives two examples: for the Gaussian integers `C` is a plus-sign of `5`
squares, for the Eisenstein integers a rosette of `7` hexagons, and "in each case there is a
sublattice `L'` of `L` whose translations of `C` tile the complex plane".

Both examples are stated here. The Voronoi regions of `L` tile the plane, so a union of them
is described by the set of lattice points whose regions it contains, and the translates of `C`
by `L'` tile the plane exactly when every lattice point lies in exactly one translate. In
coordinates (`a + b i` resp. `a + b ω`, `ω = e^{2πi/3}`), `L = ℤ × ℤ`, and `C` is
`{0, ±(1,0), ±(0,1)}` for the Gaussian integers and `{0, ±(1,0), ±(0,1), ±(1,1)}` for the
Eisenstein integers (the neighbours `±1, ±ω, ±ω² = ∓(1 + ω)` of `0`). For each, there is an
additive subgroup `L'` such that every `z ∈ ℤ × ℤ` is `l + p` for exactly one pair `(l, p)`
with `l ∈ L'` and `p ∈ C`.

Not stated here: the classification asked for general lattices.
-/

namespace OMA.S_mo_477089

/-- The plus-shaped cluster of the square lattice. -/
def plus : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The seven-hexagon rosette of the Eisenstein lattice, in the basis `1, ω`. -/
def rosette : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

/-- Both clusters tile the plane by translations along a sublattice. -/
theorem main :
    (∃ L' : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ,
      ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ L' ∧ q.2 ∈ plus ∧ q.1 + q.2 = z) ∧
    (∃ L' : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ,
      ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ L' ∧ q.2 ∈ rosette ∧ q.1 + q.2 = z) := by
  sorry

end OMA.S_mo_477089

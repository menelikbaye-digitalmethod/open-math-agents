import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Defs

/-!
# Regular cross-sections of a dodecahedron; analogous sections of 4-polytopes

Source: https://mathoverflow.net/questions/161877 (2014).
Credit: @yhay81

The question asks which regular polygons occur as plane cross-sections of the dodecahedron. A
comment suspects that if a polytope `S` is a slice of a polyhedron `P`, then the symmetry group
of `S` is a subgroup of the symmetry group of `P`. A second comment refutes this: the square
is a slice of the dodecahedron, but its symmetry group `D₈` (dihedral, of order 8) is not a
subgroup of the symmetry group `C₂ × A₅` of the dodecahedron, since the subgroups of order 8 of
the latter are its Sylow 2-subgroups `C₂ × C₂ × C₂`.

Stated here: the group-theoretic part of that refutation. There is no injective group
homomorphism from `DihedralGroup 4` (the symmetry group of the square, of order 8) into
`C₂ × A₅`, written `Multiplicative (ZMod 2) × alternatingGroup (Fin 5)`.

Not stated here: the identification of the symmetry groups of the square and the dodecahedron,
the existence of the square slice, the description of the Sylow 2-subgroups, and the questions
Q1 and Q2 about regular 7-, 8-, 9-gon sections and sections of 4-polytopes.
-/

namespace OMA.S_mo_161877

/-- `D₈` does not embed into `C₂ × A₅`. -/
theorem main :
    ¬ ∃ f : DihedralGroup 4 →* Multiplicative (ZMod 2) × alternatingGroup (Fin 5),
      Function.Injective f := by
  sorry

end OMA.S_mo_161877

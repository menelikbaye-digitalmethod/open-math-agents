import Mathlib

/-!
# A finitely presented residually finite group that is not virtually residually solvable

Source: https://mathoverflow.net/questions/491978
-- Credit: @max-otc

The question asks for a finitely presented residually finite group `G` such that no finite
index subgroup of `G` is residually solvable (the solvable quotients need not be finite).

Conventions: a group is finitely presented if it is isomorphic to `PresentedGroup rels` for a
finite set `rels` of relators in a free group on `Fin n`. Here the statement takes `G` to be
`PresentedGroup rels` for such data. A group `H` is residually finite if every nontrivial element
lies outside some finite index normal subgroup. A group `H` is residually solvable if every
nontrivial element lies outside some term of the derived series (equivalently, outside a normal
subgroup with solvable quotient).
-/

namespace OMA.S_mo_491978

/-- `H` is residually finite: each nontrivial element is missed by a finite index normal
subgroup. -/
def ResiduallyFinite (H : Type) [Group H] : Prop :=
  ∀ g : H, g ≠ 1 → ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-- `H` is residually solvable: each nontrivial element is missed by some term of the derived
series. -/
def ResiduallySolvable (H : Type) [Group H] : Prop :=
  ∀ g : H, g ≠ 1 → ∃ n : ℕ, g ∉ derivedSeries H n

theorem main :
    ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))),
      rels.Finite ∧
      ResiduallyFinite (PresentedGroup rels) ∧
      ∀ H : Subgroup (PresentedGroup rels), H.FiniteIndex → ¬ ResiduallySolvable H := by
  sorry

end OMA.S_mo_491978

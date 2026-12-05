import Mathlib

/-!
# The obstruction to extending a group two-cocycle

Source: https://mathoverflow.net/questions/177678
Credit: @marcusbuffett
-/

namespace OMA.S_mo_177678

open scoped BigOperators

open FreeAbelianGroup

/-- The cocycle relations for trivial coefficients, in additive notation. -/
def relations (G : Type*) [Group G] : AddSubgroup (FreeAbelianGroup (G × G)) :=
  AddSubgroup.closure {r | ∃ x y z : G,
    r = of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))}

def Cocycle {G : Type*} [Group G] (a : G × G → Additive ℂˣ) : Prop :=
  ∀ x y z, a (x, y) + a (x * y, z) = a (x, y * z) + a (y, z)

/-- The obstruction is a relation among pairs in the subgroup that holds
in the ambient cocycle presentation but on which the given cocycle is nonzero.
The right hand side tests restriction up to a coboundary. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] (K : Subgroup G)
    (b : K × K → Additive ℂˣ), Cocycle b →
    let j := (QuotientAddGroup.mk' (relations G)).comp
      (FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G)))
    j.ker ≤ (FreeAbelianGroup.lift b).ker ↔
      ∃ a : G × G → Additive ℂˣ, Cocycle a ∧
        ∃ c : K → Additive ℂˣ, ∀ x y : K,
          a ((x : G), (y : G)) - b (x, y) = c x + c y - c (x * y) := by
  sorry

end OMA.S_mo_177678

import Mathlib

/-! # Proposition 4.3.8 Qing Liu about flat morphisms of schemes

The complement of the closure of the generic fiber does not dominate the base.
Source: https://mathoverflow.net/questions/460641
-/
namespace OMA.S_mo_460641
open AlgebraicGeometry CategoryTheory Set Topology

theorem main : ∀ {X Y : Scheme} (f : X ⟶ Y) [Flat f] [IrreducibleSpace Y]
    (η : Y) (_ : IsGenericPoint η univ) [IrreducibleSpace (f.fiber η)],
    ¬ Dense (f '' (closure (range (f.fiberι η)))ᶜ) := by sorry

end OMA.S_mo_460641

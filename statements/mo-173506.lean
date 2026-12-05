import Mathlib

/-! # When does prolongation preserve sheaves?
Source: https://mathoverflow.net/questions/173506

A sufficient criterion for ordinary sites: the functor has a continuous left adjoint.
No subcanonicality assumption is required.
-/
namespace OMA.S_mo_173506
open CategoryTheory
universe u

theorem main : ∀ {C D : Type u} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (f : C ⥤ D) [f.IsContinuous J K] (g : D ⥤ C) (adj : g ⊣ f)
    [g.IsContinuous K J] (P : Cᵒᵖ ⥤ Type u) (hP : Presheaf.IsSheaf J P),
    Presheaf.IsSheaf K (f.op.lan.obj P) := by sorry
end OMA.S_mo_173506

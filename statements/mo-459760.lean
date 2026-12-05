import Mathlib

/-!
# G-modules and modules over the category of simplices of NG

Source: https://mathoverflow.net/questions/459760
Credit: @Aryan-Poonacha

‘However, is (in the above sense) Δ(NG)-Mod larger than G-Mod?’ Yes,
for every group. Modules are covariant diagrams of abelian groups, presented
as ℤ-modules. The category of simplices is the opposite category of elements
of the nerve. The standard restriction convention reads y = c* x for an arrow
from y to x over c. The embedding pulls diagrams back along the last-vertex
functor. The follow-up characterization is left out. There was no accepted
answer on 2026-11-29 UTC. The answer and proof are this submission's own.
-/

namespace OMA.S_mo_459760

open CategoryTheory Opposite

abbrev Simplices (G : Type*) [Group G] := (nerve (SingleObj G)).Elementsᵒᵖ

def lastVertex (G : Type*) [Group G] : Simplices G ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {X Y} f := Y.unop.snd.map (homOfLE
    (Fin.le_last (f.unop.val.unop.toOrderHom (Fin.last X.unop.fst.unop.len))))
  map_id X := by
    exact X.unop.snd.map_id _
  map_comp {X Y Z} f g := by
    let i := f.unop.val.unop.toOrderHom (Fin.last X.unop.fst.unop.len)
    let j := Fin.last Y.unop.fst.unop.len
    let c := g.unop.val.unop.toOrderHom
    let k := Fin.last Z.unop.fst.unop.len
    have hij : i ≤ j := Fin.le_last _
    have hjk : c j ≤ k := Fin.le_last _
    have he := congrArg
      (fun T : ComposableArrows (SingleObj G) Y.unop.fst.unop.len =>
        (T.map (homOfLE hij) : G)) g.unop.property
    change (Z.unop.snd.map (homOfLE (c.monotone hij)) : G) = Y.unop.snd.map (homOfLE hij) at he
    change (Z.unop.snd.map (homOfLE ((c.monotone hij).trans hjk)) : G) =
      (Z.unop.snd.map (homOfLE hjk) : G) * (Y.unop.snd.map (homOfLE hij) : G)
    rw [← he]
    exact Z.unop.snd.map_comp (homOfLE (c.monotone hij)) (homOfLE hjk)

theorem main : ∀ (G : Type) [Group G],
    ∃ M : Simplices G ⥤ ModuleCat.{0} ℤ,
      ∀ A : SingleObj G ⥤ ModuleCat.{0} ℤ, ¬ Nonempty (M ≅ lastVertex G ⋙ A) := by
  sorry

end OMA.S_mo_459760

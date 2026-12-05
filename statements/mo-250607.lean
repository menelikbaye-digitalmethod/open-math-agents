import Mathlib
/-! # Why T' dosen't have projective direct summand?
https://mathoverflow.net/questions/250607

Presentation-level formulation for the transpose: `f` is the first differential
of a minimal projective presentation (here of D of the cosyzygy). `P` is
the category of finite projectives, `F` includes it in modules and `G`
realizes its opposite as the dual projectives in opposite-side modules.
The transpose is the cokernel of the dual differential. Right minimality
of `f` follows since its corestriction onto its image is a projective cover.
-/
namespace OMA.S_mo_250607
open CategoryTheory CategoryTheory.Limits Opposite
 theorem main : ∀ {P C B : Type*} [Category P] [Category C] [Category B]
    [Preadditive B] [HasCokernels B] (F : P ⥤ C) (G : Pᵒᵖ ⥤ B) [G.Full] [G.Faithful]
    {X Y : P} (f : X ⟶ Y)
    (minimal : ∀ h : F.obj X ⟶ F.obj X, h ≫ F.map f = F.map f → IsIso h)
    [F.ReflectsIsomorphisms] {J : B} [Projective J]
    (i : J ⟶ cokernel (G.map f.op)) (p : cokernel (G.map f.op) ⟶ J),
    i ≫ p = 𝟙 J → 𝟙 J = 0 := by sorry
end OMA.S_mo_250607

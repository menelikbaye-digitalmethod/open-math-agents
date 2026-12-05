import OMAStatements.S_mo_409691
import Mathlib
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits OMA.S_mo_409691
private noncomputable def restr {C D E : Type*} [Category* C] [Category* D] [Category* E] (T : C ⥤ D) {K L : D ⥤ E} (a : K ⟶ L) (h : ∀ X, IsIso (a.app (T.obj X))) : T ⋙ K ≅ T ⋙ L := NatIso.ofComponents (fun X => asIso (a.app (T.obj X))) (fun m => a.naturality (T.map m))
 theorem OMA.solution : type_of% @OMA.S_mo_409691.main := by
  intro A B _ _ _ _ _ _ F G H _ _ _ _ _ _ e RF LG LH f g h _ _ _ T r hf hg hfG hhF
  let w := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let q := DerivedCategory.Q (C := A)
  let b := DerivedCategory.Q (C := B)
  let E : cx G ⋙ cx F ≅ cx F ⋙ cx H := mapHomologicalComplexCompIso e _ ≪≫ (mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) _).symm
  let i := restr T g hg
  let j := restr (T ⋙ cx G) f hfG
  let k := restr T f hf
  let l := restr (T ⋙ cx F) h hhF
  let p : q ⋙ LG ⋙ RF ≅ q ⋙ RF ⋙ LH := isoWhiskerRight r.symm (LG ⋙ RF) ≪≫ isoWhiskerRight i RF ≪≫ j.symm ≪≫ isoWhiskerLeft T (isoWhiskerRight E b) ≪≫ l.symm ≪≫ isoWhiskerRight k LH ≪≫ isoWhiskerRight r (RF ⋙ LH)
  exact ⟨Localization.liftNatIso q w _ _ _ _ p⟩

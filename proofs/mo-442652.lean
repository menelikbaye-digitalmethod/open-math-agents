import OMAStatements.S_mo_442652
import Mathlib
open CategoryTheory OMA.S_mo_442652
private theorem transportChain {C : Type*} [Category C] {A B D X Y : C}
    (h : A = B) (k : B = D) (f : D ⟶ X) (l : X = Y) (r : Y = X) (t : A = D) :
    eqToHom h ≫ eqToHom k ≫ f ≫ eqToHom l ≫ eqToHom r = eqToHom t ≫ f := by
  subst B
  subst D
  subst Y
  simp
 theorem OMA.solution : type_of% @OMA.S_mo_442652.main := by
  intro C _ E _ J p _ H X S hS
  letI := H X S hS
  refine ⟨?_, fun s t => ⟨(restrict S p).map_injective, (restrict S p).map_surjective⟩⟩
  intro d
  let s := (restrict S p).objPreimage d
  let b : (restrict S p).obj s ≅ d := (restrict S p).objObjPreimageIso d
  let T := Over.mk (𝟙 X)
  let m (i : _) : (sub S).obj i ⟶ T := Over.homMk ((sub S).obj i).hom (by simp [T])
  let e : p.obj (s.lift.obj T) = X := congrArg (fun F => Functor.obj F T) s.baseEq
  let n : d.lift ⟶ sub S ⋙ s.lift := b.inv.tr
  let a (i : _) : d.lift.obj i ⟶ s.lift.obj ((sub S).obj i) := n.app i
  refine ⟨s.lift.obj T, e, fun i => a i ≫ s.lift.map (m i), ?_, ?_⟩
  · intro i
    have hm := CategoryTheory.Functor.congr_hom s.baseEq (m i)
    simp only [Functor.comp_map] at hm
    dsimp only
    have ha : p.map (a i) = eqToHom _ := b.inv.base i
    rw [p.map_comp, ha, hm]
    simp only [Category.assoc]
    exact transportChain _ _ ((sub S).obj i).hom _ _ _
  · intro i j f
    have hn : d.lift.map f ≫ a j = a i ≫ s.lift.map ((sub S).map f) := n.naturality f
    have hf : (sub S).map f ≫ m j = m i := by
      ext
      exact Over.w ((sub S).map f)
    change d.lift.map f ≫ a j ≫ s.lift.map (m j) = a i ≫ s.lift.map (m i)
    rw [← Category.assoc, hn, Category.assoc, ← s.lift.map_comp, hf]

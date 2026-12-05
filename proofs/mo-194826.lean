import OMAStatements.S_mo_194826
import Mathlib
namespace OMA.S_mo_194826
private theorem mext {A B} {f g : Mor A B} (h : f.s = g.s) (h' : f.t = g.t) : f = g := by cases f; cases g; congr
private abbrev Z := (⊥ : Submodule ℚ ℚ)
private abbrev K (A : Rep) : Rep := ⟨ModuleCat.of ℚ (LinearMap.ker A.d), ModuleCat.of ℚ Z, inferInstance, inferInstance, 0⟩
private def km {A B} (f : Mor A B) : Mor (K A) (K B) where
  s := { toFun := fun x => ⟨f.s x.val, by rw [LinearMap.mem_ker,f.comm,show A.d x.val = 0 from x.property,map_zero]⟩
         map_add' := fun x y => Subtype.ext (map_add f.s _ _)
         map_smul' := fun r x => Subtype.ext (map_smul f.s _ _) }
  t := 0
  comm := fun _ => rfl
private def F : AF where
  obj := K
  map := km
  mid := by
    intro X
    apply mext
    · apply LinearMap.ext; intro x; rfl
    · apply LinearMap.ext; intro x; exact Subsingleton.elim (α := Z) _ _
  mcomp := by intros; apply mext <;> rfl
  madd := by
    intros
    apply mext
    · apply LinearMap.ext; intro x; rfl
    · apply LinearMap.ext; intro x; exact Subsingleton.elim (α := Z) _ _
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev O := ModuleCat.of ℚ Z
private abbrev A : Rep := ⟨O,Q,inferInstance,inferInstance,0⟩
private abbrev B : Rep := ⟨Q,Q,inferInstance,inferInstance,LinearMap.id⟩
private abbrev C : Rep := ⟨Q,O,inferInstance,inferInstance,0⟩
private def i : Mor A B := ⟨0,LinearMap.id,fun _ => rfl⟩
private def p : Mor B C := ⟨LinearMap.id,0,fun _ => rfl⟩
end OMA.S_mo_194826
open OMA.S_mo_194826 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194826.main) := by
  intro h
  have hp : PureF F := by
    intro X
    constructor
    · intro hs
      change Subsingleton (LinearMap.ker X.d)
      infer_instance
    · intro
      change Subsingleton Z
      infer_instance
  have he : SES i p := by
    refine ⟨fun _ _ _ => Subsingleton.elim (α := Z) _ _,fun _ _ h => h, ?_, ?_, fun x => ⟨x,rfl⟩, fun x => ⟨0, Subsingleton.elim (α := Z) _ _⟩⟩
    · change LinearMap.range (0 : O →ₗ[ℚ] Q) = LinearMap.ker LinearMap.id
      simp
    · change LinearMap.range LinearMap.id = LinearMap.ker (0 : Q →ₗ[ℚ] O)
      simp
  let y : LinearMap.ker C.d := ⟨(1 : ℚ), rfl⟩
  obtain ⟨x,hx⟩ := (h F hp i p he).2.2.2.2.1 y
  have hz : @Eq ℚ x.val 0 := x.property
  have ho : @Eq ℚ x.val 1 := congrArg (fun z : LinearMap.ker C.d => z.val) hx
  exact zero_ne_one (hz.symm.trans ho)

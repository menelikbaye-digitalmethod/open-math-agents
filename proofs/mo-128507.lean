import OMAStatements.S_mo_128507
import Mathlib
namespace Construction
variable (A B : Type) [Semigroup A] [TopologicalSpace A] [Semigroup B] [TopologicalSpace B]
private structure Test where
  X : Type
  [s : Semigroup X]
  [t : TopologicalSpace X]
  [c : ContinuousMul X]
  f : A →ₙ* X
  g : B →ₙ* X
  cf : Continuous f
  cg : Continuous g
private instance (d : Test A B) : Semigroup d.X := d.s
private instance (d : Test A B) : TopologicalSpace d.X := d.t
private instance (d : Test A B) : ContinuousMul d.X := d.c
private abbrev Y := (d : Test A B) → d.X
private abbrev W := FreeSemigroup (A ⊕ B)
private def ev : W A B →ₙ* Y A B := FreeSemigroup.lift (Sum.elim (fun a d => d.f a) (fun b d => d.g b))
private abbrev R := (ev A B).srange
private def left : A →ₙ* R A B where
  toFun a := ⟨fun d => d.f a, FreeSemigroup.of (.inl a), rfl⟩
  map_mul' a b := Subtype.ext (funext fun d => d.f.map_mul a b)
private def right : B →ₙ* R A B where
  toFun b := ⟨fun d => d.g b, FreeSemigroup.of (.inr b), rfl⟩
  map_mul' a b := Subtype.ext (funext fun d => d.g.map_mul a b)
private def project (d : Test A B) : R A B →ₙ* d.X where
  toFun x := x.val d
  map_mul' _ _ := rfl
private lemma uniq (d : Test A B) (h : R A B →ₙ* d.X) (hi : h.comp (left A B) = d.f) (hj : h.comp (right A B) = d.g) : h = project A B d := by
  let e := (ev A B).srangeRestrict
  have eq : h.comp e = (project A B d).comp e := by
    apply FreeSemigroup.hom_ext
    funext z
    cases z with
    | inl a => exact DFunLike.congr_fun hi a
    | inr b => exact DFunLike.congr_fun hj b
  ext ⟨x,w,hw⟩
  subst x
  exact DFunLike.congr_fun eq w
end Construction
open Construction
 theorem OMA.solution : type_of% @OMA.S_mo_128507.main := by
  intro A B _ _ _ _ _ _
  let r := R A B
  letI : Small.{0} r := small_of_surjective (f := (ev A B).srangeRestrict) (by intro ⟨x,w,hw⟩; exact ⟨w,Subtype.ext hw⟩)
  let E := (equivShrink r).symm
  letI := E.semigroup
  letI := TopologicalSpace.induced E inferInstance
  let M : Shrink r ≃* r := E.mulEquiv
  have ce : Continuous M := continuous_induced_dom
  have cs : Continuous M.symm := by
    apply continuous_induced_rng.mpr
    change Continuous (M ∘ M.symm)
    simp only [Function.comp_def, M.apply_symm_apply]
    exact continuous_id
  letI : ContinuousMul (Shrink r) := ⟨by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : Shrink r × Shrink r => M (p.1 * p.2))
    simp only [map_mul]
    exact (ce.comp continuous_fst).mul (ce.comp continuous_snd)⟩
  refine ⟨Shrink r, inferInstance, inferInstance, inferInstance, M.symm.toMulHom.comp (left A B), M.symm.toMulHom.comp (right A B), cs.comp ?_, cs.comp ?_, ?_⟩
  · exact Continuous.subtype_mk (continuous_pi fun d => d.cf) _
  · exact Continuous.subtype_mk (continuous_pi fun d => d.cg) _
  · intro X _ _ _ f g cf cg
    let d : Test A B := ⟨X,f,g,cf,cg⟩
    refine ⟨(project A B d).comp M.toMulHom, ⟨((continuous_apply d).comp continuous_subtype_val).comp ce, ?_, ?_⟩, ?_⟩
    · ext a; exact congrArg (project A B d) (M.apply_symm_apply _)
    · ext b; exact congrArg (project A B d) (M.apply_symm_apply _)
    · intro h ⟨_,hi,hj⟩
      have he := uniq A B d (h.comp M.symm.toMulHom) hi hj
      ext x
      simpa using DFunLike.congr_fun he (M x)

import OMAStatements.S_mo_253402
import Mathlib
namespace Counter
open OMA.S_mo_253402
structure D where
  shift : Bool
  left : Bool
  right : Bool
  deriving DecidableEq, Fintype
private def bit (g : D) (s : Bool) := if s then g.right else g.left
private def dest (g : D) (s : Bool) := xor s g.shift
instance : Group D where
  one := ⟨false,false,false⟩
  mul g h := ⟨xor h.shift g.shift, xor h.left (bit g (dest h false)), xor h.right (bit g (dest h true))⟩
  inv g := ⟨g.shift, bit g (dest g false), bit g (dest g true)⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
instance : MulAction D Bool where
  smul := dest
  one_smul := by decide
  mul_smul := by decide
abbrev I := Bool × Bool
private def f (mixed : Bool) (g : D) (s : Bool) (p : I) : I :=
  (p.1, xor p.2 (bit g (xor s (mixed && p.1))))
private def perm (m : Bool) (g : D) (s : Bool) : Equiv.Perm I where
  toFun := f m g s
  invFun := f m g s
  left_inv := by revert m g s; decide
  right_inv := by revert m g s; decide
private noncomputable def bundle (m : Bool) : Transport D Bool I where
  T g s := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (perm m g s)
  oneT s := by apply LinearIsometryEquiv.ext; intro x; ext p; apply congrArg (fun i : I => x i); revert m s p; decide
  mulT g h s := by apply LinearIsometryEquiv.ext; intro x; ext p; apply congrArg (fun i : I => x i); revert m g h s p; decide
private def sw (p : Bool × I) : Bool × I := (xor p.1 p.2.1,p.2)
private def swap : Equiv.Perm (Bool × I) where
  toFun := sw
  invFun := sw
  left_inv := by decide
  right_inv := by decide
private theorem equivSec : ∃ w : U (Bool × I), ∀ g : D, g • false = false → ∀ x, w (act (bundle false) g x) = act (bundle true) g (w x) := by
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swap, ?_⟩
  intro g hg x
  ext p
  change x (g⁻¹ • (sw p).1, f false g (g⁻¹ • (sw p).1) (sw p).2) = x (sw (g⁻¹ • p.1, f true g (g⁻¹ • p.1) p.2))
  apply congrArg (fun i : Bool × I => x i)
  revert p hg g
  decide
end Counter
open Counter OMA.S_mo_253402 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253402.main) := by
  intro h
  have tr : ∀ s : Bool, ∃ g : D, g • false = s := by decide
  obtain ⟨e,u,_,hu⟩ := (h D Bool I false tr (bundle false) (bundle true)).mpr equivSec
  let g : D := ⟨false,false,true⟩
  have hg : g • false = false := rfl
  have hi (v : E I) : (bundle false).T g false v = v := by ext p; apply congrArg (fun i : I => v i); revert p; decide
  have hall (v : E I) : v = (bundle true).T g (e false) v := by
    obtain ⟨y,rfl⟩ := (u false).surjective v
    simpa only [hg, hi] using hu g false y
  let v : E I := WithLp.toLp 2 fun p => if p.2 then 1 else 0
  have hh := congrArg (fun z : E I => z (!e false,false)) (hall v)
  change (0 : ℂ) = (if (f true g (e false) (!e false,false)).2 then 1 else 0) at hh
  have he : (f true g (e false) (!e false,false)).2 = true := by cases e false <;> rfl
  rw [he] at hh
  norm_num at hh

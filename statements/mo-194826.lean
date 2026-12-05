import Mathlib
/-! # Exactness of pure functors
https://mathoverflow.net/questions/194826

Test the proposed implication on the mixed category of finite rational arrow representations.
The two graded pieces are the target (weight zero) and the source (weight one).
Kernels, images and cokernels are computed at each vertex. -/
namespace OMA.S_mo_194826
structure Rep where
  s : ModuleCat.{0} ℚ
  t : ModuleCat.{0} ℚ
  fs : FiniteDimensional ℚ s
  ft : FiniteDimensional ℚ t
  d : s →ₗ[ℚ] t
instance (A : Rep) : FiniteDimensional ℚ A.s := A.fs
instance (A : Rep) : FiniteDimensional ℚ A.t := A.ft
structure Mor (A B : Rep) where
  s : A.s →ₗ[ℚ] B.s
  t : A.t →ₗ[ℚ] B.t
  comm : ∀ x, B.d (s x) = t (A.d x)
def ident (A : Rep) : Mor A A := ⟨LinearMap.id, LinearMap.id, fun _ => rfl⟩
def comp {A B C} (g : Mor B C) (f : Mor A B) : Mor A C := ⟨g.s.comp f.s,g.t.comp f.t,fun x => (g.comm _).trans (congrArg g.t (f.comm x))⟩
def plus {A B} (f g : Mor A B) : Mor A B := ⟨f.s+g.s,f.t+g.t,fun x => by simp [f.comm,g.comm]⟩
structure AF where
  obj : Rep → Rep
  map : ∀ {A B}, Mor A B → Mor (obj A) (obj B)
  mid : ∀ A, map (ident A) = ident (obj A)
  mcomp : ∀ {A B C} (g : Mor B C) (f : Mor A B), map (comp g f) = comp (map g) (map f)
  madd : ∀ {A B} (f g : Mor A B), map (plus f g) = plus (map f) (map g)
def PureF (F : AF) := ∀ A, (Subsingleton A.s → Subsingleton (F.obj A).s) ∧ (Subsingleton A.t → Subsingleton (F.obj A).t)
def SES {A B C : Rep} (f : Mor A B) (g : Mor B C) := Function.Injective f.s ∧ Function.Injective f.t ∧ LinearMap.range f.s = LinearMap.ker g.s ∧ LinearMap.range f.t = LinearMap.ker g.t ∧ Function.Surjective g.s ∧ Function.Surjective g.t
theorem main : ∀ F : AF, PureF F → ∀ {A B C} (f : Mor A B) (g : Mor B C), SES f g → SES (F.map f) (F.map g) := by sorry
end OMA.S_mo_194826

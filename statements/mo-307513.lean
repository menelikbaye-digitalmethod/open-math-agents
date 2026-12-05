import Mathlib
/-! # Generalisation of the notion of operad
https://mathoverflow.net/questions/307513

Relative models of a two-sorted term theory (cartesian operad): preserve variable projections and simultaneous substitution, fix the base operations, and impose the Lie–Rinehart relations on the remaining generators. -/
namespace OMA.S_mo_307513
inductive S | a | v
open S
inductive Op : S → S → S → Type
| add (s) : Op s s s
| mul : Op a a a
| act : Op a v v
| br : Op v v v
| anc : Op v a a
inductive T (K : Type) (X : S → Type) : S → Type
| var {s} : X s → T K X s
| one : T K X a
| zero (s) : T K X s
| scale {s} : K → T K X s → T K X s
| bin {i j s} : Op i j s → T K X i → T K X j → T K X s
def subst {K X Y} (f : ∀ s, X s → T K Y s) : ∀ {s}, T K X s → T K Y s
| _, .var x => f _ x
| _, .one => .one
| _, .zero s => .zero s
| _, .scale k x => .scale k (subst f x)
| _, .bin o x y => .bin o (subst f x) (subst f y)
abbrev D (A V : Type) : S → Type | a => A | v => V
variable (K A V : Type) [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V] [Module A V] [tower : IsScalarTower K A V]
structure Laws (b : V → V → V) (h : V → A → A) : Prop where
  alt : ∀ x, b x x = 0
  jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z)
  deriv : ∀ x r t, h x (r*t) = r * h x t + t * h x r
  alin : ∀ r x t, h (r • x) t = r * h x t
  morph : ∀ x y r, h (b x y) r = h x (h y r) - h y (h x r)
  leib : ∀ x r y, b x (r • y) = r • b x y + h x r • y
structure LR where
  bracket : V →ₗ[K] V →ₗ[K] V
  anchor : V →ₗ[K] A →ₗ[K] A
  laws : Laws A V (fun x y => bracket x y) (fun x r => anchor x r)
abbrev E := ∀ (X : S → Type) (s), T K X s → (∀ i, X i → D A V i) → D A V s
variable {K A V}
def B (e : E K A V) {i j s} (o : Op i j s) (x : D A V i) (y : D A V j) : D A V s := e _ _ (.bin o (.var x) (.var y)) (fun _ z => z)
structure Model where
  interp : E K A V
  proj : ∀ X s (x : X s) f, interp X s (.var x) f = f s x
  comp : ∀ X Y s (t : T K X s) (g : ∀ i, X i → T K Y i) f, interp Y s (subst g t) f = interp X s t (fun i z => interp Y i (g i z) f)
  one : ∀ X f, interp X a .one f = (1:A)
  zeroA : ∀ X f, interp X a (.zero _) f = (0:A)
  zeroV : ∀ X f, interp X v (.zero _) f = (0:V)
  scaleA : ∀ X k t f, interp X a (.scale k t) f = k • interp X a t f
  scaleV : ∀ X k t f, interp X v (.scale k t) f = k • interp X v t f
  addA : ∀ x y, B interp (.add a) x y = x + y
  addV : ∀ x y, B interp (.add v) x y = x + y
  mul : ∀ x y, B interp .mul x y = x*y
  act : ∀ x y, B interp .act x y = x • y
  bilB : IsBilinearMap K (B interp .br)
  bilH : IsBilinearMap K (B interp .anc)
  laws : Laws A V (B interp .br) (B interp .anc)
include tower in
theorem main : ∃ e : Model (K:=K) (A:=A) (V:=V) ≃ LR K A V, ∀ m, (∀ x y, (e m).bracket x y = B m.interp .br x y) ∧ (∀ x r, (e m).anchor x r = B m.interp .anc x r) := by sorry
end OMA.S_mo_307513

import Mathlib
/-! # Differential on internal tangent spaces
https://mathoverflow.net/questions/370007

We use the generators-and-relations presentation of the colimit in real vector spaces
(the colimit need not itself be finite dimensional). Plot predicates may be arbitrary:
the construction in particular applies to the plots of any diffeology.
-/
namespace OMA.S_mo_370007
open scoped ContDiff
abbrev E (n : ℕ) := Fin n → ℝ
structure Dom where
  n : ℕ
  U : Set (E n)
  op : IsOpen U
  conn : IsConnected U
  origin : 0 ∈ U
structure Space where
  X : Type
  x : X
  plot : (D : Dom) → (D.U → X) → Prop
structure Plot (A : Space) where
  D : Dom
  p : D.U → A.X
  valid : A.plot D p
  pointed : p ⟨0,D.origin⟩ = A.x
structure Map (A B : Space) where
  f : A.X → B.X
  pointed : f A.x = B.x
  smooth : ∀ (D) (p), A.plot D p → B.plot D (f ∘ p)
abbrev push {A B} (f : Map A B) (p : Plot A) : Plot B :=
  ⟨p.D, f.f ∘ p.p, f.smooth _ _ p.valid, by simp [p.pointed, f.pointed]⟩
def ident (A) : Map A A := ⟨id,rfl,fun _ _ h => h⟩
def comp {A B C} (g : Map B C) (f : Map A B) : Map A C :=
  ⟨g.f ∘ f.f, by simp [f.pointed,g.pointed], fun _ _ h => g.smooth _ _ (f.smooth _ _ h)⟩
abbrev Gen (A) := (p : Plot A) × E p.D.n
abbrev Free (A) := Gen A →₀ ℝ
noncomputable def gen {A} (p : Plot A) (v : E p.D.n) : Free A := Finsupp.single ⟨p,v⟩ 1
inductive Rel (A : Space) : Free A → Prop
| add (p) (v w) : Rel A (gen p (v+w) - gen p v - gen p w)
| scale (p) (r : ℝ) (v) : Rel A (gen p (r • v) - r • gen p v)
| change (p q : Plot A) (h : E p.D.n → E q.D.n) (sm : ContDiffOn ℝ ∞ h p.D.U)
    (hz : h 0 = 0) (maps : Set.MapsTo h p.D.U q.D.U)
    (triangle : ∀ z : p.D.U, q.p ⟨h z,maps z.property⟩ = p.p z) (v) :
    Rel A (gen p v - gen q (fderiv ℝ h 0 v))
noncomputable def relations (A : Space) : Submodule ℝ (Free A) := Submodule.span ℝ {v | Rel A v}
abbrev Tangent (A) := Free A ⧸ relations A
noncomputable def inc {A} (p : Plot A) (v : E p.D.n) : Tangent A := (relations A).mkQ (gen p v)
theorem main : ∃ d : (A B : Space) → Map A B → Tangent A →ₗ[ℝ] Tangent B,
  (∀ A B f (p : Plot A) v, d A B f (inc p v) = inc (push f p) v) ∧
  (∀ A, d A A (ident A) = LinearMap.id) ∧
  (∀ A B C f g, d A C (comp g f) = (d B C g).comp (d A B f)) := by sorry
end OMA.S_mo_370007

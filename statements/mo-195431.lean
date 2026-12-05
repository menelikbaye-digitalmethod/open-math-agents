import Mathlib
/-! # Homology theory for affine and projective algebraic sets?
https://mathoverflow.net/questions/195431

Polynomial plots of the affine algebraic simplex. We model barycentric coordinates
as a linear functional on vertex labels taking the constant one to one.
-/
namespace OMA.S_mo_195431
open CategoryTheory
variable (K : Type) [Field K]
def Delta (a : SimplexCategory) := {L : (Fin (a.len+1) → K) →ₗ[K] K // L (fun _ => 1) = 1}
def push {a b : SimplexCategory} (f : a ⟶ b) (t : Delta K a) : Delta K b :=
  ⟨{ toFun := fun w => t.val (w ∘ f.toOrderHom)
     map_add' := fun _ _ => t.val.map_add _ _
     map_smul' := fun c _ => t.val.map_smul c _ }, t.property⟩
inductive Scalar (a : SimplexCategory) : (Delta K a → K) → Prop
| const (c : K) : Scalar a (fun _ => c)
| coord (v : Fin (a.len+1) → K) : Scalar a (fun t => t.val v)
| add {f g} : Scalar a f → Scalar a g → Scalar a (f+g)
| mul {f g} : Scalar a f → Scalar a g → Scalar a (f*g)
def Aff {m r : ℕ} (F : Fin r → MvPolynomial (Fin m) K) := {x : Fin m → K // ∀ i, MvPolynomial.eval x (F i) = 0}
def rayRel {m : ℕ} (x y : Fin (m+1) → K) := ∃ c : Kˣ, y = c.val • x
def Proj {m r : ℕ} (F : Fin r → MvPolynomial (Fin (m+1)) K) := Quot (fun x y : {v : Fin (m+1) → K // v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (F i) = 0} => rayRel K x.val y.val)
def APlot {m r} (F : Fin r → MvPolynomial (Fin m) K) (a) (s : Delta K a → Aff K F) := ∀ i, Scalar K a (fun t => (s t).val i)
def PPlot {m r} (F : Fin r → MvPolynomial (Fin (m+1)) K) (a) (s : Delta K a → Proj K F) := ∃ v : Delta K a → {v : Fin (m+1) → K // v ≠ 0 ∧ ∀ i, MvPolynomial.eval v (F i) = 0}, (∀ t, s t = Quot.mk _ (v t)) ∧ ∀ i, Scalar K a (fun t => (v t).val i)
variable {K}
def Stable {X : Type} (P : ∀ a, (Delta K a → X) → Prop) := ∀ {a b} (f : a ⟶ b) {s}, P b s → P a (s ∘ push K f)
def plots {X : Type} (P : ∀ a, (Delta K a → X) → Prop) (hp : Stable P) : SSet.{0} where
  obj a := {s // P a.unop s}
  map f := TypeCat.ofHom (fun s => ⟨s.val ∘ push K f.unop, hp _ s.property⟩)
  map_id a := by
    ext s t
    apply congrArg s.val
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change t.val (w ∘ (𝟙 a.unop : a.unop ⟶ a.unop).toOrderHom) = t.val w
    simp [SimplexCategory.id_toOrderHom]
  map_comp f g := by
    ext s t
    apply congrArg s.val
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change t.val (w ∘ (g.unop ≫ f.unop).toOrderHom) = t.val ((w ∘ f.unop.toOrderHom) ∘ g.unop.toOrderHom)
    rw [SimplexCategory.comp_toOrderHom]; rfl
/-- Integral chains of the plot simplicial set, with the induced map acting by
postcomposition on plot generators. `SSet.chainComplex` uses the alternating face differential. -/
def ChainTheory {X Y : Type} (P : ∀ a, (Delta K a → X) → Prop) (Q : ∀ a, (Delta K a → Y) → Prop) (φ : X → Y) := ∃ (hp : Stable P) (hq : Stable Q) (η : plots P hp ⟶ plots Q hq), (∀ a s, (η.app a s).val = φ ∘ s.val) ∧ ∃ h : (plots P hp).chainComplex (AddCommGrpCat.of ℤ) ⟶ (plots Q hq).chainComplex (AddCommGrpCat.of ℤ), h = SSet.chainComplexMap η _
variable (K)
theorem main : (∀ {m n r l} (F : Fin r → MvPolynomial (Fin m) K) (G : Fin l → MvPolynomial (Fin n) K) (φ : Aff K F → Aff K G) (p : Fin n → MvPolynomial (Fin m) K), (∀ x j, (φ x).val j = MvPolynomial.eval x.val (p j)) → ChainTheory (APlot K F) (APlot K G) φ) ∧ (∀ {m n r l} (F : Fin r → MvPolynomial (Fin (m+1)) K) (G : Fin l → MvPolynomial (Fin (n+1)) K), (∀ i, ∃ d, (F i).IsHomogeneous d) → (∀ i, ∃ d, (G i).IsHomogeneous d) → ∀ (φ : Proj K F → Proj K G) (p : Fin (n+1) → MvPolynomial (Fin (m+1)) K), (∃ d, ∀ j, (p j).IsHomogeneous d) → (∀ x, ∃ y, φ (Quot.mk _ x) = Quot.mk _ y ∧ ∀ j, y.val j = MvPolynomial.eval x.val (p j)) → ChainTheory (PPlot K F) (PPlot K G) φ) := by sorry
end OMA.S_mo_195431

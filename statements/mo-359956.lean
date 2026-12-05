import Mathlib

/-!
# Almost split sequences coming from bimodules

Source: https://mathoverflow.net/questions/359956
Asked by Mare.

Question 2 asks whether tensoring the almost split sequence of bimodules ending
in the regular bimodule with a nonprojective indecomposable module again gives
an almost split sequence, assuming the identification of left terms in Question 1.

The opening sentence supplies a finite-dimensional unital associative algebra A
over a field k and its enveloping algebra Aᵉ = A ⊗[k] Aᵐᵒᵖ. The order
M ⊗[A] X in Question 2 makes M a right module. Accordingly, right modules are
left modules over Aᵐᵒᵖ, and bimodules are left modules over Aᵉ. The tensor
product uses the usual balancing relations and the right action of the
bimodule. Internally its k-tensor factors are stored in reverse order. The
right end of the tensored sequence uses M ⊗[A] A, canonically isomorphic to M.

In the sentence before Question 1, M is a nonprojective indecomposable module
in the finite-dimensional module category. Its translate τ(M) is represented
up to isomorphism by the source of an almost split sequence ending in M.
Such a sequence exists exactly for the nonprojective indecomposable modules
in this category, so quantifying over it also specifies the range of M.
The source of the given sequence ending in A likewise represents τ_{Aᵉ}(A).
Almost split means short exact with left and right almost split maps, testing
factorizations against finite-dimensional modules.

The opening clause of Question 2 is read for the given A and M. By the
Auslander–Reiten identification cited in the question, its isomorphism condition
is that M ⊗[A] τ_{Aᵉ}(A) is isomorphic as a right A-module to τ(M).

Not stated here: Question 1 asks independently for the isomorphism used in
the hypothesis. The final symmetric-algebra question asks for a restriction of
the same preservation claim.

Control: for the answer's dual numbers over 𝔽₂ and their simple module,
computed tensoring by taking the quotient by the left action of x. The
quotient dimensions were 1, 2, 1. Checked that the image of the induced
inclusion equals the kernel of the projection, that right x acts by zero
throughout, and that the class of a lift of 1 gives a section.
-/

namespace OMA.S_mo_359956

open CategoryTheory TensorProduct MulOpposite

universe u

abbrev Enveloping (k A : Type u) [Field k] [Ring A] [Algebra k A] :=
  A ⊗[k] Aᵐᵒᵖ

abbrev Regular (k A : Type u) [Field k] [Ring A] [Algebra k A] :
    ModuleCat.{u} (Enveloping k A) :=
  letI := instModuleTensorProductMop k A
  ModuleCat.of (Enveloping k A) A

section

variable (k : Type u) [Field k]
variable {R : Type u} [Ring R] [Algebra k R]

noncomputable abbrev OverField (X : ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars (algebraMap k R)).obj X

abbrev FiniteDim (X : ModuleCat.{u} R) : Prop :=
  Module.Finite k (OverField k X)

def AlmostSplit {U V W : ModuleCat.{u} R} (i : U ⟶ V) (p : V ⟶ W) : Prop :=
  FiniteDim k U ∧ FiniteDim k V ∧ FiniteDim k W ∧
  Function.Injective i.hom ∧ Function.Exact i.hom p.hom ∧ Function.Surjective p.hom ∧
  ¬ IsSplitMono i ∧ ¬ IsSplitEpi p ∧
  (∀ (Z : ModuleCat.{u} R) (f : U ⟶ Z), FiniteDim k Z → ¬ IsSplitMono f →
    ∃ g : V ⟶ Z, i ≫ g = f) ∧
  (∀ (Z : ModuleCat.{u} R) (f : Z ⟶ W), FiniteDim k Z → ¬ IsSplitEpi f →
    ∃ g : Z ⟶ V, g ≫ p = f)

end

section

variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

noncomputable abbrev RightPart (X : ModuleCat.{u} (Enveloping k A)) :=
  (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight : Aᵐᵒᵖ →ₐ[k] Enveloping k A).toRingHom).obj X

instance (X : ModuleCat.{u} (Enveloping k A)) :
    IsScalarTower k Aᵐᵒᵖ (OverField k (RightPart k A X)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

instance (X : ModuleCat.{u} (Enveloping k A)) :
    SMulCommClass k Aᵐᵒᵖ (OverField k (RightPart k A X)) :=
  IsScalarTower.to_smulCommClass

noncomputable abbrev actLeft (X : ModuleCat.{u} (Enveloping k A)) (a : A)
    (x : OverField k (RightPart k A X)) : OverField k (RightPart k A X) :=
  (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • (show X from x)

noncomputable abbrev FieldTensor (M : ModuleCat.{u} Aᵐᵒᵖ)
    (X : ModuleCat.{u} (Enveloping k A)) :=
  OverField k (RightPart k A X) ⊗[k] OverField k M

noncomputable def Balancing (M : ModuleCat.{u} Aᵐᵒᵖ) (X : ModuleCat.{u} (Enveloping k A)) :
    Submodule Aᵐᵒᵖ (FieldTensor k A M X) :=
  Submodule.span Aᵐᵒᵖ
    {z | ∃ (a : A) (m : OverField k M) (x : OverField k (RightPart k A X)),
      z = x ⊗ₜ[k] ((op a) • m) - (actLeft k A X a x) ⊗ₜ[k] m}

noncomputable abbrev TensorOver (M : ModuleCat.{u} Aᵐᵒᵖ)
    (X : ModuleCat.{u} (Enveloping k A)) :
    ModuleCat.{u} Aᵐᵒᵖ :=
  ModuleCat.of Aᵐᵒᵖ (FieldTensor k A M X ⧸ Balancing k A M X)

noncomputable def TensorMap (M : ModuleCat.{u} Aᵐᵒᵖ) {X Y : ModuleCat.{u} (Enveloping k A)}
    (f : X ⟶ Y) : TensorOver k A M X ⟶ TensorOver k A M Y :=
  let F := ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight : Aᵐᵒᵖ →ₐ[k] Enveloping k A).toRingHom
  let fRight : OverField k (RightPart k A X) →ₗ[Aᵐᵒᵖ] OverField k (RightPart k A Y) :=
    (F.map f).hom
  let t : FieldTensor k A M X →ₗ[Aᵐᵒᵖ] FieldTensor k A M Y :=
    TensorProduct.AlgebraTensorModule.map fRight LinearMap.id
  ModuleCat.ofHom ((Balancing k A M X).mapQ (Balancing k A M Y) t (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, m, x, rfl⟩
    change t _ ∈ Balancing k A M Y
    rw [map_sub, TensorProduct.AlgebraTensorModule.map_tmul,
      TensorProduct.AlgebraTensorModule.map_tmul]
    have h : fRight (actLeft k A X a x) = actLeft k A Y a (fRight x) :=
      f.hom.map_smul (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) x
    rw [h]
    exact Submodule.subset_span ⟨a, m, fRight x, rfl⟩))

end

theorem main : ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    (M T E : ModuleCat.{u} Aᵐᵒᵖ) (j : T ⟶ E) (q : E ⟶ M)
    (U X : ModuleCat.{u} (Enveloping k A)) (i : U ⟶ X) (p : X ⟶ Regular k A)
    (_ : AlmostSplit k j q) (_ : AlmostSplit k i p)
    (_ : Nonempty (TensorOver k A M U ≅ T)),
    AlmostSplit k (TensorMap k A M i) (TensorMap k A M p) := by
  sorry

end OMA.S_mo_359956

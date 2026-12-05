import Mathlib

/-!
# Derived functor and bi-module

Source: https://mathoverflow.net/questions/382728

Let `A` and `B` be finite-dimensional algebras over a field `k`, let `G` be a Gorenstein
projective left `A`-module with projective resolution `ε : P ⟶ G[0]`, and let `X` be a
bounded complex of `(A, B)`-bimodules whose underlying complex of left `A`-modules consists of
projective modules. Then the canonical comparison morphism `Hom_A(G, X) ⟶ Hom_A(P, X)` is an
isomorphism in the derived category `D(Bᵐᵒᵖ)`.
-/

namespace OMA.S_mo_382728

open CategoryTheory

/-- An `(A, B)`-bimodule cochain complex, presented as a cochain complex of left `A`-modules
equipped with a commuting right `B`-action via `Bᵐᵒᵖ →+* End complex`. -/
structure BimoduleComplex (A B : Type) [Ring A] [Ring B] where
  complex : CochainComplex (ModuleCat A) ℤ
  rightAct : Bᵐᵒᵖ →+* CategoryTheory.End complex

/-- Cochains from `K` to `X.complex` in degree `n`, equipped with the induced left
`Bᵐᵒᵖ`-module structure. -/
def CochainBimodule {A B : Type} [Ring A] [Ring B]
    (K : CochainComplex (ModuleCat A) ℤ) (X : BimoduleComplex A B) (n : ℤ) : Type :=
  CochainComplex.HomComplex.Cochain K X.complex n

instance {A B : Type} [Ring A] [Ring B]
    (K : CochainComplex (ModuleCat A) ℤ) (X : BimoduleComplex A B) (n : ℤ) :
    AddCommGroup (CochainBimodule K X n) :=
  inferInstanceAs (AddCommGroup (CochainComplex.HomComplex.Cochain K X.complex n))

instance {A B : Type} [Ring A] [Ring B]
    (K : CochainComplex (ModuleCat A) ℤ) (X : BimoduleComplex A B) (n : ℤ) :
    Module Bᵐᵒᵖ (CochainBimodule K X n) where
  smul b (γ : CochainComplex.HomComplex.Cochain K X.complex n) :=
    γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct b)) (add_zero n)
  one_smul (γ : CochainComplex.HomComplex.Cochain K X.complex n) := by
    change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct 1)) (add_zero n) = γ
    rw [map_one]
    exact CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => by simp
  mul_smul b₁ b₂ (γ : CochainComplex.HomComplex.Cochain K X.complex n) := by
    change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct (b₁ * b₂))) (add_zero n) =
      (γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct b₂)) (add_zero n)).comp
        (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct b₁)) (add_zero n)
    rw [map_mul]
    exact CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => by
      simp [CategoryTheory.End.mul_def]
  smul_zero b := by
    change (0 : CochainComplex.HomComplex.Cochain K X.complex n).comp _ (add_zero n) = 0
    exact CochainComplex.HomComplex.Cochain.zero_comp _ (add_zero n)
  smul_add b (γ₁ γ₂ : CochainComplex.HomComplex.Cochain K X.complex n) := by
    change (γ₁ + γ₂).comp _ (add_zero n) =
      γ₁.comp _ (add_zero n) + γ₂.comp _ (add_zero n)
    exact CochainComplex.HomComplex.Cochain.add_comp _ _ _ (add_zero n)
  add_smul b₁ b₂ (γ : CochainComplex.HomComplex.Cochain K X.complex n) := by
    change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct (b₁ + b₂))) (add_zero n) =
      γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct b₁)) (add_zero n) +
      γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct b₂)) (add_zero n)
    rw [map_add, CochainComplex.HomComplex.Cochain.ofHom_add]
    exact CochainComplex.HomComplex.Cochain.comp_add _ _ _ (add_zero n)
  zero_smul (γ : CochainComplex.HomComplex.Cochain K X.complex n) := by
    change γ.comp (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct 0)) (add_zero n) = 0
    rw [map_zero]
    exact CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => by simp

/-- The cochain complex `Hom_A(K, X)` in `CochainComplex (ModuleCat Bᵐᵒᵖ) ℤ`. -/
noncomputable def homComplexBimodule {A B : Type} [Ring A] [Ring B]
    (K : CochainComplex (ModuleCat A) ℤ) (X : BimoduleComplex A B) :
    CochainComplex (ModuleCat Bᵐᵒᵖ) ℤ where
  X n := ModuleCat.of Bᵐᵒᵖ (CochainBimodule K X n)
  d n m := ModuleCat.ofHom
    { toFun := fun (γ : CochainComplex.HomComplex.Cochain K X.complex n) =>
        (CochainComplex.HomComplex.δ n m γ : CochainBimodule K X m)
      map_add' := fun (γ₁ γ₂ : CochainComplex.HomComplex.Cochain K X.complex n) =>
        CochainComplex.HomComplex.δ_add n m γ₁ γ₂
      map_smul' := fun b (γ : CochainComplex.HomComplex.Cochain K X.complex n) =>
        CochainComplex.HomComplex.δ_comp_ofHom γ (X.rightAct b) m }
  shape n m hnm := by
    ext (γ : CochainComplex.HomComplex.Cochain K X.complex n)
    exact CochainComplex.HomComplex.δ_shape n m hnm γ
  d_comp_d' n₀ n₁ n₂ _ _ := by
    ext (γ : CochainComplex.HomComplex.Cochain K X.complex n₀)
    exact CochainComplex.HomComplex.δ_δ n₀ n₁ n₂ γ

/-- Precomposition with `f : P ⟶ K` as a morphism `Hom_A(K, X) ⟶ Hom_A(P, X)` in
`CochainComplex (ModuleCat Bᵐᵒᵖ) ℤ`. -/
noncomputable def precompBimodule {A B : Type} [Ring A] [Ring B]
    {P K : CochainComplex (ModuleCat A) ℤ} (f : P ⟶ K) (X : BimoduleComplex A B) :
    homComplexBimodule K X ⟶ homComplexBimodule P X where
  f n := ModuleCat.ofHom
    { toFun := fun (γ : CochainComplex.HomComplex.Cochain K X.complex n) =>
        ((CochainComplex.HomComplex.Cochain.ofHom f).comp γ (zero_add n) :
          CochainBimodule P X n)
      map_add' := fun γ₁ γ₂ =>
        CochainComplex.HomComplex.Cochain.comp_add _ γ₁ γ₂ (zero_add n)
      map_smul' := fun b (γ : CochainComplex.HomComplex.Cochain K X.complex n) =>
        (CochainComplex.HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain
          (CochainComplex.HomComplex.Cochain.ofHom f) γ
          (CochainComplex.HomComplex.Cochain.ofHom (X.rightAct b)) (add_zero n)).symm }
  comm' n m _ := by
    ext (γ : CochainComplex.HomComplex.Cochain K X.complex n)
    change CochainComplex.HomComplex.δ n m
      ((CochainComplex.HomComplex.Cochain.ofHom f).comp γ (zero_add n)) =
      (CochainComplex.HomComplex.Cochain.ofHom f).comp
        (CochainComplex.HomComplex.δ n m γ) (zero_add m)
    exact CochainComplex.HomComplex.δ_ofHom_comp f γ m

/-- A left `A`-module `G` is Gorenstein projective if it is the `0`-th cycle module of a
totally acyclic cochain complex `T` of projective left `A`-modules. -/
def IsGorensteinProjective {A : Type} [Ring A] (G : ModuleCat A) : Prop :=
  ∃ T : CochainComplex (ModuleCat A) ℤ,
    (∀ n : ℤ, Projective (T.X n)) ∧
    (∀ n : ℤ, T.ExactAt n) ∧
    Nonempty (G ≅ T.cycles 0) ∧
    ∀ (Q : ModuleCat A), Projective Q →
      ∀ n : ℤ,
        (CochainComplex.HomComplex T
          ((CochainComplex.singleFunctor (ModuleCat A) 0).obj Q)).ExactAt n

/-- A cochain complex `X` lies in `K^b(A-proj)` if it is bounded and degreewise projective. -/
def IsBoundedProjective {A : Type} [Ring A] (X : CochainComplex (ModuleCat A) ℤ) : Prop :=
  (∃ a b : ℤ, X.IsStrictlyGE a ∧ X.IsStrictlyLE b) ∧ ∀ n : ℤ, Projective (X.X n)

/-- For finite-dimensional `k`-algebras `A, B`, a Gorenstein projective `A`-module `G` with
projective resolution `ε : P ⟶ G[0]`, and a bounded `(A, B)`-bimodule complex `X` of
projective `A`-modules, the comparison map `Hom_A(G, X) ⟶ Hom_A(P, X)` is an isomorphism
in `D(Bᵐᵒᵖ)`. -/
theorem main :
    ∀ (k : Type) [Field k] (A B : Type) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
      [FiniteDimensional k A] [FiniteDimensional k B]
      (G : ModuleCat A), IsGorensteinProjective G →
      ∀ (P : CochainComplex (ModuleCat A) ℤ)
        (ε : P ⟶ (CochainComplex.singleFunctor (ModuleCat A) 0).obj G),
        P.IsStrictlyLE 0 → (∀ n : ℤ, Projective (P.X n)) → QuasiIso ε →
        ∀ (X : BimoduleComplex A B), IsBoundedProjective X.complex →
          ∀ [HasDerivedCategory (ModuleCat Bᵐᵒᵖ)],
            IsIso (DerivedCategory.Q.map (precompBimodule ε X)) := by
  sorry

end OMA.S_mo_382728

import Mathlib

/-!
# MathOverflow 490726

Source: https://mathoverflow.net/questions/490726

If a complex of modules on a ringed space is K-flat, then it is left
acyclic for pullback along every morphism of ringed spaces. The
question is the converse: if a complex is left `f^*`-acyclic for every
morphism of ringed spaces `f`, must it be K-flat?

K-flatness is a stalkwise condition. The source shows that
left-acyclicity for all pullbacks already implies left-acyclicity for
tensoring with every algebra (viewed as a complex concentrated in
degree zero). The remaining open implication, formalized here, is
whether that property yields K-flatness.

A complex `F` is K-flat when `F ⊗ C` is acyclic for every acyclic
complex `C`. It is left acyclic for tensoring with `C` when every
quasi-isomorphism `P → C` from a K-flat complex remains a
quasi-isomorphism after tensoring with `F`.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OMA.S_mo_490726

universe u

variable (R : Type u) [CommRing R]

/-- A complex of modules is K-flat if tensoring it with any acyclic
complex remains acyclic. -/
def IsKFlat (F : CochainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  ∀ (C : CochainComplex (ModuleCat.{u} R) ℤ)
    [GradedObject.HasTensor F.X C.X],
    C.Acyclic → (tensorObj F C).Acyclic

/-- `F` is left acyclic for tensoring with `C` if every quasi-isomorphism
from a K-flat complex `P` to `C` remains a quasi-isomorphism after
tensoring with `F`. -/
def IsLeftAcyclicForTensor (F C : CochainComplex (ModuleCat.{u} R) ℤ)
    [GradedObject.HasTensor F.X C.X] : Prop :=
  ∀ (P : CochainComplex (ModuleCat.{u} R) ℤ)
    [GradedObject.HasTensor F.X P.X] [GradedObject.HasTensor P.X C.X],
    IsKFlat R P →
      ∀ (q : P ⟶ C), QuasiIso q → QuasiIso (tensorHom (𝟙 F) q)

/-- An `R`-algebra, viewed as a complex of `R`-modules in degree zero. -/
noncomputable def algebraComplex (A : Type u) [CommRing A] [Algebra R A] :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R A)

/-- If a complex of `R`-modules is left acyclic for tensoring with every
`R`-algebra, is it K-flat? -/
theorem main :
    ∀ (R : Type u) [CommRing R]
      (F : CochainComplex (ModuleCat.{u} R) ℤ),
      (∀ (A : Type u) [CommRing A] [Algebra R A]
        [GradedObject.HasTensor F.X (algebraComplex R A).X],
          IsLeftAcyclicForTensor R F (algebraComplex R A)) →
        IsKFlat R F := by
  sorry

end OMA.S_mo_490726

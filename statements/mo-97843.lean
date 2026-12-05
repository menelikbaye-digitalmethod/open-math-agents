import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Loop
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Recovering a Lie algebra from its affine Lie algebra

Source: https://mathoverflow.net/questions/97843 (Eric O. Korman, 24 May 2012).

Given a finite-dimensional complex simple Lie algebra `𝔤`, its untwisted affine Lie algebra is
`affineLieAlg 𝔤 := (ℂ[T; T⁻¹] ⊗[ℂ] 𝔤) ⊕ ℂ K ⊕ ℂ d`, formed as the central extension of the loop
algebra `LieAlgebra.loopAlgebra ℂ ℤ 𝔤` by the Killing-form residue 2-cocycle, extended by the
degree derivation `d (T^n ⊗ x) = n • (T^n ⊗ x)`.

The purely intrinsic construction `intrinsicLoopQuotient 𝔥 := ⁅𝔥, 𝔥⁆ ⧸ Z(⁅𝔥, 𝔥⁆)` recovers `𝔤`
from `affineLieAlg 𝔤` deterministically up to `ℂ`-Lie algebra isomorphism: its quotient by any
maximal proper Lie ideal is isomorphic to `𝔤`, at least one maximal proper Lie ideal exists, and
consequently isomorphic untwisted affine Lie algebras force isomorphic underlying simple Lie
algebras. (The same intrinsic quotient also applies to the derived central extension `centralExt 𝔤`.)
-/

namespace OMA.S_mo_97843

open scoped TensorProduct

/-- The one-dimensional abelian complex Lie algebra spanned by the degree derivation. -/
structure DegreeLine where
  val : ℂ

/-- Equivalence between `DegreeLine` and `ℂ`. -/
def DegreeLine.equiv : DegreeLine ≃ ℂ where
  toFun := DegreeLine.val
  invFun := DegreeLine.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup DegreeLine := DegreeLine.equiv.addCommGroup

instance : Module ℂ DegreeLine := DegreeLine.equiv.module ℂ

instance : Bracket DegreeLine DegreeLine := ⟨fun _ _ => ⟨0⟩⟩

instance : LieRing DegreeLine where
  add_lie _ _ _ := by apply DegreeLine.equiv.injective; change (0 : ℂ) = 0 + 0; simp
  lie_add _ _ _ := by apply DegreeLine.equiv.injective; change (0 : ℂ) = 0 + 0; simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by apply DegreeLine.equiv.injective; change (0 : ℂ) = 0 + 0; simp

instance : LieAlgebra ℂ DegreeLine where
  lie_smul r _ _ := by apply DegreeLine.equiv.injective; change (0 : ℂ) = r * 0; simp

/-- The standard affine 2-cocycle on `loopAlgebra ℂ ℤ 𝔤` associated to the Killing form of `𝔤`. -/
noncomputable def affineCocycle (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :
    LieModule.Cohomology.twoCocycle ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤)
      (TrivialLieModule ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤) ℂ) :=
  LieAlgebra.LoopAlgebra.twoCocycleOfBilinear ℂ ℤ 𝔤 (killingForm ℂ 𝔤)
    (LieModule.traceForm_lieInvariant ℂ 𝔤 𝔤) ⟨LieModule.traceForm_comm ℂ 𝔤 𝔤⟩

/-- The centrally extended loop algebra `(ℂ[T; T⁻¹] ⊗[ℂ] 𝔤) ⊕ ℂ K`. -/
abbrev centralExt (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : Type :=
  LieAlgebra.ofTwoCocycle (affineCocycle 𝔤)

/-- The degree operator `t d/dt` on Laurent polynomials `AddMonoidAlgebra ℂ ℤ`. -/
noncomputable def laurentDegree : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] AddMonoidAlgebra ℂ ℤ :=
  (Finsupp.lsum ℂ fun n : ℤ => (n : ℂ) • AddMonoidAlgebra.lsingle (R := ℂ) n).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The degree operator `d (t^n ⊗ x) = n • (t^n ⊗ x)` on `loopAlgebra ℂ ℤ 𝔤`. -/
noncomputable def loopDegreeMap (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :
    LieAlgebra.loopAlgebra ℂ ℤ 𝔤 →ₗ[ℂ] LieAlgebra.loopAlgebra ℂ ℤ 𝔤 :=
  LinearMap.rTensor 𝔤 laurentDegree

/-- The degree derivation `d (x, k) = (loopDegreeMap x, 0)` on the central extension `centralExt 𝔤`. -/
noncomputable def centralDegreeDeriv (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :
    LieDerivation ℂ (centralExt 𝔤) (centralExt 𝔤) where
  toFun u := LieAlgebra.ofProd (affineCocycle 𝔤)
    (loopDegreeMap 𝔤 ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm u).1, 0)
  map_add' u v := by
    rw [← LieAlgebra.of_add]
    exact congrArg (LieAlgebra.ofProd (affineCocycle 𝔤)) (by simp [Prod.mk_add_mk])
  map_smul' r u := by
    rw [RingHom.id_apply, ← LieAlgebra.of_smul]
    exact congrArg (LieAlgebra.ofProd (affineCocycle 𝔤)) (by simp [Prod.smul_mk])
  leibniz' u v := by
    let D := loopDegreeMap 𝔤
    have hdeg : ∀ (n : ℤ) (r : ℂ),
        laurentDegree (AddMonoidAlgebra.single n r) = (n : ℂ) • AddMonoidAlgebra.single n r := by
      intro n r
      change (Finsupp.lsum ℂ fun k : ℤ => (k : ℂ) • AddMonoidAlgebra.lsingle (R := ℂ) k)
        (Finsupp.single n r) = (n : ℂ) • AddMonoidAlgebra.single n r
      simp
    let B : LieAlgebra.loopAlgebra ℂ ℤ 𝔤 →ₗ[ℂ]
        LieAlgebra.loopAlgebra ℂ ℤ 𝔤 →ₗ[ℂ] LieAlgebra.loopAlgebra ℂ ℤ 𝔤 :=
      { toFun := fun x =>
          { toFun := fun y => ⁅x, y⁆
            map_add' := fun y z => lie_add x y z
            map_smul' := fun r y => lie_smul r x y }
        map_add' := fun x y => LinearMap.ext fun z => add_lie x y z
        map_smul' := fun r x => LinearMap.ext fun z => smul_lie r x z }
    have hloop : B.compr₂ D + (B.compl₂ D).flip = B.compl₂ D := by
      ext n a m b
      change D ⁅AddMonoidAlgebra.single n (1 : ℂ) ⊗ₜ[ℂ] a,
          AddMonoidAlgebra.single m (1 : ℂ) ⊗ₜ[ℂ] b⁆ +
        ⁅AddMonoidAlgebra.single m (1 : ℂ) ⊗ₜ[ℂ] b,
          D (AddMonoidAlgebra.single n (1 : ℂ) ⊗ₜ[ℂ] a)⁆ =
        ⁅AddMonoidAlgebra.single n (1 : ℂ) ⊗ₜ[ℂ] a,
          D (AddMonoidAlgebra.single m (1 : ℂ) ⊗ₜ[ℂ] b)⁆
      simp only [D, loopDegreeMap, LieAlgebra.ExtendScalars.bracket_tmul,
        AddMonoidAlgebra.single_mul_single, one_mul, LinearMap.rTensor_tmul, hdeg]
      simp only [mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul, add_comm m n,
        ← lie_skew a b, TensorProduct.tmul_neg, Int.cast_add, add_smul, TensorProduct.add_tmul,
        ← TensorProduct.smul_tmul']
      abel
    let P := LieAlgebra.LoopAlgebra.residuePairing ℂ ℤ 𝔤 (killingForm ℂ 𝔤)
    have hcoc : P.compl₂ D = (P.compl₂ D).flip := by
      ext n a m b
      change P (AddMonoidAlgebra.single n 1 ⊗ₜ[ℂ] a) (D (AddMonoidAlgebra.single m 1 ⊗ₜ[ℂ] b)) =
        P (AddMonoidAlgebra.single m 1 ⊗ₜ[ℂ] b) (D (AddMonoidAlgebra.single n 1 ⊗ₜ[ℂ] a))
      simp only [P, D, loopDegreeMap, LinearMap.rTensor_tmul, hdeg, ← TensorProduct.smul_tmul',
        map_smul, LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
        LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, zsmul_eq_mul, smul_eq_mul,
        Finsupp.sum_single_index, LinearMap.map_zero, mul_zero]
      by_cases hnm : n + m = 0
      · have hn : n = -m := eq_neg_of_add_eq_zero_left hnm
        rw [hn, neg_neg, Finsupp.single_eq_same, Finsupp.single_eq_same,
          LieModule.traceForm_comm ℂ 𝔤 𝔤 b a]
        push_cast
        ring
      · have h1 : n ≠ -m := fun h => hnm (by omega)
        have h2 : m ≠ -n := fun h => hnm (by omega)
        rw [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm]
        simp
    change LieAlgebra.ofProd (affineCocycle 𝔤)
        (D ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm ⁅u, v⁆).1, 0) =
      ⁅u, LieAlgebra.ofProd (affineCocycle 𝔤)
        (D ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm v).1, 0)⁆ -
      ⁅v, LieAlgebra.ofProd (affineCocycle 𝔤)
        (D ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm u).1, 0)⁆
    apply (LieAlgebra.ofProd (affineCocycle 𝔤)).symm.injective
    simp only [LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply,
      trivial_lie_zero, add_zero, sub_zero]
    apply Prod.ext
    · exact eq_sub_of_add_eq <| LinearMap.congr_fun (LinearMap.congr_fun hloop
        ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm u).1)
        ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm v).1
    · have h := LinearMap.congr_fun (LinearMap.congr_fun hcoc
        ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm u).1)
        ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm v).1
      change (0 : ℂ) = P ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm u).1
          (D ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm v).1) -
        P ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm v).1
          (D ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm u).1)
      exact (sub_eq_zero.mpr h).symm

/-- The Lie algebra homomorphism `DegreeLine →ₗ⁅ℂ⁆ LieDerivation ℂ (centralExt 𝔤) (centralExt 𝔤)`
sending the generator `⟨1⟩` to `centralDegreeDeriv 𝔤`. -/
noncomputable def degreeAction (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :
    DegreeLine →ₗ⁅ℂ⁆ LieDerivation ℂ (centralExt 𝔤) (centralExt 𝔤) where
  toFun t := t.val • centralDegreeDeriv 𝔤
  map_add' t₁ t₂ := add_smul t₁.val t₂.val (centralDegreeDeriv 𝔤)
  map_smul' r t := mul_smul r t.val (centralDegreeDeriv 𝔤)
  map_lie' {t₁ t₂} := by
    change (0 : ℂ) • centralDegreeDeriv 𝔤 =
      ⁅t₁.val • centralDegreeDeriv 𝔤, t₂.val • centralDegreeDeriv 𝔤⁆
    rw [zero_smul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- The untwisted affine Lie algebra `ĥ(𝔤) = (ℂ[T; T⁻¹] ⊗[ℂ] 𝔤) ⊕ ℂ K ⊕ ℂ d` associated to a
finite-dimensional complex Lie algebra `𝔤`. -/
abbrev affineLieAlg (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : Type :=
  LieAlgebra.SemiDirectSum (centralExt 𝔤) DegreeLine (degreeAction 𝔤)

/-- The derived ideal `⁅𝔥, 𝔥⁆` of a complex Lie algebra `𝔥`. -/
abbrev derivedIdeal (𝔥 : Type) [LieRing 𝔥] [LieAlgebra ℂ 𝔥] : LieIdeal ℂ 𝔥 :=
  ⁅(⊤ : LieIdeal ℂ 𝔥), (⊤ : LieIdeal ℂ 𝔥)⁆

/-- The purely intrinsic quotient `⁅𝔥, 𝔥⁆ ⧸ Z(⁅𝔥, 𝔥⁆)` of a complex Lie algebra `𝔥`. -/
abbrev intrinsicLoopQuotient (𝔥 : Type) [LieRing 𝔥] [LieAlgebra ℂ 𝔥] : Type :=
  derivedIdeal 𝔥 ⧸ LieAlgebra.center ℂ (derivedIdeal 𝔥)

/-- For every finite-dimensional complex simple Lie algebra `𝔤`, the intrinsic quotient
`Q(ĥ(𝔤)) = ⁅ĥ(𝔤), ĥ(𝔤)⁆ ⧸ Z(⁅ĥ(𝔤), ĥ(𝔤)⁆)` admits at least one maximal proper Lie ideal, its
quotient by every maximal proper Lie ideal is isomorphic to `𝔤` as a complex Lie algebra, and
consequently isomorphic untwisted affine Lie algebras have isomorphic underlying simple Lie
algebras. -/
theorem main :
    (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ 𝔤],
      (∃ I : LieIdeal ℂ (intrinsicLoopQuotient (affineLieAlg 𝔤)), IsCoatom I) ∧
      (∀ I : LieIdeal ℂ (intrinsicLoopQuotient (affineLieAlg 𝔤)),
        IsCoatom I → Nonempty ((intrinsicLoopQuotient (affineLieAlg 𝔤) ⧸ I) ≃ₗ⁅ℂ⁆ 𝔤))) ∧
    (∀ (𝔤₁ 𝔤₂ : Type) [LieRing 𝔤₁] [LieAlgebra ℂ 𝔤₁] [LieAlgebra.IsSimple ℂ 𝔤₁]
        [FiniteDimensional ℂ 𝔤₁] [LieRing 𝔤₂] [LieAlgebra ℂ 𝔤₂] [LieAlgebra.IsSimple ℂ 𝔤₂]
        [FiniteDimensional ℂ 𝔤₂],
      Nonempty (affineLieAlg 𝔤₁ ≃ₗ⁅ℂ⁆ affineLieAlg 𝔤₂) → Nonempty (𝔤₁ ≃ₗ⁅ℂ⁆ 𝔤₂)) := by
  sorry

end OMA.S_mo_97843

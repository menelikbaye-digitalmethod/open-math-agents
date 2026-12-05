import OMAStatements.S_mo_266535
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

open CategoryTheory Opposite AlgebraicGeometry
open OMA.S_mo_266535 (tensorFunctor kSchemeFunctor)

namespace OMA.P_mo_266535

section ProofHelpers

private structure CMod (k W : Type) where
  val : W

namespace CMod

section
variable {k W : Type} [AddCommGroup W]

private def addEquiv (k W : Type) : CMod k W ≃ W where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (CMod k W) :=
  (addEquiv k W).addCommGroup

@[simp] lemma val_zero : (0 : CMod k W).val = 0 := rfl
@[simp] lemma mk_zero : (mk (0 : W) : CMod k W) = 0 := rfl
@[simp] lemma val_add (a b : CMod k W) : (a + b).val = a.val + b.val := rfl
@[simp] lemma mk_add (a b : W) : (mk a + mk b : CMod k W) = mk (a + b) := rfl

end

section
variable {k W : Type} [CommRing k] [AddCommGroup W] [Module k W]

instance : Module k (CMod k W) where
  smul c a := ⟨c • a.val⟩
  one_smul a := congrArg mk (one_smul k a.val)
  mul_smul c d a := congrArg mk (mul_smul c d a.val)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c a b := congrArg mk (smul_add c a.val b.val)
  add_smul c d a := congrArg mk (add_smul c d a.val)
  zero_smul a := congrArg mk (zero_smul k a.val)

instance : Module kᵐᵒᵖ (CMod k W) where
  smul c a := ⟨c.unop • a.val⟩
  one_smul a := congrArg mk (one_smul k a.val)
  mul_smul c d a := congrArg mk (by
    change (c * d).unop • a.val = c.unop • d.unop • a.val
    rw [MulOpposite.unop_mul, mul_comm, mul_smul])
  smul_zero c := congrArg mk (smul_zero c.unop)
  smul_add c a b := congrArg mk (smul_add c.unop a.val b.val)
  add_smul c d a := congrArg mk (add_smul c.unop d.unop a.val)
  zero_smul a := congrArg mk (zero_smul k a.val)

instance : IsCentralScalar k (CMod k W) where
  op_smul_eq_smul _ _ := rfl

@[simp] lemma val_smul (c : k) (a : CMod k W) : (c • a).val = c • a.val := rfl
@[simp] lemma mk_smul (c : k) (a : W) : (c • mk a : CMod k W) = mk (c • a) := rfl

private def equiv (k W : Type) [CommRing k] [AddCommGroup W] [Module k W] :
    W ≃ₗ[k] CMod k W where
  toFun := mk
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def map {k W W' : Type} [CommRing k] [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] (f : W →ₗ[k] W') : CMod k W →ₗ[k] CMod k W' where
  toFun a := ⟨f a.val⟩
  map_add' a b := congrArg mk (f.map_add a.val b.val)
  map_smul' c a := congrArg mk (f.map_smul c a.val)

end

end CMod

private lemma subsingleton_primeSpectrum_field (k : Type) [Field k] :
    Subsingleton (PrimeSpectrum k) := by
  refine ⟨fun P Q => PrimeSpectrum.ext ?_⟩
  have hbot : ∀ R : PrimeSpectrum k, R.asIdeal = ⊥ := fun R =>
    (Ideal.eq_bot_or_top R.asIdeal).resolve_right R.isPrime.ne_top
  rw [hbot P, hbot Q]

private lemma subsingleton_primeSpectrum_tsze (k W : Type) [Field k] [AddCommGroup W] [Module k W] :
    Subsingleton (PrimeSpectrum (TrivSqZeroExt k (CMod k W))) := by
  refine ⟨fun P Q => PrimeSpectrum.ext ?_⟩
  ext x
  by_cases hx : x.fst = 0
  · have hmem : ∀ R : PrimeSpectrum (TrivSqZeroExt k (CMod k W)), x ∈ R.asIdeal := fun R => by
      have hsq : x ^ 2 = 0 := by
        have hxeq : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext hx rfl
        rw [hxeq, pow_two, TrivSqZeroExt.inr_mul_inr]
      exact R.isPrime.mem_of_pow_mem 2 (hsq ▸ R.asIdeal.zero_mem)
    simp [hmem P, hmem Q]
  · have hu : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit hx)
    have hnmem : ∀ R : PrimeSpectrum (TrivSqZeroExt k (CMod k W)), x ∉ R.asIdeal := fun R h =>
      R.isPrime.ne_top (R.asIdeal.eq_top_of_isUnit_mem h hu)
    simp [hnmem P, hnmem Q]

private lemma tensor_tsze_fiber {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (z : TensorProduct k V (TrivSqZeroExt k (CMod k W))) :
    TensorProduct.map LinearMap.id (TrivSqZeroExt.fstHom k k (CMod k W)).toLinearMap z = 0 ↔
      ∃ w : TensorProduct k V W,
        TensorProduct.map LinearMap.id
          ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap) w = z := by
  constructor
  · intro hz
    let back : TrivSqZeroExt k (CMod k W) →ₗ[k] W :=
      (CMod.equiv k W).symm.toLinearMap.comp (TrivSqZeroExt.sndHom k (CMod k W))
    refine ⟨TensorProduct.map LinearMap.id back z, ?_⟩
    have hlin : (TrivSqZeroExt.inlAlgHom k k (CMod k W)).toLinearMap.comp
        (TrivSqZeroExt.fstHom k k (CMod k W)).toLinearMap +
        ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap).comp back =
        LinearMap.id := by
      apply LinearMap.ext
      intro x
      change TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (CMod.mk (CMod.val x.snd)) = x
      exact TrivSqZeroExt.ext (by simp) (by simp)
    have hid : z = TensorProduct.map LinearMap.id
        ((TrivSqZeroExt.inlAlgHom k k (CMod k W)).toLinearMap.comp
          (TrivSqZeroExt.fstHom k k (CMod k W)).toLinearMap +
          ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap).comp back) z := by
      rw [hlin, TensorProduct.map_id]
      rfl
    conv_rhs => rw [hid]
    rw [TensorProduct.map_add_right, LinearMap.add_apply]
    have hfst : TensorProduct.map LinearMap.id
        ((TrivSqZeroExt.inlAlgHom k k (CMod k W)).toLinearMap.comp
          (TrivSqZeroExt.fstHom k k (CMod k W)).toLinearMap) z = 0 := by
      rw [← LinearMap.comp_id (LinearMap.id : V →ₗ[k] V), TensorProduct.map_comp]
      change (TensorProduct.map LinearMap.id (TrivSqZeroExt.inlAlgHom k k (CMod k W)).toLinearMap)
        (TensorProduct.map LinearMap.id (TrivSqZeroExt.fstHom k k (CMod k W)).toLinearMap z) = 0
      rw [hz, map_zero]
    rw [hfst, zero_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  · rintro ⟨w, rfl⟩
    have hcomp : (TrivSqZeroExt.fstHom k k (CMod k W)).toLinearMap.comp
        ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap) = 0 := by
      ext m; simp
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, hcomp,
      TensorProduct.map_zero_right]
    rfl

private lemma tensor_tsze_inj {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] :
    Function.Injective (TensorProduct.map (LinearMap.id : V →ₗ[k] V)
      ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap)) := by
  let back : TrivSqZeroExt k (CMod k W) →ₗ[k] W :=
    (CMod.equiv k W).symm.toLinearMap.comp (TrivSqZeroExt.sndHom k (CMod k W))
  have hleft : Function.LeftInverse (TensorProduct.map (LinearMap.id : V →ₗ[k] V) back)
      (TensorProduct.map (LinearMap.id : V →ₗ[k] V)
        ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap)) := by
    intro w
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
    have hc : back.comp ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap) =
        LinearMap.id := by
      ext m; rfl
    rw [hc, TensorProduct.map_id]
    rfl
  exact hleft.injective

private noncomputable def restrictFinsupp (k ι : Type) [Field k] [DecidableEq ι]
    (S : Finset ι) : (ι →₀ k) →ₗ[k] (ι →₀ k) where
  toFun g := Finsupp.filter (· ∈ S) g
  map_add' g₁ g₂ := by ext i; by_cases h : i ∈ S <;> simp [Finsupp.filter, h]
  map_smul' c g := by ext i; by_cases h : i ∈ S <;> simp [Finsupp.filter, h]

private lemma tensor_restrict_finset {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    [DecidableEq ι] (z : TensorProduct k V (ι →₀ k)) :
    ∃ S : Finset ι, ∀ S' : Finset ι, S ⊆ S' →
      TensorProduct.map LinearMap.id (restrictFinsupp k ι S') z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun S' _ => map_zero _⟩
  | tmul v g =>
    refine ⟨g.support, fun S' hS' => ?_⟩
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    congr 1
    ext i
    by_cases hi : i ∈ S'
    · simp [restrictFinsupp, Finsupp.filter, hi]
    · have hnot : i ∉ g.support := fun h => hi (hS' h)
      simp [restrictFinsupp, Finsupp.filter, hi, Finsupp.notMem_support_iff.1 hnot]
  | add x y ihx ihy =>
    obtain ⟨Sx, hSx⟩ := ihx
    obtain ⟨Sy, hSy⟩ := ihy
    refine ⟨Sx ∪ Sy, fun S' hS' => ?_⟩
    rw [map_add, hSx S' (Finset.subset_union_left.trans hS'),
      hSy S' (Finset.subset_union_right.trans hS')]

private abbrev kerSub (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (x₀ : A →ₐ[k] k) : Submodule k A :=
  (RingHom.ker x₀.toRingHom).restrictScalars k

private abbrev kerSqSub (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (x₀ : A →ₐ[k] k) : Submodule k (kerSub k A x₀) :=
  Submodule.span k { z : kerSub k A x₀ | ∃ x y : kerSub k A x₀, z.1 = x.1 * y.1 }

private def algLiftTo {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x₀ : A →ₐ[k] k) {W : Type} [AddCommGroup W] [Module k W]
    (g : (kerSub k A x₀ ⧸ kerSqSub k A x₀) →ₗ[k] W) :
    { φ : A →ₐ[k] TrivSqZeroExt k (CMod k W) //
      (TrivSqZeroExt.fstHom k k (CMod k W)).comp φ = x₀ } :=
  let mkK (a : A) : kerSub k A x₀ :=
    ⟨a - algebraMap k A (x₀ a), by change x₀ (a - algebraMap k A (x₀ a)) = 0; simp⟩
  ⟨{ toFun := fun a =>
      ((x₀ a, ⟨g (Submodule.Quotient.mk (mkK a))⟩) : TrivSqZeroExt k (CMod k W))
     map_one' := by
       apply TrivSqZeroExt.ext
       · simp
       · have h1 : mkK 1 = 0 := by ext; simp [mkK]
         change CMod.mk (g (Submodule.Quotient.mk (mkK 1))) = CMod.mk 0
         rw [h1, Submodule.Quotient.mk_zero, map_zero]
     map_mul' := fun a b => by
       let x := mkK a
       let y := mkK b
       let xy : kerSub k A x₀ := ⟨x.1 * y.1, by
         change x₀ (x.1 * y.1) = 0
         rw [map_mul]
         have hx : x₀ x.1 = 0 := x.2
         rw [hx, zero_mul]⟩
       have hsplit : mkK (a * b) = x₀ a • y + x₀ b • x + xy := by
         ext
         change a * b - algebraMap k A (x₀ (a * b)) = x₀ a • y.1 + x₀ b • x.1 + xy.1
         simp only [x, y, xy, Algebra.smul_def, map_mul, mkK]
         ring
       have hxy : Submodule.Quotient.mk (p := kerSqSub k A x₀) xy = 0 := by
         rw [Submodule.Quotient.mk_eq_zero]
         exact Submodule.subset_span ⟨x, y, rfl⟩
       have hg : g (Submodule.Quotient.mk (mkK (a * b))) =
           x₀ a • g (Submodule.Quotient.mk y) + x₀ b • g (Submodule.Quotient.mk x) := by
         rw [hsplit, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add,
           Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, map_add, map_add,
           map_smul, map_smul, hxy, map_zero, add_zero]
       apply TrivSqZeroExt.ext
       · exact map_mul x₀ a b
       · change CMod.mk (g (Submodule.Quotient.mk (mkK (a * b)))) =
           x₀ a • CMod.mk (g (Submodule.Quotient.mk (mkK b))) +
             MulOpposite.op (x₀ b) • CMod.mk (g (Submodule.Quotient.mk (mkK a)))
         rw [hg, op_smul_eq_smul, CMod.mk_smul, CMod.mk_smul, CMod.mk_add, add_comm]
     map_zero' := by
       apply TrivSqZeroExt.ext
       · exact map_zero x₀
       · have h0 : mkK 0 = 0 := by ext; simp [mkK]
         change CMod.mk (g (Submodule.Quotient.mk (mkK 0))) = CMod.mk 0
         rw [h0, Submodule.Quotient.mk_zero, map_zero]
     map_add' := fun a b => by
       have hadd : mkK (a + b) = mkK a + mkK b := by ext; simp [mkK]; ring
       apply TrivSqZeroExt.ext
       · exact map_add x₀ a b
       · change CMod.mk (g (Submodule.Quotient.mk (mkK (a + b)))) =
           CMod.mk (g (Submodule.Quotient.mk (mkK a))) +
             CMod.mk (g (Submodule.Quotient.mk (mkK b)))
         rw [hadd, Submodule.Quotient.mk_add, map_add, CMod.mk_add]
     commutes' := fun c => by
       have hc : mkK (algebraMap k A c) = 0 := by ext; simp [mkK]
       apply TrivSqZeroExt.ext
       · simp [TrivSqZeroExt.algebraMap_eq_inl]
       · change CMod.mk (g (Submodule.Quotient.mk (mkK (algebraMap k A c)))) =
           (algebraMap k (TrivSqZeroExt k (CMod k W)) c).snd
         rw [hc, Submodule.Quotient.mk_zero, map_zero, TrivSqZeroExt.algebraMap_eq_inl]
         rfl },
   by ext a; rfl⟩

private def algLiftInv {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x₀ : A →ₐ[k] k) {W : Type} [AddCommGroup W] [Module k W]
    (φ : { φ : A →ₐ[k] TrivSqZeroExt k (CMod k W) //
      (TrivSqZeroExt.fstHom k k (CMod k W)).comp φ = x₀ }) :
    (kerSub k A x₀ ⧸ kerSqSub k A x₀) →ₗ[k] W :=
  Submodule.liftQ (kerSqSub k A x₀)
    { toFun := fun x => (φ.1 x.1).snd.val
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    (fun z hz => by
      change (φ.1 z.1).snd.val = 0
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨x, y, hxy⟩ := h
        have hfx : (φ.1 x.1).fst = 0 := by
          have := AlgHom.congr_fun φ.2 x.1
          simpa using this.trans x.2
        have hfy : (φ.1 y.1).fst = 0 := by
          have := AlgHom.congr_fun φ.2 y.1
          simpa using this.trans y.2
        have hmul : φ.1 (x.1 * y.1) = 0 := by
          rw [map_mul]
          apply TrivSqZeroExt.ext
          · simp [hfx, hfy]
          · simp [hfx, hfy]
        rw [hxy, hmul]
        rfl
      | zero => simp
      | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
      | smul c _ _ ih => simp [ih])

private def algLiftEquiv (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (x₀ : A →ₐ[k] k) (W : Type) [AddCommGroup W] [Module k W] :
    ((kerSub k A x₀ ⧸ kerSqSub k A x₀) →ₗ[k] W) ≃
      { φ : A →ₐ[k] TrivSqZeroExt k (CMod k W) //
        (TrivSqZeroExt.fstHom k k (CMod k W)).comp φ = x₀ } where
  toFun := algLiftTo x₀
  invFun := algLiftInv x₀
  left_inv g := by
    ext x
    dsimp [algLiftInv, algLiftTo]
    have hx0 : x₀ x.1 = 0 := x.2
    change g (Submodule.Quotient.mk ⟨x.1 - algebraMap k A (x₀ x.1), _⟩) =
      g (Submodule.Quotient.mk x)
    refine congrArg g (congrArg Submodule.Quotient.mk ?_)
    ext
    simp [hx0]
  right_inv φ := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · change x₀ a = (φ.1 a).fst
      exact (AlgHom.congr_fun φ.2 a).symm
    · dsimp [algLiftTo, algLiftInv]
      change CMod.mk ((φ.1 (a - algebraMap k A (x₀ a))).snd.val) = (φ.1 a).snd
      rw [map_sub, AlgHom.commutes]
      simp [TrivSqZeroExt.algebraMap_eq_inl]

private noncomputable def schemeLift (k : Type) [Field k] (X : Scheme.{0})
    (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    (U : X.affineOpens)
    (x₀ : (kSchemeFunctor k X s).obj (CommAlgCat.of k k))
    (hUx₀ : x₀.1 ⟨⊥, Ideal.isPrime_bot⟩ ∈ U.1)
    {W : Type} [AddCommGroup W] [Module k W]
    (f : (kSchemeFunctor k X s).obj (CommAlgCat.of k (TrivSqZeroExt k (CMod k W))))
    (hf : (kSchemeFunctor k X s).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))) f = x₀) :
    Spec (CommRingCat.of (TrivSqZeroExt k (CMod k W))) ⟶ Spec Γ(X, U.1) :=
  letI : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  IsOpenImmersion.lift U.2.fromSpec f.1 (by
    rw [U.2.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    let pt₀ : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
    let π_W : TrivSqZeroExt k (CMod k W) →ₐ[k] k := TrivSqZeroExt.fstHom k k (CMod k W)
    let p' : PrimeSpectrum (TrivSqZeroExt k (CMod k W)) :=
      (Spec.map (CommRingCat.ofHom π_W.toRingHom)) pt₀
    have hp : (p : PrimeSpectrum (TrivSqZeroExt k (CMod k W))) = p' :=
      (subsingleton_primeSpectrum_tsze k W).elim _ _
    change f.1 (p : PrimeSpectrum (TrivSqZeroExt k (CMod k W))) ∈ U.1
    rw [hp]
    have hcomp : Spec.map (CommRingCat.ofHom π_W.toRingHom) ≫ f.1 = x₀.1 :=
      congrArg Subtype.val hf
    change (Spec.map (CommRingCat.ofHom π_W.toRingHom) ≫ f.1) pt₀ ∈ U.1
    rw [hcomp]
    exact hUx₀)

private lemma schemeLift_fac (k : Type) [Field k] (X : Scheme.{0})
    (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    (U : X.affineOpens)
    (x₀ : (kSchemeFunctor k X s).obj (CommAlgCat.of k k))
    (hUx₀ : x₀.1 ⟨⊥, Ideal.isPrime_bot⟩ ∈ U.1)
    {W : Type} [AddCommGroup W] [Module k W]
    (f : (kSchemeFunctor k X s).obj (CommAlgCat.of k (TrivSqZeroExt k (CMod k W))))
    (hf : (kSchemeFunctor k X s).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))) f = x₀) :
    schemeLift k X s U x₀ hUx₀ f hf ≫ U.2.fromSpec = f.1 := by
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  exact IsOpenImmersion.lift_fac _ _ _

private noncomputable def schemeFiberEquiv (k : Type) [Field k] (X : Scheme.{0})
    (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    (U : X.affineOpens)
    (kToA : CommRingCat.of k ⟶ Γ(X, U.1))
    (hkToA : Spec.map kToA = U.2.fromSpec ≫ s)
    [Algebra k Γ(X, U.1)]
    (hAlg : ∀ c : k, algebraMap k Γ(X, U.1) c = kToA c)
    (x₀ : (kSchemeFunctor k X s).obj (CommAlgCat.of k k))
    (hUx₀ : x₀.1 ⟨⊥, Ideal.isPrime_bot⟩ ∈ U.1)
    (x₀_alg : Γ(X, U.1) →ₐ[k] k)
    (hx₀_alg : Spec.map (CommRingCat.ofHom x₀_alg.toRingHom) ≫ U.2.fromSpec = x₀.1)
    (W : Type) [AddCommGroup W] [Module k W] :
    { f : (kSchemeFunctor k X s).obj (CommAlgCat.of k (TrivSqZeroExt k (CMod k W))) //
      (kSchemeFunctor k X s).map
        (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))) f = x₀ } ≃
    { φ : Γ(X, U.1) →ₐ[k] TrivSqZeroExt k (CMod k W) //
      (TrivSqZeroExt.fstHom k k (CMod k W)).comp φ = x₀_alg } where
  toFun := fun ⟨f, hf⟩ =>
    let flift := schemeLift k X s U x₀ hUx₀ f hf
    let φring : Γ(X, U.1) ⟶ CommRingCat.of (TrivSqZeroExt k (CMod k W)) := Spec.preimage flift
    have hcomm : kToA ≫ φring = CommRingCat.ofHom (algebraMap k _) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, hkToA, ← Category.assoc,
        schemeLift_fac, f.2]
      rfl
    let φ : Γ(X, U.1) →ₐ[k] TrivSqZeroExt k (CMod k W) :=
      { φring.hom with
        commutes' := fun c => by
          rw [hAlg c]
          exact ConcreteCategory.congr_hom hcomm c }
    ⟨φ, by
      ext a
      have hring : φring ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W)).toRingHom =
          CommRingCat.ofHom x₀_alg.toRingHom := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage]
        let : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
        rw [← cancel_mono U.2.fromSpec, Category.assoc, schemeLift_fac, hx₀_alg]
        exact congrArg Subtype.val hf
      exact ConcreteCategory.congr_hom hring a⟩
  invFun := fun ⟨φ, hφ⟩ =>
    let f_mor : Spec (CommRingCat.of (TrivSqZeroExt k (CMod k W))) ⟶ X :=
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.2.fromSpec
    have hf_s : f_mor ≫ s = Scheme.Spec.map (CommRingCat.ofHom (algebraMap k _)).op := by
      dsimp [f_mor]
      rw [Category.assoc, ← hkToA, ← Spec.map_comp]
      have hcomp : kToA ≫ CommRingCat.ofHom φ.toRingHom =
          CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (CMod k W))) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro c
        change φ (kToA c) = algebraMap k _ c
        rw [← hAlg c]
        exact φ.commutes c
      change Spec.map (kToA ≫ CommRingCat.ofHom φ.toRingHom) = _
      rw [hcomp]
    ⟨⟨f_mor, hf_s⟩, by
      apply Subtype.ext
      dsimp [f_mor]
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W)).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.2.fromSpec) = x₀.1
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hxeq : CommRingCat.ofHom
          ((TrivSqZeroExt.fstHom k k (CMod k W)).toRingHom.comp φ.toRingHom) =
          CommRingCat.ofHom x₀_alg.toRingHom := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        exact AlgHom.congr_fun hφ a
      rw [hxeq, hx₀_alg]⟩
  left_inv := fun ⟨f, hf⟩ => by
    apply Subtype.ext
    apply Subtype.ext
    dsimp
    rw [Spec.map_preimage, schemeLift_fac]
  right_inv := fun ⟨φ, hφ⟩ => by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    let : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    let f_mor : Spec (CommRingCat.of (TrivSqZeroExt k (CMod k W))) ⟶ X :=
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.2.fromSpec
    have hf_s : f_mor ≫ s = Scheme.Spec.map (CommRingCat.ofHom (algebraMap k _)).op := by
      dsimp [f_mor]
      rw [Category.assoc, ← hkToA, ← Spec.map_comp]
      have hcomp : kToA ≫ CommRingCat.ofHom φ.toRingHom =
          CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (CMod k W))) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro c
        change φ (kToA c) = algebraMap k _ c
        rw [← hAlg c]
        exact φ.commutes c
      change Spec.map (kToA ≫ CommRingCat.ofHom φ.toRingHom) = _
      rw [hcomp]
    let f_obj : (kSchemeFunctor k X s).obj (CommAlgCat.of k (TrivSqZeroExt k (CMod k W))) :=
      ⟨f_mor, hf_s⟩
    have hf_x₀ : (kSchemeFunctor k X s).map
        (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))) f_obj = x₀ := by
      apply Subtype.ext
      dsimp [f_obj, f_mor]
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W)).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.2.fromSpec) = x₀.1
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hxeq : CommRingCat.ofHom
          ((TrivSqZeroExt.fstHom k k (CMod k W)).toRingHom.comp φ.toRingHom) =
          CommRingCat.ofHom x₀_alg.toRingHom := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro b
        exact AlgHom.congr_fun hφ b
      rw [hxeq, hx₀_alg]
    have hspec : schemeLift k X s U x₀ hUx₀ f_obj hf_x₀ =
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
      rw [← cancel_mono U.2.fromSpec, schemeLift_fac]
    have heq : Spec.preimage (schemeLift k X s U x₀ hUx₀ f_obj hf_x₀) =
        CommRingCat.ofHom φ.toRingHom := by
      rw [hspec, Spec.preimage_map]
    change (Spec.preimage (schemeLift k X s U x₀ hUx₀ f_obj hf_x₀)).hom a = φ a
    rw [heq]
    rfl

private noncomputable def fiberEquiv (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (X : Scheme.{0}) (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    (α : kSchemeFunctor k X s ≅ tensorFunctor k V)
    (U : X.affineOpens)
    (kToA : CommRingCat.of k ⟶ Γ(X, U.1))
    (hkToA : Spec.map kToA = U.2.fromSpec ≫ s)
    [Algebra k Γ(X, U.1)]
    (hAlg : ∀ c : k, algebraMap k Γ(X, U.1) c = kToA c)
    (hUx₀ : (α.inv.app (CommAlgCat.of k k) (0 : TensorProduct k V k)).1 ⟨⊥, Ideal.isPrime_bot⟩ ∈ U.1)
    (x₀_alg : Γ(X, U.1) →ₐ[k] k)
    (hx₀_alg : Spec.map (CommRingCat.ofHom x₀_alg.toRingHom) ≫ U.2.fromSpec =
      (α.inv.app (CommAlgCat.of k k) (0 : TensorProduct k V k)).1)
    (W : Type) [AddCommGroup W] [Module k W] :
    TensorProduct k V W ≃ ((kerSub k Γ(X, U.1) x₀_alg ⧸ kerSqSub k Γ(X, U.1) x₀_alg) →ₗ[k] W) :=
  let x₀ := α.inv.app (CommAlgCat.of k k) (0 : TensorProduct k V k)
  let R_W := CommAlgCat.of k (TrivSqZeroExt k (CMod k W))
  let π_W : R_W ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))
  let inr_W : W →ₗ[k] TrivSqZeroExt k (CMod k W) :=
    (TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap
  let e_ten : TensorProduct k V W ≃
      { z : (tensorFunctor k V).obj R_W // (tensorFunctor k V).map π_W z = (0 : TensorProduct k V k) } :=
    { toFun := fun w => ⟨TensorProduct.map LinearMap.id inr_W w, (tensor_tsze_fiber _).2 ⟨w, rfl⟩⟩
      invFun := fun z => Classical.choose ((tensor_tsze_fiber z.1).1 z.2)
      left_inv := fun w => tensor_tsze_inj (Classical.choose_spec
        ((tensor_tsze_fiber (TensorProduct.map LinearMap.id inr_W w)).1
          ((tensor_tsze_fiber _).2 ⟨w, rfl⟩)))
      right_inv := fun z => Subtype.ext (Classical.choose_spec ((tensor_tsze_fiber z.1).1 z.2)) }
  let e_nat : { z : (tensorFunctor k V).obj R_W //
        (tensorFunctor k V).map π_W z = (0 : TensorProduct k V k) } ≃
      { f : (kSchemeFunctor k X s).obj R_W // (kSchemeFunctor k X s).map π_W f = x₀ } :=
    { toFun := fun z => ⟨α.inv.app R_W z.1, by
        have hnat := (ConcreteCategory.hom_ext_iff.1 (α.inv.naturality π_W)) z.1
        dsimp at hnat
        rw [← hnat, z.2]⟩
      invFun := fun f => ⟨α.hom.app R_W f.1, by
        have hnat := (ConcreteCategory.hom_ext_iff.1 (α.hom.naturality π_W)) f.1
        dsimp at hnat
        rw [← hnat, f.2]
        change (α.inv.app (CommAlgCat.of k k) ≫ α.hom.app (CommAlgCat.of k k))
          (0 : TensorProduct k V k) = (0 : TensorProduct k V k)
        rw [α.inv_hom_id_app]
        rfl⟩
      left_inv := fun z => by
        ext1
        change (α.inv.app R_W ≫ α.hom.app R_W) z.1 = z.1
        rw [α.inv_hom_id_app]; rfl
      right_inv := fun f => by
        ext1
        change (α.hom.app R_W ≫ α.inv.app R_W) f.1 = f.1
        rw [α.hom_inv_id_app]; rfl }
  e_ten.trans (e_nat.trans ((schemeFiberEquiv k X s U kToA hkToA hAlg x₀ hUx₀ x₀_alg hx₀_alg W).trans
    (algLiftEquiv k Γ(X, U.1) x₀_alg W).symm))

private lemma fiberEquiv_nat (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (X : Scheme.{0}) (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    (α : kSchemeFunctor k X s ≅ tensorFunctor k V)
    (U : X.affineOpens)
    (kToA : CommRingCat.of k ⟶ Γ(X, U.1))
    (hkToA : Spec.map kToA = U.2.fromSpec ≫ s)
    [Algebra k Γ(X, U.1)]
    (hAlg : ∀ c : k, algebraMap k Γ(X, U.1) c = kToA c)
    (hUx₀ : (α.inv.app (CommAlgCat.of k k) (0 : TensorProduct k V k)).1 ⟨⊥, Ideal.isPrime_bot⟩ ∈ U.1)
    (x₀_alg : Γ(X, U.1) →ₐ[k] k)
    (hx₀_alg : Spec.map (CommRingCat.ofHom x₀_alg.toRingHom) ≫ U.2.fromSpec =
      (α.inv.app (CommAlgCat.of k k) (0 : TensorProduct k V k)).1)
    {W W' : Type} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (f : W →ₗ[k] W') (w : TensorProduct k V W) :
    fiberEquiv k V X s α U kToA hkToA hAlg hUx₀ x₀_alg hx₀_alg W'
      (TensorProduct.map LinearMap.id f w) =
    f ∘ₗ fiberEquiv k V X s α U kToA hkToA hAlg hUx₀ x₀_alg hx₀_alg W w := by
  let x₀ := α.inv.app (CommAlgCat.of k k) (0 : TensorProduct k V k)
  let ψ : CommAlgCat.of k (TrivSqZeroExt k (CMod k W)) ⟶
      CommAlgCat.of k (TrivSqZeroExt k (CMod k W')) :=
    CommAlgCat.ofHom (TrivSqZeroExt.map (CMod.map f))
  let z : (tensorFunctor k V).obj (CommAlgCat.of k (TrivSqZeroExt k (CMod k W))) :=
    TensorProduct.map (LinearMap.id : V →ₗ[k] V)
      ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap) w
  have hz' : TensorProduct.map (LinearMap.id : V →ₗ[k] V)
      ((TrivSqZeroExt.inrHom k (CMod k W')).comp (CMod.equiv k W').toLinearMap)
        (TensorProduct.map LinearMap.id f w) = (tensorFunctor k V).map ψ z := by
    dsimp [z, ψ]
    change (TensorProduct.map LinearMap.id
        ((TrivSqZeroExt.inrHom k (CMod k W')).comp (CMod.equiv k W').toLinearMap) ∘ₗ
        TensorProduct.map LinearMap.id f) w =
      (TensorProduct.map LinearMap.id (TrivSqZeroExt.map (CMod.map f)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          ((TrivSqZeroExt.inrHom k (CMod k W)).comp (CMod.equiv k W).toLinearMap)) w
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    congr 2
    ext m
    · simp [CMod.equiv]
    · simp [CMod.equiv, CMod.map]; rfl
  have hinv_nat := (ConcreteCategory.hom_ext_iff.1 (α.inv.naturality ψ)) z
  dsimp at hinv_nat
  let f_W := α.inv.app (CommAlgCat.of k (TrivSqZeroExt k (CMod k W))) z
  let f_W' := α.inv.app (CommAlgCat.of k (TrivSqZeroExt k (CMod k W')))
    ((tensorFunctor k V).map ψ z)
  have hf_eq : f_W'.1 = Spec.map (CommRingCat.ofHom ψ.hom.toRingHom) ≫ f_W.1 := by
    have h1 : f_W' = (kSchemeFunctor k X s).map ψ f_W := by
      dsimp [f_W', f_W]
      exact hinv_nat
    exact congrArg Subtype.val h1
  have hf_W : (kSchemeFunctor k X s).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))) f_W = x₀ := by
    have hnat := (ConcreteCategory.hom_ext_iff.1 (α.inv.naturality
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))))) z
    dsimp at hnat
    have hzero : (tensorFunctor k V).map
        (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W))) z =
        (0 : TensorProduct k V k) :=
      (tensor_tsze_fiber z).2 ⟨w, rfl⟩
    change (kSchemeFunctor k X s).map _ (α.inv.app _ z) = _
    rw [← hnat, hzero]
  have hf_W' : (kSchemeFunctor k X s).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W'))) f_W' = x₀ := by
    have hnat := (ConcreteCategory.hom_ext_iff.1 (α.inv.naturality
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W'))))) ((tensorFunctor k V).map ψ z)
    dsimp at hnat
    have hzero : (tensorFunctor k V).map
        (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W')))
        ((tensorFunctor k V).map ψ z) = (0 : TensorProduct k V k) := by
      rw [← hz']
      exact (tensor_tsze_fiber _).2 ⟨TensorProduct.map LinearMap.id f w, rfl⟩
    change (kSchemeFunctor k X s).map _ (α.inv.app _ ((tensorFunctor k V).map ψ z)) = _
    rw [← hnat, hzero]
  have hlift_eq : schemeLift k X s U x₀ hUx₀ f_W' hf_W' =
      Spec.map (CommRingCat.ofHom ψ.hom.toRingHom) ≫ schemeLift k X s U x₀ hUx₀ f_W hf_W := by
    let : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    rw [← cancel_mono U.2.fromSpec, schemeLift_fac, Category.assoc, schemeLift_fac, hf_eq]
  have hpre : Spec.preimage (schemeLift k X s U x₀ hUx₀ f_W' hf_W') =
      Spec.preimage (schemeLift k X s U x₀ hUx₀ f_W hf_W) ≫
        CommRingCat.ofHom ψ.hom.toRingHom := by
    rw [hlift_eq, Spec.preimage_comp, Spec.preimage_map]
  ext m
  dsimp [fiberEquiv, algLiftEquiv, algLiftInv, schemeFiberEquiv]
  let w' := TensorProduct.map (LinearMap.id : V →ₗ[k] V) f w
  let z' : (tensorFunctor k V).obj (CommAlgCat.of k (TrivSqZeroExt k (CMod k W'))) :=
    TensorProduct.map (LinearMap.id : V →ₗ[k] V)
      ((TrivSqZeroExt.inrHom k (CMod k W')).comp (CMod.equiv k W').toLinearMap) w'
  let f_alt := α.inv.app (CommAlgCat.of k (TrivSqZeroExt k (CMod k W'))) z'
  have hf_alt : (kSchemeFunctor k X s).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W'))) f_alt = x₀ := by
    have hnat := (ConcreteCategory.hom_ext_iff.1 (α.inv.naturality
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W'))))) z'
    dsimp at hnat
    have hzero : (tensorFunctor k V).map
        (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k (CMod k W'))) z' =
        (0 : TensorProduct k V k) :=
      (tensor_tsze_fiber z').2 ⟨w', rfl⟩
    change (kSchemeFunctor k X s).map _ (α.inv.app _ z') = _
    rw [← hnat, hzero]
  have hL : schemeLift k X s U x₀ hUx₀ f_alt hf_alt =
      schemeLift k X s U x₀ hUx₀ f_W' hf_W' := by
    let : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    rw [← cancel_mono U.2.fromSpec, schemeLift_fac, schemeLift_fac]
    dsimp [f_alt, f_W', z']
    rw [hz']
  change ((Spec.preimage (schemeLift k X s U x₀ hUx₀ f_alt hf_alt)) m.1).snd.val =
    f ((Spec.preimage (schemeLift k X s U x₀ hUx₀ f_W hf_W) m.1).snd.val)
  rw [hL]
  have hm := ConcreteCategory.congr_hom hpre m.1
  change ((Spec.preimage (schemeLift k X s U x₀ hUx₀ f_W' hf_W')) m.1).snd.val =
    f ((Spec.preimage (schemeLift k X s U x₀ hUx₀ f_W hf_W) m.1).snd.val)
  rw [hm]
  simp [ψ, CMod.map]
  rfl

theorem not_representable (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (hV : ¬ Module.Finite k V) :
    ¬ ∃ (X : Scheme.{0}) (s : X ⟶ Scheme.Spec.obj (op (CommRingCat.of k))),
      Nonempty (kSchemeFunctor k X s ≅ tensorFunctor k V) := by
  classical
  rintro ⟨X, s, ⟨α⟩⟩
  let x₀ := α.inv.app (CommAlgCat.of k k) (0 : TensorProduct k V k)
  let pt₀ : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨U_open, hU_mem, hx₀_U, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x₀.1 pt₀ ∈ (⊤ : X.Opens) from trivial)
      (⊤ : X.Opens).isOpen
  obtain ⟨U_op, hU_eq⟩ := hU_mem
  let U : X.affineOpens := ⟨U_op, hU_eq.1⟩
  have hUx₀ : x₀.1 pt₀ ∈ U.1 := by
    change x₀.1 pt₀ ∈ (U_op : Set X)
    rw [hU_eq.2]
    exact hx₀_U
  let kToA : CommRingCat.of k ⟶ Γ(X, U.1) := Spec.preimage (U.2.fromSpec ≫ s)
  have hkToA : Spec.map kToA = U.2.fromSpec ≫ s := Spec.map_preimage _
  let : Algebra k Γ(X, U.1) := kToA.hom.toAlgebra
  have hAlg : ∀ c : k, algebraMap k Γ(X, U.1) c = kToA c := fun _ => rfl
  have hx₀_range : Set.range x₀.1 ⊆ Set.range U.2.fromSpec := by
    rw [U.2.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    have hp : (p : PrimeSpectrum k) = pt₀ := (subsingleton_primeSpectrum_field k).elim _ _
    change x₀.1 (p : PrimeSpectrum k) ∈ U.1
    rw [hp]
    exact hUx₀
  let : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  let x₀_lift : Spec (CommRingCat.of k) ⟶ Spec Γ(X, U.1) :=
    IsOpenImmersion.lift U.2.fromSpec x₀.1 hx₀_range
  let x₀_ring : Γ(X, U.1) ⟶ CommRingCat.of k := Spec.preimage x₀_lift
  have hx₀_comm : kToA ≫ x₀_ring = 𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hkToA, ← Category.assoc,
      IsOpenImmersion.lift_fac, x₀.2]
    rfl
  let x₀_alg : Γ(X, U.1) →ₐ[k] k :=
    { x₀_ring.hom with
      commutes' := fun c => by
        rw [hAlg c]
        exact ConcreteCategory.congr_hom hx₀_comm c }
  have hx₀_alg : Spec.map (CommRingCat.ofHom x₀_alg.toRingHom) ≫ U.2.fromSpec = x₀.1 := by
    have hr : CommRingCat.ofHom x₀_alg.toRingHom = x₀_ring := by
      apply CommRingCat.hom_ext
      rfl
    rw [hr]
    dsimp [x₀_ring]
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  let M := kerSub k Γ(X, U.1) x₀_alg ⧸ kerSqSub k Γ(X, U.1) x₀_alg
  let Φ := fiberEquiv k V X s α U kToA hkToA hAlg hUx₀ x₀_alg hx₀_alg
  have hΦ_nat := fun {W W' : Type} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
      (f : W →ₗ[k] W') (w : TensorProduct k V W) =>
    fiberEquiv_nat k V X s α U kToA hkToA hAlg hUx₀ x₀_alg hx₀_alg f w
  by_cases hM : Module.Finite k M
  · let Φk : TensorProduct k V k ≃ₗ[k] (M →ₗ[k] k) :=
      { toFun := Φ k
        invFun := (Φ k).symm
        left_inv := (Φ k).left_inv
        right_inv := (Φ k).right_inv
        map_add' := fun w₁ w₂ => by
          let inl : k →ₗ[k] k × k := LinearMap.inl k k k
          let inr : k →ₗ[k] k × k := LinearMap.inr k k k
          let addL : k × k →ₗ[k] k := LinearMap.fst k k k + LinearMap.snd k k k
          let u := TensorProduct.map LinearMap.id inl w₁ + TensorProduct.map LinearMap.id inr w₂
          have hfst : TensorProduct.map LinearMap.id (LinearMap.fst k k k) u = w₁ := by
            simp only [u, map_add]
            have h1 : (LinearMap.fst k k k).comp inl = LinearMap.id := by ext; simp [inl]
            have h2 : (LinearMap.fst k k k).comp inr = 0 := by ext; simp [inr]
            rw [← LinearMap.comp_apply, ← TensorProduct.map_comp,
              ← LinearMap.comp_apply, ← TensorProduct.map_comp,
              LinearMap.comp_id, h1, h2, TensorProduct.map_zero_right, LinearMap.zero_apply,
              add_zero, TensorProduct.map_id]
            rfl
          have hsnd : TensorProduct.map LinearMap.id (LinearMap.snd k k k) u = w₂ := by
            simp only [u, map_add]
            have h1 : (LinearMap.snd k k k).comp inl = 0 := by ext; simp [inl]
            have h2 : (LinearMap.snd k k k).comp inr = LinearMap.id := by ext; simp [inr]
            rw [← LinearMap.comp_apply, ← TensorProduct.map_comp,
              ← LinearMap.comp_apply, ← TensorProduct.map_comp,
              LinearMap.comp_id, h1, h2, TensorProduct.map_zero_right, LinearMap.zero_apply,
              zero_add, TensorProduct.map_id]
            rfl
          have hadd : TensorProduct.map LinearMap.id addL u = w₁ + w₂ := by
            dsimp [addL]
            rw [TensorProduct.map_add_right, LinearMap.add_apply, hfst, hsnd]
          have hprod : Φ (k × k) u = LinearMap.prod (Φ k w₁) (Φ k w₂) := by
            apply LinearMap.ext
            intro m
            apply Prod.ext
            · have := hΦ_nat (LinearMap.fst k k k) u
              rw [hfst] at this
              exact LinearMap.congr_fun this.symm m
            · have := hΦ_nat (LinearMap.snd k k k) u
              rw [hsnd] at this
              exact LinearMap.congr_fun this.symm m
          have := hΦ_nat addL u
          rw [hadd, hprod] at this
          rw [this]
          ext m
          rfl
        map_smul' := fun c w => by
          have hsm : TensorProduct.map (LinearMap.id : V →ₗ[k] V) (c • LinearMap.id : k →ₗ[k] k) w = c • w := by
            rw [TensorProduct.map_smul_right, LinearMap.smul_apply, TensorProduct.map_id, LinearMap.id_apply]
          have := hΦ_nat (c • LinearMap.id : k →ₗ[k] k) w
          rw [hsm] at this
          rw [this]
          ext m
          rfl }
    have : Module.Finite k (M →ₗ[k] k) := inferInstance
    exact hV (Module.Finite.equiv (Φk.symm.trans (TensorProduct.rid k V)))
  · let b := Module.Basis.ofVectorSpace k M
    let ι := Module.Basis.ofVectorSpaceIndex k M
    have hinf : Infinite ι := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hM (Module.Finite.of_basis b)
    let W := ι →₀ k
    let z := (Φ W).symm b.repr
    obtain ⟨S, hS⟩ := tensor_restrict_finset z
    have hres := hΦ_nat (restrictFinsupp k ι S) z
    rw [hS S (Finset.Subset.refl _)] at hres
    have hz_eq : Φ W z = b.repr := (Φ W).apply_symm_apply b.repr
    rw [hz_eq] at hres
    obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset S
    have hcon := LinearMap.congr_fun hres (b i₀)
    have heval := Finsupp.ext_iff.1 hcon i₀
    dsimp [restrictFinsupp] at heval
    change (b.repr (b i₀)) i₀ = (Finsupp.filter (fun i => i ∈ S) (b.repr (b i₀))) i₀ at heval
    rw [b.repr_self, Finsupp.filter_apply, if_neg hi₀, Finsupp.single_eq_same] at heval
    exact one_ne_zero heval

end ProofHelpers

end OMA.P_mo_266535

theorem OMA.solution : type_of% @OMA.S_mo_266535.main :=
  OMA.P_mo_266535.not_representable

import OMAStatements.S_mo_408037
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Data.Nat.Prime.Factorial

namespace OMA.S_mo_408037

open scoped BigOperators MonoidAlgebra TensorProduct
open Module

noncomputable section

private theorem ideal_right_identity {A : Type*} [Ring A] [IsSemisimpleRing A]
    (I : Ideal A) :
    ∃ e ∈ I, ∀ x ∈ I, x * e = x := by
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  refine ⟨e, hI ▸ ?_, ?_⟩
  · exact Ideal.mem_span_singleton_self e
  · intro x hx
    rw [hI, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [mul_assoc, he.eq]

private theorem central_ideal_identity {A : Type*} [Ring A] [IsSemisimpleRing A]
    (I : Ideal A) [I.IsTwoSided] :
    ∃ e ∈ I, (∀ x ∈ I, x * e = x) ∧ ∀ a : A, e * a = a * e := by
  obtain ⟨e, he, hr⟩ := ideal_right_identity I
  let J : Ideal Aᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ I}
      zero_mem' := I.zero_mem
      add_mem' := fun hx hy ↦ I.add_mem hx hy
      smul_mem' := fun a _ hx ↦ I.mul_mem_right a.unop hx }
  obtain ⟨f, hf, hl⟩ := ideal_right_identity J
  have hl' (x : A) (hx : x ∈ I) : f.unop * x = x :=
    congrArg MulOpposite.unop (hl (MulOpposite.op x) hx)
  have hef : f.unop = e := (hr _ hf).symm.trans (hl' e he)
  refine ⟨e, he, hr, fun a ↦ ?_⟩
  calc
    e * a = (e * a) * e := (hr _ (I.mul_mem_right _ he)).symm
    _ = e * (a * e) := mul_assoc _ _ _
    _ = a * e := by
      have ha : a * e ∈ I := I.mul_mem_left _ he
      have hleft := hl' (a * e) ha
      rwa [hef] at hleft

private theorem regular_of_ranks {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSemisimpleRing A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M]
    (h : ∀ e : A, e * e = e → (∀ a, e * a = a * e) →
      finrank k (LinearMap.range (Algebra.lsmul k k M e)) =
        finrank k (LinearMap.range (LinearMap.mulLeft k e))) :
    Nonempty (A ≃ₗ[A] M) := by
  classical
  -- Choose a module map of maximal rank and split its kernel and image.
  let rank (f : A →ₗ[A] M) := finrank k (LinearMap.range (f.restrictScalars k))
  have hex : ∃ f : A →ₗ[A] M, ∀ g, rank g ≤ rank f := by
    have hfin : (Set.range rank).Finite :=
      (Set.finite_Iic (finrank k A)).subset (by
        rintro _ ⟨f, rfl⟩
        exact LinearMap.finrank_range_le (f.restrictScalars k))
    obtain ⟨d, ⟨f, rfl⟩, hd⟩ :=
      Set.exists_max_image (Set.range rank) id hfin ⟨rank 0, 0, rfl⟩
    exact ⟨f, fun g ↦ hd (rank g) ⟨g, rfl⟩⟩
  obtain ⟨f, hmax⟩ := hex
  obtain ⟨C, hC⟩ := exists_isCompl f.range
  obtain ⟨K, hK⟩ := exists_isCompl f.ker
  let p := f.ker.projectionOnto K hK
  have hfix {x : A} (hx : x ∈ f.ker) : (p x : A) = x :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hK ⟨x, hx⟩)
  -- A nonzero action from the kernel to the complement would increase the rank.
  have hkill {x : A} (hx : x ∈ f.ker) {y : M} (hy : y ∈ C) : x • y = 0 := by
    by_contra hxy
    let g : A →ₗ[A] M := f + (LinearMap.toSpanSingleton A M y).comp (f.ker.subtype.comp p)
    have hrange : (f.restrictScalars k).range ≤ (g.restrictScalars k).range := by
      rintro _ ⟨a, rfl⟩
      refine ⟨a - (p a : A), ?_⟩
      have hpa : f (p a : A) = 0 := (p a).property
      have hsub : p (a - (p a : A)) = 0 := by
        rw [map_sub, Submodule.projectionOnto_apply_left hK, sub_self]
      change g (a - (p a : A)) = f a
      simp [g, hsub, hpa]
    have hgx : g x = x • y := by
      change f x + (p x : A) • y = x • y
      rw [show f x = 0 from hx, hfix hx, zero_add]
    have hnmem : x • y ∉ (f.restrictScalars k).range := by
      intro hm
      exact hxy ((Submodule.disjoint_def.mp hC.disjoint) _ hm (C.smul_mem x hy))
    have hlt : (f.restrictScalars k).range < (g.restrictScalars k).range :=
      lt_of_le_of_ne hrange (fun heq ↦ hnmem (heq ▸ ⟨x, hgx⟩))
    exact (not_lt_of_ge (hmax g)) (Submodule.finrank_lt_finrank_of_lt hlt)
  -- The annihilator of the complement has a central identity. Its action cuts
  -- out a surjection with kernel containing the entire kernel of the original map.
  let I := C.annihilator
  obtain ⟨e, he, hr, hc⟩ := central_ideal_identity I
  have hee : e * e = e := hr e he
  have heC (y : C) : e • (y : M) = 0 := Submodule.mem_annihilator.mp he _ y.property
  let U := LinearMap.range (LinearMap.mulLeft k e)
  let W := LinearMap.range (Algebra.lsmul k k M e)
  have hmap (a : U) : f a ∈ W := by
    obtain ⟨x, hx⟩ := a.property
    refine ⟨f x, ?_⟩
    have hax : e * x = (a : A) := hx
    change e • f x = f a
    rw [← f.map_smul]
    exact congrArg f hax
  let q : U →ₗ[k] W := ((f.restrictScalars k).comp U.subtype).codRestrict W hmap
  have hq : Function.Surjective q := by
    intro w
    obtain ⟨y, hy⟩ := w.property
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Submodule.mem_sup.mp (show y ∈ f.range ⊔ C by rw [hC.sup_eq_top]; trivial)
    obtain ⟨a, rfl⟩ := hu
    refine ⟨⟨e * a, ⟨a, rfl⟩⟩, Subtype.ext ?_⟩
    change f (e * a) = (w : M)
    change e • y = (w : M) at hy
    rw [← hy, ← huv, smul_add, heC ⟨v, hv⟩, add_zero]
    exact f.map_smul e a
  have hqi : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h e hee hc).symm).mpr hq
  have hfi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hxI : x ∈ I := Submodule.mem_annihilator.mpr (fun _ hy ↦ hkill hx hy)
    have hxU : x ∈ U := ⟨x, (hc x).trans (hr x hxI)⟩
    have hz : q ⟨x, hxU⟩ = q 0 := by
      apply Subtype.ext
      rw [map_zero]
      exact (show f x = 0 from hx)
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val (hqi hz)
  have hdim := h 1 (one_mul _) (fun a ↦ by simp)
  have hA : Function.Injective (LinearMap.mulLeft k (1 : A)) := by
    intro x y hxy
    change 1 * x = 1 * y at hxy
    simpa only [one_mul] using hxy
  have hM : Function.Injective (Algebra.lsmul k k M (1 : A)) := by
    intro x y hxy
    simpa only [Algebra.lsmul_apply, one_smul] using hxy
  have hdim' : finrank k A = finrank k M :=
    (LinearMap.finrank_range_of_inj hA).symm.trans
      (hdim.symm.trans (LinearMap.finrank_range_of_inj hM))
  have hfs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp
      (show Function.Injective (f.restrictScalars k) from hfi)
  exact ⟨LinearEquiv.ofBijective f ⟨hfi, hfs⟩⟩

section Tensors

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}

private theorem tensorAction_tprod (σ : Symmetric n) (x : Fin n → R) :
    tensorAction (k := k) σ (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun i ↦ x (σ.symm i)) :=
  PiTensorProduct.reindex_tprod σ x

private theorem tensorAction_mul (σ : Symmetric n) (x y : TensorPower k R n) :
    tensorAction σ (tensorMul x y) = tensorMul (tensorAction σ x) (tensorAction σ y) := by
  induction x using PiTensorProduct.induction_on with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | smul_tprod r x =>
    induction y using PiTensorProduct.induction_on with
    | add y z hy hz => simp only [map_add, hy, hz]
    | smul_tprod s y =>
      simp only [map_smul, LinearMap.smul_apply, tensorAction_tprod, tensorMul,
        PiTensorProduct.map₂_tprod_tprod]

private theorem signScalar_mul (σ τ : Symmetric n) :
    signScalar (k := k) (σ * τ) = signScalar (k := k) σ * signScalar (k := k) τ := by
  simp only [signScalar, map_mul, Units.val_mul, Int.cast_mul]

private theorem action_alternating (b : Basis (Fin n) k R) (σ : Symmetric n) :
    tensorAction σ (alternatingTensor b) = signScalar (k := k) σ • alternatingTensor b := by
  simp only [alternatingTensor, map_sum, Finset.smul_sum]
  apply Fintype.sum_bijective (fun τ : Symmetric n ↦ τ * σ⁻¹) (Group.mulRight_bijective σ⁻¹)
  intro τ
  rw [map_smul, tensorAction_tprod, smul_smul, mul_comm, ← signScalar_mul, inv_mul_cancel_right]
  rfl

private theorem action_mem_image (b : Basis (Fin n) k R)
    (σ : Symmetric n) {x : TensorPower k R n} (hx : x ∈ (alternatingMul b).range) :
    tensorAction σ x ∈ (alternatingMul b).range := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨signScalar (k := k) σ • tensorAction σ y, ?_⟩
  simp only [alternatingMul, tensorAction_mul, action_alternating, map_smul, LinearMap.smul_apply]

private def imageAction (b : Basis (Fin n) k R) :
    Representation k (Symmetric n) (LinearMap.range (alternatingMul b)) where
  toFun σ := (tensorAction σ).restrict (fun _ hx ↦ action_mem_image b σ hx)
  map_one' := by
    ext x
    change tensorAction 1 (x : TensorPower k R n) = x
    rw [map_one]
    rfl
  map_mul' σ τ := by
    ext x
    change tensorAction (σ * τ) (x : TensorPower k R n) = tensorAction σ (tensorAction τ x)
    rw [map_mul]
    rfl

private def imageInclusion (b : Basis (Fin n) k R) :
    (imageAction b).asModule →ₗ[k] TensorPower k R n :=
  (alternatingMul b).range.subtype.comp (imageAction b).asModuleEquiv.toLinearMap

private theorem imageInclusion_smul (b : Basis (Fin n) k R)
    (e : k[Symmetric n]) (x : (imageAction b).asModule) :
    imageInclusion b (e • x) = tensorAction.asAlgebraHom e (imageInclusion b x) := by
  induction e using MonoidAlgebra.induction_on with
  | of σ =>
    rw [Representation.asAlgebraHom_of]
    change (((imageAction b).asModuleEquiv (MonoidAlgebra.of k (Symmetric n) σ • x)) :
      TensorPower k R n) = tensorAction σ (imageInclusion b x)
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  | add e f he hf => simp only [add_smul, map_add, LinearMap.add_apply, he, hf]
  | smul r e he => simp only [smul_assoc, map_smul, LinearMap.smul_apply, he]

private theorem hasRegularImage_iff (b : Basis (Fin n) k R) :
    HasRegularImage b ↔ Nonempty (k[Symmetric n] ≃ₗ[k[Symmetric n]] (imageAction b).asModule) := by
  let E := (imageAction b).asModuleEquiv
  have hj : Function.Injective (imageInclusion b) := Subtype.val_injective.comp E.injective
  constructor
  · rintro ⟨f, hf⟩
    let g : k[Symmetric n] ≃ₗ[k] (imageAction b).asModule := f.trans E.symm
    refine ⟨{ g.toAddEquiv with map_smul' := fun e x ↦ hj ?_ }⟩
    change imageInclusion b (g (e * x)) = imageInclusion b (e • g x)
    rw [imageInclusion_smul]
    induction e using MonoidAlgebra.induction_on with
    | of σ => simpa [g, imageInclusion, E] using hf σ x
    | add e f he hf => simp only [add_mul, map_add, LinearMap.add_apply, he, hf]
    | smul r e he => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, he]
  · rintro ⟨e⟩
    refine ⟨(e.restrictScalars k).trans E, fun σ x ↦ ?_⟩
    change imageInclusion b (e (MonoidAlgebra.of k (Symmetric n) σ • x)) =
      tensorAction σ (imageInclusion b (e x))
    rw [e.map_smul, imageInclusion_smul, Representation.asAlgebraHom_of]

private theorem action_sum (e : k[Symmetric n]) (x : TensorPower k R n) :
    tensorAction.asAlgebraHom e x = ∑ π : Symmetric n, e.coeff π • tensorAction π x := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum_fintype,
    LinearMap.sum_apply]
  · rfl
  · intro π
    exact zero_smul k _

private theorem tensorMatrix_eq (b : Basis (Fin n) k R) (e : k[Symmetric n]) :
    tensorMatrix b e =
      LinearMap.toMatrix (Basis.piTensorProduct (fun _ : Fin n ↦ b))
        (Basis.piTensorProduct (fun _ : Fin n ↦ b))
        ((tensorAction.asAlgebraHom e).comp (alternatingMul b)) := by
  ext a c
  rw [LinearMap.toMatrix_apply]
  simp only [tensorMatrix, Basis.piTensorProduct_apply, LinearMap.comp_apply, action_sum,
    alternatingMul, alternatingTensor, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, tensorMul, PiTensorProduct.map₂_tprod_tprod, tensorAction_tprod,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Basis.piTensorProduct_repr_tprod_apply]
  rfl

set_option maxRecDepth 1024 in
private theorem tensorMatrix_rank (b : Basis (Fin n) k R) (e : k[Symmetric n]) :
    (tensorMatrix b e).rank =
      finrank k (LinearMap.range (Algebra.lsmul k k (imageAction b).asModule e)) := by
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  let j := imageInclusion b
  let p := (imageAction b).asModuleEquiv.symm.toLinearMap.comp (alternatingMul b).rangeRestrict
  let m := Algebra.lsmul k k (imageAction b).asModule e
  have hj : Function.Injective j :=
    Subtype.val_injective.comp (imageAction b).asModuleEquiv.injective
  have hp : Function.Surjective p := (imageAction b).asModuleEquiv.symm.surjective.comp
    (LinearMap.range_eq_top.mp (alternatingMul b).range_rangeRestrict)
  have hfactor : (tensorAction.asAlgebraHom e).comp (alternatingMul b) = j.comp (m.comp p) := by
    apply LinearMap.ext
    intro x
    change tensorAction.asAlgebraHom e (alternatingMul b x) = j (e • p x)
    rw [imageInclusion_smul]
    simp only [p, imageInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Submodule.subtype_apply]
    rfl
  rw [tensorMatrix_eq, Matrix.rank_eq_finrank_range_toLin _ B B, Matrix.toLin_toMatrix,
    hfactor, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp)]
  exact (Submodule.equivMapOfInjective j hj m.range).finrank_eq.symm

private theorem regularMatrix_rank (e : k[Symmetric n]) :
    (regularMatrix e).rank = finrank k (LinearMap.range (LinearMap.mulLeft k e)) := by
  let B := MonoidAlgebra.basis (Symmetric n) k
  unfold regularMatrix
  rw [Matrix.rank_eq_finrank_range_toLin _ B B, Matrix.toLin_toMatrix]

end Tensors

end

end OMA.S_mo_408037

open OMA.S_mo_408037
open scoped MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_408037.main := by
  intro n k R _ _ _ b hchar
  classical
  have : NeZero (Nat.card (Symmetric n) : k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    refine ⟨fun hz ↦ ?_⟩
    have hp : Nat.Prime (ringChar k) :=
      (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right (Nat.ne_of_gt (Nat.zero_lt_of_lt hchar))
    exact (not_le_of_gt hchar) (hp.dvd_factorial.mp
      ((CharP.cast_eq_zero_iff k (ringChar k) _).mp hz))
  let _ := Module.Finite.of_basis (Basis.piTensorProduct fun _ : Fin n ↦ b)
  rw [hasRegularImage_iff]
  simp only [tensorMatrix_rank, regularMatrix_rank]
  constructor
  · rintro ⟨f⟩ e _ _
    let fₖ := f.restrictScalars k
    let L := LinearMap.mulLeft k e
    let M := Algebra.lsmul k k (imageAction b).asModule e
    have hmap : M.range = Submodule.map fₖ.toLinearMap L.range := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨z, rfl⟩ := f.surjective y
        exact ⟨L z, ⟨z, rfl⟩, f.map_smul e z⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨f z, (f.map_smul e z).symm⟩
    change Module.finrank k M.range = Module.finrank k L.range
    rw [hmap]
    exact (Submodule.equivMapOfInjective fₖ.toLinearMap fₖ.injective _).finrank_eq.symm
  · intro h
    exact regular_of_ranks (k := k) (A := k[Symmetric n]) (M := (imageAction b).asModule) h

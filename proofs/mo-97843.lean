import OMAStatements.S_mo_97843
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

open scoped TensorProduct
open OMA.S_mo_97843

section Functoriality

private lemma tensor_lie_zero {A L : Type} [CommRing A] [LieRing L] [LieAlgebra ℂ L] [Algebra ℂ A]
    (x : A ⊗[ℂ] L) : ⁅x, (0 : A ⊗[ℂ] L)⁆ = 0 :=
  lie_zero x

private lemma tensor_lie_add {A L : Type} [CommRing A] [LieRing L] [LieAlgebra ℂ L] [Algebra ℂ A]
    (x y z : A ⊗[ℂ] L) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  lie_add x y z

private noncomputable def lieEquivQuot {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂)
    (I : LieIdeal ℂ L₁) (J : LieIdeal ℂ L₂) (hIJ : ∀ x, x ∈ I ↔ e x ∈ J) :
    (L₁ ⧸ I) ≃ₗ⁅ℂ⁆ (L₂ ⧸ J) :=
  let fwd : (L₁ ⧸ I) →ₗ[ℂ] (L₂ ⧸ J) :=
    Submodule.mapQ I.toSubmodule J.toSubmodule e.toLinearMap
      (fun x hx => (hIJ x).mp hx)
  let bwd : (L₂ ⧸ J) →ₗ[ℂ] (L₁ ⧸ I) :=
    Submodule.mapQ J.toSubmodule I.toSubmodule e.symm.toLinearMap
      (fun y hy => (hIJ (e.symm y)).mpr (by simpa using hy))
  { fwd with
    invFun := bwd
    left_inv := fun q => by
      induction q using Quotient.inductionOn' with | _ x =>
      change (Submodule.Quotient.mk (e.symm (e x)) : L₁ ⧸ I) = Submodule.Quotient.mk x
      simp
    right_inv := fun q => by
      induction q using Quotient.inductionOn' with | _ y =>
      change (Submodule.Quotient.mk (e (e.symm y)) : L₂ ⧸ J) = Submodule.Quotient.mk y
      simp
    map_lie' := by
      intro q₁ q₂
      induction q₁ using Quotient.inductionOn' with | _ x =>
      induction q₂ using Quotient.inductionOn' with | _ y =>
      change (Submodule.Quotient.mk (e ⁅x, y⁆) : L₂ ⧸ J) = Submodule.Quotient.mk ⁅e x, e y⁆
      rw [e.map_lie] }

private lemma mem_derivedIdeal_map_iff {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (x : L₁) :
    x ∈ derivedIdeal L₁ ↔ e x ∈ derivedIdeal L₂ := by
  have hle : ∀ {A B : Type} [LieRing A] [LieAlgebra ℂ A] [LieRing B] [LieAlgebra ℂ B]
      (f : A ≃ₗ⁅ℂ⁆ B), derivedIdeal A ≤ LieIdeal.comap f.toLieHom (derivedIdeal B) := by
    intro A B _ _ _ _ f
    rw [derivedIdeal, LieSubmodule.lie_le_iff]
    intro u _ v _
    change f ⁅u, v⁆ ∈ derivedIdeal B
    rw [f.map_lie]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (f u)) (LieSubmodule.mem_top (f v))
  refine ⟨fun hx => hle e hx, fun hx => ?_⟩
  have := hle e.symm hx
  simpa using this

private noncomputable def lieEquivDerived {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    derivedIdeal L₁ ≃ₗ⁅ℂ⁆ derivedIdeal L₂ where
  toFun x := ⟨e x.1, (mem_derivedIdeal_map_iff e x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (mem_derivedIdeal_map_iff e.symm y.1).mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  map_lie' {x y} := Subtype.ext (e.map_lie x.1 y.1)

private lemma mem_center_map_iff {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (x : L₁) :
    x ∈ LieAlgebra.center ℂ L₁ ↔ e x ∈ LieAlgebra.center ℂ L₂ := by
  simp only [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx y
    have h := congrArg e (hx (e.symm y))
    simpa [e.map_lie] using h
  · intro hx y
    apply e.injective
    simpa [e.map_lie] using hx (e y)

private noncomputable def lieEquivIntrinsicLoopQuotient {L₁ L₂ : Type} [LieRing L₁]
    [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    intrinsicLoopQuotient L₁ ≃ₗ⁅ℂ⁆ intrinsicLoopQuotient L₂ :=
  lieEquivQuot (lieEquivDerived e) _ _ (mem_center_map_iff (lieEquivDerived e))

private lemma isCoatom_comap_of_equiv {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂)
    {J : LieIdeal ℂ L₂} (hJ : IsCoatom J) :
    IsCoatom (LieIdeal.comap e.toLieHom J) := by
  constructor
  · intro htop
    apply hJ.1
    ext y
    simp only [LieSubmodule.mem_top, iff_true]
    have hmem : e.symm y ∈ LieIdeal.comap e.toLieHom J := by
      rw [htop]
      exact LieSubmodule.mem_top _
    simpa using hmem
  · intro K hK
    have hJlt : J < LieIdeal.comap e.symm.toLieHom K := by
      refine lt_of_le_of_ne ?_ ?_
      · intro y hy
        change e.symm y ∈ K
        exact hK.le (by simpa using hy)
      · intro heq
        apply hK.ne
        ext x
        change x ∈ LieIdeal.comap e.toLieHom J ↔ x ∈ K
        have : e x ∈ J ↔ e x ∈ LieIdeal.comap e.symm.toLieHom K := by rw [heq]
        simpa using this
    have htop := hJ.2 _ hJlt
    ext x
    simp only [LieSubmodule.mem_top, iff_true]
    have : e x ∈ LieIdeal.comap e.symm.toLieHom K := by
      rw [htop]
      exact LieSubmodule.mem_top _
    simpa using this

private noncomputable def quotKerEquivOfSurjective {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (f : L₁ →ₗ⁅ℂ⁆ L₂) (hf : Function.Surjective f) :
    (L₁ ⧸ f.ker) ≃ₗ⁅ℂ⁆ L₂ :=
  (f.quotKerEquivRange).trans <|
    { (LinearEquiv.ofEq _ _ (by rw [f.range_eq_top.mpr hf])).trans
        (LieSubalgebra.topEquiv (R := ℂ) (L := L₂)).toLinearEquiv with
      map_lie' := fun {_ _} => rfl }

end Functoriality

section AffineToLoop

variable (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

private lemma exists_killingForm_self_ne_zero : ∃ u : 𝔤, killingForm ℂ 𝔤 u u ≠ 0 := by
  have : LieAlgebra.IsKilling ℂ 𝔤 := inferInstance
  have : Nontrivial 𝔤 := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
  obtain ⟨a, ha⟩ := exists_ne (0 : 𝔤)
  have hnd := (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤).1 a
  have hex : ∃ b : 𝔤, killingForm ℂ 𝔤 a b ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (hnd h)
  obtain ⟨b, hab⟩ := hex
  by_contra h
  push Not at h
  have h1 := h (a + b)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero,
    LieModule.traceForm_comm ℂ 𝔤 𝔤 b a, ← two_mul] at h1
  exact hab ((mul_eq_zero.mp h1).resolve_left two_ne_zero)

private lemma mem_derivedIdeal_affineLieAlg_iff (h : affineLieAlg 𝔤) :
    h ∈ derivedIdeal (affineLieAlg 𝔤) ↔ h.right = 0 := by
  let L := LieAlgebra.loopAlgebra ℂ ℤ 𝔤
  let c := affineCocycle 𝔤
  constructor
  · intro hh
    have hle : derivedIdeal (affineLieAlg 𝔤) ≤
        (LieAlgebra.SemiDirectSum.projr (degreeAction 𝔤)).ker := by
      rw [derivedIdeal, LieSubmodule.lie_le_iff]
      intro u _ v _
      change (LieAlgebra.SemiDirectSum.projr (degreeAction 𝔤)) ⁅u, v⁆ = 0
      rw [LieHom.map_lie]
      rfl
    exact hle hh
  · intro hright
    have hK : ∀ k : TrivialLieModule ℂ L ℂ,
        (⟨LieAlgebra.ofProd c (0, k), 0⟩ : affineLieAlg 𝔤) ∈ derivedIdeal (affineLieAlg 𝔤) := by
      intro k
      obtain ⟨u, hu⟩ := exists_killingForm_self_ne_zero 𝔤
      let x : affineLieAlg 𝔤 :=
        ⟨LieAlgebra.ofProd c (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] u, 0), 0⟩
      let y : affineLieAlg 𝔤 :=
        ⟨LieAlgebra.ofProd c (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] u, 0), 0⟩
      have hxy : ⁅x, y⁆ ∈ derivedIdeal (affineLieAlg 𝔤) :=
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
      have hval : ⁅x, y⁆ =
          ⟨LieAlgebra.ofProd c (0,
            (TrivialLieModule.equiv ℂ L ℂ).symm (-(killingForm ℂ 𝔤 u u))), 0⟩ := by
        apply LieAlgebra.SemiDirectSum.ext
        · simp only [x, y, LieAlgebra.SemiDirectSum.lie_eq_mk, map_zero, LieDerivation.zero_apply,
            add_zero, sub_zero, LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply,
            trivial_lie_zero]
          apply congrArg (LieAlgebra.ofProd c)
          apply Prod.ext
          · rw [LieAlgebra.ExtendScalars.bracket_tmul, lie_self, TensorProduct.tmul_zero]
          · change (TrivialLieModule.equiv ℂ L ℂ).symm
                (LieAlgebra.LoopAlgebra.residuePairing ℂ ℤ 𝔤 (killingForm ℂ 𝔤)
                  (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] u)
                  (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] u)) = _
            apply congrArg (TrivialLieModule.equiv ℂ L ℂ).symm
            simp only [LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
              LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, zsmul_eq_mul,
              Finsupp.sum_single_index, LinearMap.map_zero, mul_zero, neg_neg,
              Finsupp.single_eq_same, Int.cast_neg, Int.cast_one, neg_one_mul]
        · rfl
      rw [hval] at hxy
      let α : ℂ := -((killingForm ℂ 𝔤 u u)⁻¹ * (TrivialLieModule.equiv ℂ L ℂ k))
      have hsmul : α • (⟨LieAlgebra.ofProd c (0,
          (TrivialLieModule.equiv ℂ L ℂ).symm (-(killingForm ℂ 𝔤 u u))), 0⟩ : affineLieAlg 𝔤) ∈
          derivedIdeal (affineLieAlg 𝔤) :=
        (derivedIdeal (affineLieAlg 𝔤)).smul_mem α hxy
      have heq : α • (⟨LieAlgebra.ofProd c (0,
          (TrivialLieModule.equiv ℂ L ℂ).symm (-(killingForm ℂ 𝔤 u u))), 0⟩ : affineLieAlg 𝔤) =
          ⟨LieAlgebra.ofProd c (0, k), 0⟩ := by
        apply LieAlgebra.SemiDirectSum.ext
        · simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, ← LieAlgebra.of_smul, Prod.smul_mk,
            smul_zero]
          apply congrArg (LieAlgebra.ofProd c)
          apply Prod.ext
          · rfl
          · apply (TrivialLieModule.equiv ℂ L ℂ).injective
            simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, α]
            field_simp [hu]
        · simp
      rwa [heq] at hsmul
    have hL : ∀ x : L,
        (⟨LieAlgebra.ofProd c (x, 0), 0⟩ : affineLieAlg 𝔤) ∈ derivedIdeal (affineLieAlg 𝔤) := by
      intro x
      have hderived_g : (⊤ : LieIdeal ℂ 𝔤) = ⁅(⊤ : LieIdeal ℂ 𝔤), (⊤ : LieIdeal ℂ 𝔤)⁆ := by
        have hna : ¬ IsLieAbelian (⊤ : LieIdeal ℂ 𝔤) := by
          intro hab
          rw [lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv] at hab
          exact LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) hab
        exact (lie_eq_self_of_isAtom_of_nonabelian (⊤ : LieIdeal ℂ 𝔤)
          (LieAlgebra.IsSimple.isAtom_top ℂ 𝔤) hna).symm
      induction x using TensorProduct.induction_on with
      | zero => exact (derivedIdeal (affineLieAlg 𝔤)).zero_mem
      | add x₁ x₂ hx₁ hx₂ =>
        have hadd := (derivedIdeal (affineLieAlg 𝔤)).add_mem hx₁ hx₂
        have heq : (⟨LieAlgebra.ofProd c (x₁, 0), 0⟩ : affineLieAlg 𝔤) +
            ⟨LieAlgebra.ofProd c (x₂, 0), 0⟩ = ⟨LieAlgebra.ofProd c (x₁ + x₂, 0), 0⟩ := by
          apply LieAlgebra.SemiDirectSum.ext
          · simp [← LieAlgebra.of_add]
          · simp
        rwa [heq] at hadd
      | tmul p w =>
        have hw : w ∈ Submodule.span ℂ {m : 𝔤 | ∃ a b : 𝔤, ⁅a, b⁆ = m} := by
          have : w ∈ (⁅(⊤ : LieIdeal ℂ 𝔤), (⊤ : LieIdeal ℂ 𝔤)⁆ : LieIdeal ℂ 𝔤) := by
            rw [← hderived_g]
            exact LieSubmodule.mem_top w
          rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at this
          simpa using this
        refine Submodule.span_induction (p := fun w _ =>
            (⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] w, 0), 0⟩ : affineLieAlg 𝔤) ∈
              derivedIdeal (affineLieAlg 𝔤)) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, b, rfl⟩
          let u₁ : affineLieAlg 𝔤 := ⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] a, 0), 0⟩
          let u₂ : affineLieAlg 𝔤 :=
            ⟨LieAlgebra.ofProd c (AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] b, 0), 0⟩
          have hu : ⁅u₁, u₂⁆ ∈ derivedIdeal (affineLieAlg 𝔤) :=
            LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u₁) (LieSubmodule.mem_top u₂)
          have heq : ⁅u₁, u₂⁆ = ⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] ⁅a, b⁆, 0), 0⟩ := by
            apply LieAlgebra.SemiDirectSum.ext
            · simp only [u₁, u₂, LieAlgebra.SemiDirectSum.lie_eq_mk, map_zero,
                LieDerivation.zero_apply, add_zero, sub_zero, LieAlgebra.bracket_ofTwoCocycle,
                Equiv.symm_apply_apply, trivial_lie_zero]
              apply congrArg (LieAlgebra.ofProd c)
              apply Prod.ext
              · have h1 : AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) = 1 := rfl
                rw [h1, LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
              · change (TrivialLieModule.equiv ℂ L ℂ).symm
                  (LieAlgebra.LoopAlgebra.residuePairing ℂ ℤ 𝔤 (killingForm ℂ 𝔤)
                    (p ⊗ₜ[ℂ] a) (AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] b)) = 0
                simp only [LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
                  LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, zsmul_eq_mul,
                  Finsupp.sum_single_index, mul_zero, Int.cast_zero, zero_mul,
                  map_zero]
            · rfl
          rwa [heq] at hu
        · simp only [TensorProduct.tmul_zero]
          exact (derivedIdeal (affineLieAlg 𝔤)).zero_mem
        · intro w₁ w₂ _ _ hw₁ hw₂
          have hadd := (derivedIdeal (affineLieAlg 𝔤)).add_mem hw₁ hw₂
          have heq : (⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] w₁, 0), 0⟩ : affineLieAlg 𝔤) +
              ⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] w₂, 0), 0⟩ =
              ⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] (w₁ + w₂), 0), 0⟩ := by
            apply LieAlgebra.SemiDirectSum.ext
            · simp [← LieAlgebra.of_add, TensorProduct.tmul_add]
            · simp
          rwa [heq] at hadd
        · intro r w₁ _ hw₁
          have hsmul := (derivedIdeal (affineLieAlg 𝔤)).smul_mem r hw₁
          have heq : r • (⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] w₁, 0), 0⟩ : affineLieAlg 𝔤) =
              ⟨LieAlgebra.ofProd c (p ⊗ₜ[ℂ] (r • w₁), 0), 0⟩ := by
            apply LieAlgebra.SemiDirectSum.ext
            · simp [← LieAlgebra.of_smul, TensorProduct.tmul_smul]
            · simp
          rwa [heq] at hsmul
    let p := (LieAlgebra.ofProd c).symm h.left
    have hsum := (derivedIdeal (affineLieAlg 𝔤)).add_mem (hL p.1) (hK p.2)
    have heq : (⟨LieAlgebra.ofProd c (p.1, 0), 0⟩ : affineLieAlg 𝔤) +
        ⟨LieAlgebra.ofProd c (0, p.2), 0⟩ = h := by
      apply LieAlgebra.SemiDirectSum.ext
      · simp [← LieAlgebra.of_add, p]
      · simp [hright]
    rwa [heq] at hsum

private noncomputable def derivedAffineEquivCentralExt :
    derivedIdeal (affineLieAlg 𝔤) ≃ₗ⁅ℂ⁆ centralExt 𝔤 where
  toFun u := u.1.left
  invFun e := ⟨⟨e, 0⟩, (mem_derivedIdeal_affineLieAlg_iff 𝔤 ⟨e, 0⟩).mpr rfl⟩
  left_inv u := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · rfl
    · exact ((mem_derivedIdeal_affineLieAlg_iff 𝔤 u.1).mp u.2).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {u v} := by
    have hu : u.1.right = 0 := (mem_derivedIdeal_affineLieAlg_iff 𝔤 u.1).mp u.2
    have hv : v.1.right = 0 := (mem_derivedIdeal_affineLieAlg_iff 𝔤 v.1).mp v.2
    change (⁅u.1, v.1⁆ : affineLieAlg 𝔤).left = ⁅u.1.left, v.1.left⁆
    simp [LieAlgebra.SemiDirectSum.lie_eq_mk, hu, hv]

omit [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ 𝔤] in
private lemma toFinsupp_bracket_single_zero (u : 𝔤) (x : LieAlgebra.loopAlgebra ℂ ℤ 𝔤) (n : ℤ) :
    LieAlgebra.LoopAlgebra.toFinsupp ℂ ℤ 𝔤
        ⁅AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] u, x⁆ n =
      ⁅u, LieAlgebra.LoopAlgebra.toFinsupp ℂ ℤ 𝔤 x n⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => rw [tensor_lie_zero, map_zero, Finsupp.zero_apply, lie_zero]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [tensor_lie_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, lie_add, hx₁, hx₂]
  | tmul p v =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [TensorProduct.zero_tmul, tensor_lie_zero, map_zero, Finsupp.zero_apply, lie_zero]
    | add p₁ p₂ hp₁ hp₂ =>
      rw [TensorProduct.add_tmul, tensor_lie_add, map_add, map_add, Finsupp.add_apply,
        Finsupp.add_apply, lie_add, hp₁, hp₂]
    | single m r =>
      have hr : AddMonoidAlgebra.single m r = r • AddMonoidAlgebra.single m (1 : ℂ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hr, LieAlgebra.ExtendScalars.bracket_tmul, mul_smul_comm,
        AddMonoidAlgebra.single_mul_single, zero_add, one_mul, ← TensorProduct.smul_tmul',
        ← TensorProduct.smul_tmul', map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
        lie_smul]
      congr 1
      simp only [LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_apply]
      split_ifs <;> simp

omit [FiniteDimensional ℂ 𝔤] in
private lemma mem_center_centralExt_iff (e : centralExt 𝔤) :
    e ∈ LieAlgebra.center ℂ (centralExt 𝔤) ↔
      ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm e).1 = 0 := by
  let c := affineCocycle 𝔤
  constructor
  · intro he
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at he
    set x := ((LieAlgebra.ofProd c).symm e).1
    have hx : ∀ u : 𝔤, ⁅AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] u, x⁆ = 0 := by
      intro u
      have h0 := he (LieAlgebra.ofProd c (AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ) ⊗ₜ[ℂ] u, 0))
      have h1 := congrArg (fun z => ((LieAlgebra.ofProd c).symm z).1) h0
      simpa [LieAlgebra.bracket_ofTwoCocycle, x] using h1
    apply (LieAlgebra.LoopAlgebra.toFinsupp ℂ ℤ 𝔤).injective
    ext n
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hmem : LieAlgebra.LoopAlgebra.toFinsupp ℂ ℤ 𝔤 x n ∈ LieAlgebra.center ℂ 𝔤 := by
      rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
      intro u
      rw [← toFinsupp_bracket_single_zero 𝔤 u x n, hx u, map_zero, Finsupp.zero_apply]
    rwa [LieAlgebra.center_eq_bot ℂ 𝔤, LieSubmodule.mem_bot] at hmem
  · intro hx
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro y
    apply (LieAlgebra.ofProd c).symm.injective
    simp [c, LieAlgebra.bracket_ofTwoCocycle, hx, trivial_lie_zero]

private noncomputable def centralExtProj : centralExt 𝔤 →ₗ⁅ℂ⁆ LieAlgebra.loopAlgebra ℂ ℤ 𝔤 where
  toFun e := ((LieAlgebra.ofProd (affineCocycle 𝔤)).symm e).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

private noncomputable def intrinsicLoopQuotientEquivLoop :
    intrinsicLoopQuotient (affineLieAlg 𝔤) ≃ₗ⁅ℂ⁆ LieAlgebra.loopAlgebra ℂ ℤ 𝔤 :=
  let e1 := lieEquivQuot (derivedAffineEquivCentralExt 𝔤) _ _
    (mem_center_map_iff (derivedAffineEquivCentralExt 𝔤))
  let e2 := lieEquivQuot (LieEquiv.refl : centralExt 𝔤 ≃ₗ⁅ℂ⁆ centralExt 𝔤)
    (LieAlgebra.center ℂ (centralExt 𝔤)) (centralExtProj 𝔤).ker
    (fun e => by rw [LieHom.mem_ker]; exact mem_center_centralExt_iff 𝔤 e)
  let e3 := quotKerEquivOfSurjective (centralExtProj 𝔤)
    (fun x => ⟨LieAlgebra.ofProd (affineCocycle 𝔤) (x, 0), rfl⟩)
  e1.trans (e2.trans e3)

end AffineToLoop

section BurnsideAndIdeals

variable (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

private def adLinear (x : 𝔤) : Module.End ℂ 𝔤 where
  toFun y := ⁅x, y⁆
  map_add' y z := lie_add x y z
  map_smul' r y := lie_smul r x y

private def adAlg : Subalgebra ℂ (Module.End ℂ 𝔤) :=
  Algebra.adjoin ℂ (Set.range (adLinear 𝔤))

omit [FiniteDimensional ℂ 𝔤] in
private lemma isSimpleModule_adAlg : IsSimpleModule (adAlg 𝔤) 𝔤 := by
  have : Nontrivial 𝔤 := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
  have hnt : Nontrivial (Submodule (adAlg 𝔤) 𝔤) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : 𝔤)
    refine ⟨⊥, ⊤, fun h => hx ?_⟩
    have hmem : x ∈ (⊥ : Submodule (adAlg 𝔤) 𝔤) := by
      rw [h]
      exact Submodule.mem_top
    simpa using hmem
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  let I : LieIdeal ℂ 𝔤 :=
    { N.restrictScalars ℂ with
      lie_mem := fun {x y} hy => by
        change (⟨adLinear 𝔤 x, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : adAlg 𝔤) • y ∈ N
        exact N.smul_mem _ hy }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hI | hI
  · left
    ext y
    change y ∈ I ↔ y ∈ (⊥ : Submodule (adAlg 𝔤) 𝔤)
    rw [hI]
    simp
  · right
    ext y
    change y ∈ I ↔ y ∈ (⊤ : Submodule (adAlg 𝔤) 𝔤)
    rw [hI]
    simp

private lemma adAlg_eq_top : adAlg 𝔤 = ⊤ := by
  classical
  have : IsSimpleModule (adAlg 𝔤) 𝔤 := isSimpleModule_adAlg 𝔤
  let : DivisionRing (Module.End (adAlg 𝔤) 𝔤) := Module.End.instDivisionRing
  have : SMulCommClass (adAlg 𝔤) ℂ 𝔤 := ⟨fun a c x => map_smul a.1 c x⟩
  have : SMulCommClass ℂ (adAlg 𝔤) 𝔤 := SMulCommClass.symm (adAlg 𝔤) ℂ 𝔤
  let toCEnd : Module.End (adAlg 𝔤) 𝔤 →ₗ[ℂ] Module.End ℂ 𝔤 :=
    { toFun := fun g => g.restrictScalars ℂ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite ℂ (Module.End (adAlg 𝔤) 𝔤) :=
    Module.Finite.of_injective toCEnd (fun g₁ g₂ h => LinearMap.ext fun x =>
      LinearMap.congr_fun h x)
  have : Algebra.IsIntegral ℂ (Module.End (adAlg 𝔤) 𝔤) :=
    Algebra.IsIntegral.of_finite ℂ (Module.End (adAlg 𝔤) 𝔤)
  have hsurj : Function.Surjective (algebraMap ℂ (Module.End (adAlg 𝔤) 𝔤)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := Module.End (adAlg 𝔤) 𝔤)).2
  rw [eq_top_iff]
  intro f _
  let f' : Module.End (Module.End (adAlg 𝔤) 𝔤) 𝔤 :=
    { toFun := f
      map_add' := f.map_add'
      map_smul' := fun g x => by
        obtain ⟨c, rfl⟩ := hsurj g
        change f (c • x) = c • f x
        exact f.map_smul c x }
  let b := Module.finBasis ℂ 𝔤
  let s : Finset 𝔤 := Finset.univ.image b
  obtain ⟨a, ha⟩ := jacobson_density (R := adAlg 𝔤) (M := 𝔤) f' s
  have hfa : f = a.1 := b.ext fun i =>
    ha (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  rw [hfa]
  exact a.2

private lemma lTensor_mem_of_mem_lieIdeal (I : LieIdeal ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤))
    (φ : Module.End ℂ 𝔤) {z : LieAlgebra.loopAlgebra ℂ ℤ 𝔤} (hz : z ∈ I) :
    LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) φ z ∈ I := by
  have hmem : φ ∈ adAlg 𝔤 := by
    rw [adAlg_eq_top 𝔤]
    trivial
  refine Algebra.adjoin_induction (p := fun ψ _ => ∀ z ∈ I,
      LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) ψ z ∈ I) ?_ ?_ ?_ ?_ hmem z hz
  · rintro _ ⟨x, rfl⟩ w hw
    have heq : ∀ u : LieAlgebra.loopAlgebra ℂ ℤ 𝔤,
        LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) (adLinear 𝔤 x) u =
          ⁅(1 : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] x, u⁆ := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, tensor_lie_zero]
      | add u₁ u₂ hu₁ hu₂ => rw [map_add, tensor_lie_add, hu₁, hu₂]
      | tmul p y => simp [adLinear, LieAlgebra.ExtendScalars.bracket_tmul]
    rw [heq w]
    exact I.lie_mem hw
  · intro c w hw
    have heq : ∀ u : LieAlgebra.loopAlgebra ℂ ℤ 𝔤,
        LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) (algebraMap ℂ (Module.End ℂ 𝔤) c) u =
          c • u := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ => simp [hu₁, hu₂]
      | tmul p y => simp [Algebra.algebraMap_eq_smul_one]
    rw [heq w]
    exact I.smul_mem c hw
  · intro ψ₁ ψ₂ _ _ h₁ h₂ w hw
    rw [LinearMap.lTensor_add, LinearMap.add_apply]
    exact I.add_mem (h₁ w hw) (h₂ w hw)
  · intro ψ₁ ψ₂ _ _ h₁ h₂ w hw
    rw [Module.End.mul_eq_comp, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact h₁ _ (h₂ w hw)

private noncomputable def baseIdeal (I : LieIdeal ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤)) :
    Ideal (AddMonoidAlgebra ℂ ℤ) where
  carrier := {r | ∀ w : 𝔤, r ⊗ₜ[ℂ] w ∈ I}
  zero_mem' w := by simp
  add_mem' {r₁ r₂} h₁ h₂ w := by
    rw [TensorProduct.add_tmul]
    exact I.add_mem (h₁ w) (h₂ w)
  smul_mem' s {r} hr w := by
    have hna : ¬ IsLieAbelian 𝔤 := LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤)
    have hex : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0 := by
      by_contra h
      push Not at h
      exact hna ⟨h⟩
    obtain ⟨x, y, hxy⟩ := hex
    let b := Module.finBasis ℂ 𝔤
    have hi : ∃ i, b.repr ⁅x, y⁆ i ≠ 0 := by
      by_contra h
      push Not at h
      apply hxy
      apply b.repr.injective
      ext i
      simpa using h i
    obtain ⟨i, hi⟩ := hi
    let φ : Module.End ℂ 𝔤 := ((b.repr ⁅x, y⁆ i)⁻¹ • b.coord i).smulRight w
    have hφ : φ ⁅x, y⁆ = w := by
      simp [φ, LinearMap.smulRight_apply, inv_mul_cancel₀ hi]
    have hbr : (s * r) ⊗ₜ[ℂ] ⁅x, y⁆ ∈ I := by
      have : ⁅s ⊗ₜ[ℂ] x, r ⊗ₜ[ℂ] y⁆ ∈ I := I.lie_mem (hr y)
      simpa [LieAlgebra.ExtendScalars.bracket_tmul] using this
    have hmem := lTensor_mem_of_mem_lieIdeal 𝔤 I φ hbr
    simpa [hφ] using hmem

private noncomputable def quotMapOfIdeal (J : Ideal (AddMonoidAlgebra ℂ ℤ)) :
    LieAlgebra.loopAlgebra ℂ ℤ 𝔤 →ₗ⁅ℂ⁆ ((AddMonoidAlgebra ℂ ℤ ⧸ J) ⊗[ℂ] 𝔤) :=
  LieAlgebra.ExtendScalars.map (Ideal.Quotient.mkₐ ℂ J) (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤)

omit [LieAlgebra.IsSimple ℂ 𝔤] [FiniteDimensional ℂ 𝔤] in
private lemma quotMapOfIdeal_surjective (J : Ideal (AddMonoidAlgebra ℂ ℤ)) :
    Function.Surjective (quotMapOfIdeal 𝔤 J) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, map_add _ _ _⟩
  | tmul q w =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨r ⊗ₜ[ℂ] w, rfl⟩

omit [LieAlgebra.IsSimple ℂ 𝔤] in
private lemma mem_ker_quotMapOfIdeal_iff (J : Ideal (AddMonoidAlgebra ℂ ℤ))
    (z : LieAlgebra.loopAlgebra ℂ ℤ 𝔤) :
    z ∈ (quotMapOfIdeal 𝔤 J).ker ↔
      ∀ i, TensorProduct.equivFinsuppOfBasisRight (Module.finBasis ℂ 𝔤) z i ∈ J := by
  let b := Module.finBasis ℂ 𝔤
  let f := TensorProduct.equivFinsuppOfBasisRight b z
  have hz : z = ∑ i, f i ⊗ₜ[ℂ] b i := by
    have h := (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype] at h
    · exact h.symm
    · intro _; simp
  rw [LieHom.mem_ker]
  have hrepr : ∀ i, (b.baseChange (AddMonoidAlgebra ℂ ℤ ⧸ J)).repr (quotMapOfIdeal 𝔤 J z) i =
      Ideal.Quotient.mk J (f i) := by
    intro i
    conv_lhs => rw [hz]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    simp only [quotMapOfIdeal, LieAlgebra.ExtendScalars.map_apply_tmul, LieHom.id_apply,
      Ideal.Quotient.mkₐ_eq_mk, Module.Basis.baseChange_repr_tmul, b.repr_self,
      Finsupp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  constructor
  · intro h0 i
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hrepr i, h0, map_zero, Finsupp.zero_apply]
  · intro hmem
    apply (b.baseChange (AddMonoidAlgebra ℂ ℤ ⧸ J)).repr.injective
    ext i
    rw [hrepr i, map_zero, Finsupp.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem i

private lemma lieIdeal_eq_ker_quotMap (I : LieIdeal ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤)) :
    I = (quotMapOfIdeal 𝔤 (baseIdeal 𝔤 I)).ker := by
  let b := Module.finBasis ℂ 𝔤
  ext z
  rw [mem_ker_quotMapOfIdeal_iff]
  let f := TensorProduct.equivFinsuppOfBasisRight b z
  have hz : z = ∑ i, f i ⊗ₜ[ℂ] b i := by
    have h := (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype] at h
    · exact h.symm
    · intro _; simp
  constructor
  · intro hzI i w
    let φ : Module.End ℂ 𝔤 := (b.coord i).smulRight w
    have hmem := lTensor_mem_of_mem_lieIdeal 𝔤 I φ hzI
    have hcalc : LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) φ z = f i ⊗ₜ[ℂ] w := by
      conv_lhs => rw [hz]
      rw [map_sum]
      simp only [LinearMap.lTensor_tmul, φ, LinearMap.smulRight_apply, Module.Basis.coord_apply,
        b.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul, TensorProduct.tmul_ite,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rwa [hcalc] at hmem
  · intro hf
    rw [hz]
    exact Submodule.sum_mem I.toSubmodule fun i _ => hf i (b i)

private lemma isMaximal_baseIdeal_of_isCoatom {I : LieIdeal ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤)}
    (hI : IsCoatom I) : (baseIdeal 𝔤 I).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  have : Nontrivial 𝔤 := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
  have hpos : 0 < Module.finrank ℂ 𝔤 := Module.finrank_pos
  let i₀ : Fin (Module.finrank ℂ 𝔤) := ⟨0, hpos⟩
  let b := Module.finBasis ℂ 𝔤
  constructor
  · intro h1
    apply hI.1
    ext z
    simp only [LieSubmodule.mem_top, iff_true]
    rw [lieIdeal_eq_ker_quotMap 𝔤 I, mem_ker_quotMapOfIdeal_iff]
    intro i
    exact (Ideal.eq_top_iff_one _).mpr h1 ▸ Submodule.mem_top
  · intro J' r hle hrnot hrJ'
    have hIlt : I < (quotMapOfIdeal 𝔤 J').ker := by
      refine lt_of_le_of_ne ?_ ?_
      · intro z hz
        rw [lieIdeal_eq_ker_quotMap 𝔤 I, mem_ker_quotMapOfIdeal_iff] at hz
        rw [mem_ker_quotMapOfIdeal_iff]
        exact fun i => hle (hz i)
      · intro heq
        apply hrnot
        intro w
        rw [heq, LieHom.mem_ker]
        simp [quotMapOfIdeal, Ideal.Quotient.eq_zero_iff_mem.mpr hrJ']
    have htop := hI.2 _ hIlt
    have hmem : (1 : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] b i₀ ∈ (quotMapOfIdeal 𝔤 J').ker := by
      rw [htop]
      exact LieSubmodule.mem_top _
    rw [mem_ker_quotMapOfIdeal_iff] at hmem
    have := hmem i₀
    simpa [b, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply] using this

private lemma finiteType_addMonoidAlgebra_int : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ ℤ) := by
  refine ⟨⟨{AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ),
      AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ)}, ?_⟩⟩
  rw [eq_top_iff]
  rintro p -
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact Subalgebra.zero_mem _
  | add p₁ p₂ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
  | single n r =>
    have hr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : ℂ) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hr]
    refine Subalgebra.smul_mem _ ?_ r
    cases n with
    | ofNat k =>
      have hk : AddMonoidAlgebra.single (Int.ofNat k) (1 : ℂ) =
          (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)) ^ k := by
        rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one]
        rfl
      rw [hk]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) k
    | negSucc k =>
      have hk : AddMonoidAlgebra.single (Int.negSucc k) (1 : ℂ) =
          (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ)) ^ (k + 1) := by
        rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]
        rfl
      rw [hk]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) (k + 1)

private noncomputable def laurentQuotEquivComplex (J : Ideal (AddMonoidAlgebra ℂ ℤ))
    [J.IsMaximal] : (AddMonoidAlgebra ℂ ℤ ⧸ J) ≃ₐ[ℂ] ℂ := by
  letI : Field (AddMonoidAlgebra ℂ ℤ ⧸ J) := Ideal.Quotient.field J
  have : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ ℤ) := finiteType_addMonoidAlgebra_int
  have : Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ ℤ ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective
  have : Module.Finite ℂ (AddMonoidAlgebra ℂ ℤ ⧸ J) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (AddMonoidAlgebra ℂ ℤ ⧸ J)
  have : Algebra.IsIntegral ℂ (AddMonoidAlgebra ℂ ℤ ⧸ J) :=
    Algebra.IsIntegral.of_finite ℂ (AddMonoidAlgebra ℂ ℤ ⧸ J)
  exact (AlgEquiv.ofBijective (Algebra.ofId ℂ (AddMonoidAlgebra ℂ ℤ ⧸ J))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

private noncomputable def complexTensorLieEquiv : (ℂ ⊗[ℂ] 𝔤) ≃ₗ⁅ℂ⁆ 𝔤 :=
  { TensorProduct.lid ℂ 𝔤 with
    map_lie' := by
      intro x y
      change (TensorProduct.lid ℂ 𝔤) ⁅x, y⁆ =
        ⁅(TensorProduct.lid ℂ 𝔤) x, (TensorProduct.lid ℂ 𝔤) y⁆
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => rw [add_lie, map_add, map_add, add_lie, hx₁, hx₂]
      | tmul c a =>
        induction y using TensorProduct.induction_on with
        | zero => rw [tensor_lie_zero, map_zero, lie_zero]
        | add y₁ y₂ hy₁ hy₂ => rw [tensor_lie_add, map_add, map_add, lie_add, hy₁, hy₂]
        | tmul d b =>
          simp [LieAlgebra.ExtendScalars.bracket_tmul, smul_lie, lie_smul, mul_smul,
            smul_comm c d] }

private noncomputable def extendScalarsEquiv {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) :
    (A ⊗[ℂ] 𝔤) ≃ₗ⁅ℂ⁆ (B ⊗[ℂ] 𝔤) :=
  { LieAlgebra.ExtendScalars.map e.toAlgHom (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤) with
    invFun := LieAlgebra.ExtendScalars.map e.symm.toAlgHom (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤)
    left_inv := fun z => by
      change (LieAlgebra.ExtendScalars.map e.symm.toAlgHom (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤))
        ((LieAlgebra.ExtendScalars.map e.toAlgHom (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤)) z) = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | tmul a x => simp
    right_inv := fun z => by
      change (LieAlgebra.ExtendScalars.map e.toAlgHom (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤))
        ((LieAlgebra.ExtendScalars.map e.symm.toAlgHom (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤)) z) = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | tmul b x => simp }

private noncomputable def loopQuotEquivBase {I : LieIdeal ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤)}
    (hI : IsCoatom I) : (LieAlgebra.loopAlgebra ℂ ℤ 𝔤 ⧸ I) ≃ₗ⁅ℂ⁆ 𝔤 := by
  let J := baseIdeal 𝔤 I
  have : J.IsMaximal := isMaximal_baseIdeal_of_isCoatom 𝔤 hI
  let e1 := lieEquivQuot
    (LieEquiv.refl : LieAlgebra.loopAlgebra ℂ ℤ 𝔤 ≃ₗ⁅ℂ⁆ LieAlgebra.loopAlgebra ℂ ℤ 𝔤)
    I (quotMapOfIdeal 𝔤 J).ker
    (fun z => by rw [lieIdeal_eq_ker_quotMap 𝔤 I]; rfl)
  let e2 := quotKerEquivOfSurjective (quotMapOfIdeal 𝔤 J) (quotMapOfIdeal_surjective 𝔤 J)
  let e3 := extendScalarsEquiv 𝔤 (laurentQuotEquivComplex J)
  exact e1.trans (e2.trans (e3.trans (complexTensorLieEquiv 𝔤)))

omit [FiniteDimensional ℂ 𝔤] in
private lemma exists_isCoatom_loop :
    ∃ I : LieIdeal ℂ (LieAlgebra.loopAlgebra ℂ ℤ 𝔤), IsCoatom I := by
  let evalOne : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] ℂ :=
    AddMonoidAlgebra.lift ℂ ℂ ℤ (1 : Multiplicative ℤ →* ℂ)
  let ev : LieAlgebra.loopAlgebra ℂ ℤ 𝔤 →ₗ⁅ℂ⁆ 𝔤 :=
    (complexTensorLieEquiv 𝔤).toLieHom.comp
      (LieAlgebra.ExtendScalars.map evalOne (LieHom.id : 𝔤 →ₗ⁅ℂ⁆ 𝔤))
  have hev : Function.Surjective ev := fun w =>
    ⟨(1 : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] w, by
      change (TensorProduct.lid ℂ 𝔤) (evalOne 1 ⊗ₜ[ℂ] w) = w
      simp⟩
  refine ⟨ev.ker, ?_, ?_⟩
  · intro htop
    have : Nontrivial 𝔤 := LieAlgebra.IsSimple.nontrivial ℂ 𝔤
    obtain ⟨w, hw⟩ := exists_ne (0 : 𝔤)
    have hmem : (1 : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] w ∈ ev.ker := by
      rw [htop]
      exact LieSubmodule.mem_top _
    rw [LieHom.mem_ker] at hmem
    have h1 : ev ((1 : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] w) = w := by
      change (TensorProduct.lid ℂ 𝔤) (evalOne 1 ⊗ₜ[ℂ] w) = w
      simp
    exact hw (h1.symm.trans hmem)
  · intro K hK
    have hne : K.map ev ≠ ⊥ := by
      intro hbot
      apply hK.ne
      exact le_antisymm hK.le (LieIdeal.map_eq_bot_iff.mp hbot)
    have hmap : K.map ev = ⊤ :=
      (LieAlgebra.IsSimple.eq_bot_or_eq_top (K.map ev)).resolve_left hne
    ext z
    simp only [LieSubmodule.mem_top, iff_true]
    have hz : ev z ∈ K.map ev := by
      rw [hmap]
      exact LieSubmodule.mem_top _
    obtain ⟨⟨k, hk⟩, hkeq⟩ := LieIdeal.mem_map_of_surjective hev hz
    have hsub : z - k ∈ ev.ker := by
      rw [LieHom.mem_ker, map_sub, hkeq, sub_self]
    have hzk : z - k ∈ K := hK.le hsub
    have := K.add_mem hzk hk
    simpa using this

end BurnsideAndIdeals

theorem OMA.solution : type_of% @OMA.S_mo_97843.main := by
  have hpart1 : ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]
      [FiniteDimensional ℂ 𝔤],
      (∃ I : LieIdeal ℂ (intrinsicLoopQuotient (affineLieAlg 𝔤)), IsCoatom I) ∧
      (∀ I : LieIdeal ℂ (intrinsicLoopQuotient (affineLieAlg 𝔤)),
        IsCoatom I → Nonempty ((intrinsicLoopQuotient (affineLieAlg 𝔤) ⧸ I) ≃ₗ⁅ℂ⁆ 𝔤)) := by
    intro 𝔤 _ _ _ _
    let e := intrinsicLoopQuotientEquivLoop 𝔤
    constructor
    · obtain ⟨J, hJ⟩ := exists_isCoatom_loop 𝔤
      exact ⟨LieIdeal.comap e.toLieHom J, isCoatom_comap_of_equiv e hJ⟩
    · intro I hI
      let J := LieIdeal.comap e.symm.toLieHom I
      have hJ : IsCoatom J := isCoatom_comap_of_equiv e.symm hI
      have hIJ : ∀ x, x ∈ I ↔ e x ∈ J := fun x => by simp [J]
      exact ⟨(lieEquivQuot e I J hIJ).trans (loopQuotEquivBase 𝔤 hJ)⟩
  refine ⟨hpart1, ?_⟩
  intro 𝔤₁ 𝔤₂ _ _ _ _ _ _ _ _ ⟨e⟩
  let eQ := lieEquivIntrinsicLoopQuotient e
  obtain ⟨I₂, hI₂⟩ := (hpart1 𝔤₂).1
  let I₁ := LieIdeal.comap eQ.toLieHom I₂
  have hI₁ : IsCoatom I₁ := isCoatom_comap_of_equiv eQ hI₂
  obtain ⟨e₁⟩ := (hpart1 𝔤₁).2 I₁ hI₁
  obtain ⟨e₂⟩ := (hpart1 𝔤₂).2 I₂ hI₂
  exact ⟨e₁.symm.trans ((lieEquivQuot eQ I₁ I₂ (fun _ => Iff.rfl)).trans e₂)⟩

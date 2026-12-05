import OMAStatements.S_mo_394465
import Mathlib

namespace OMA.MO394465Aux

open TensorProduct

/-- As an algebra, `ℚ[ℚˣ] ⊗ ℚ[X]`; with the coproduct below it is the coordinate ring of an
affine group of maps `x ↦ γ x + b`, a commutative but non-cocommutative Hopf algebra. -/
abbrev AA : Type := MonoidAlgebra ℚ ℚˣ ⊗[ℚ] Polynomial ℚ

noncomputable def gr (γ : ℚˣ) : AA := MonoidAlgebra.of ℚ ℚˣ γ ⊗ₜ[ℚ] (1 : Polynomial ℚ)

noncomputable def xx : AA := (1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] (Polynomial.X : Polynomial ℚ)

noncomputable def γ0 : ℚˣ := Units.mk0 2 two_ne_zero

noncomputable def liftAA {B : Type} [CommRing B] [Algebra ℚ B] (φ : ℚˣ →* B) (b : B) :
    AA →ₐ[ℚ] B :=
  Algebra.TensorProduct.lift (MonoidAlgebra.lift ℚ B ℚˣ φ) (Polynomial.aeval b)
    (fun _ _ => Commute.all _ _)

lemma liftAA_gr {B : Type} [CommRing B] [Algebra ℚ B] (φ : ℚˣ →* B) (b : B) (γ : ℚˣ) :
    liftAA φ b (gr γ) = φ γ := by
  simp [liftAA, gr, Algebra.TensorProduct.lift_tmul]

lemma liftAA_xx {B : Type} [CommRing B] [Algebra ℚ B] (φ : ℚˣ →* B) (b : B) :
    liftAA φ b xx = b := by
  simp [liftAA, xx, Algebra.TensorProduct.lift_tmul]

lemma single_one_eq (r : ℚ) :
    (MonoidAlgebra.single (1 : ℚˣ) r ⊗ₜ[ℚ] (1 : Polynomial ℚ) : AA) = r • gr 1 := by
  rw [gr, TensorProduct.smul_tmul', MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]

lemma AA_ext {B : Type} [Semiring B] [Algebra ℚ B] {f g : AA →ₐ[ℚ] B}
    (h1 : ∀ γ : ℚˣ, f (gr γ) = g (gr γ)) (h2 : f xx = g xx) : f = g := by
  apply Algebra.TensorProduct.ext
  · apply MonoidAlgebra.algHom_ext
    · intro γ
      simpa [gr] using h1 γ
    · apply AlgHom.ext
      intro r
      show f (MonoidAlgebra.single (1 : ℚˣ) r ⊗ₜ[ℚ] (1 : Polynomial ℚ)) =
        g (MonoidAlgebra.single (1 : ℚˣ) r ⊗ₜ[ℚ] (1 : Polynomial ℚ))
      rw [single_one_eq, map_smul, map_smul, h1]
  · apply Polynomial.algHom_ext
    simpa [xx] using h2

noncomputable def grHom : ℚˣ →* AA :=
  ((Algebra.TensorProduct.includeLeft : MonoidAlgebra ℚ ℚˣ →ₐ[ℚ] AA) :
    MonoidAlgebra ℚ ℚˣ →* AA).comp (MonoidAlgebra.of ℚ ℚˣ)

lemma grHom_apply (γ : ℚˣ) : grHom γ = gr γ := by
  simp [grHom, gr]

lemma gr_mul (a c : ℚˣ) : gr a * gr c = gr (a * c) := by
  rw [← grHom_apply, ← grHom_apply, ← grHom_apply, map_mul]

lemma gr_one : gr 1 = 1 := by
  rw [← grHom_apply, map_one]

noncomputable def diagHom : ℚˣ →* AA ⊗[ℚ] AA where
  toFun γ := gr γ ⊗ₜ[ℚ] gr γ
  map_one' := by rw [gr_one]; rfl
  map_mul' a c := by
    rw [← gr_mul, Algebra.TensorProduct.tmul_mul_tmul]

lemma diagHom_apply (γ : ℚˣ) : diagHom γ = gr γ ⊗ₜ[ℚ] gr γ := rfl

noncomputable def comulA : AA →ₐ[ℚ] AA ⊗[ℚ] AA :=
  liftAA (B := AA ⊗[ℚ] AA) diagHom (xx ⊗ₜ[ℚ] (1 : AA) + gr γ0 ⊗ₜ[ℚ] xx)

noncomputable def counitA : AA →ₐ[ℚ] ℚ := liftAA 1 0

lemma comulA_gr (γ : ℚˣ) : comulA (gr γ) = gr γ ⊗ₜ[ℚ] gr γ := by
  rw [comulA, liftAA_gr, diagHom_apply]

lemma comulA_xx : comulA xx = xx ⊗ₜ[ℚ] (1 : AA) + gr γ0 ⊗ₜ[ℚ] xx := by
  rw [comulA, liftAA_xx]

lemma counitA_gr (γ : ℚˣ) : counitA (gr γ) = 1 := by
  rw [counitA, liftAA_gr]; rfl

lemma counitA_xx : counitA xx = 0 := by
  rw [counitA, liftAA_xx]

noncomputable instance bialgAA : Bialgebra ℚ AA :=
  Bialgebra.ofAlgHom comulA counitA
    (by
      apply AA_ext
      · intro γ
        simp [comulA_gr]
      · simp [comulA_xx, comulA_gr, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]
        rfl)
    (by
      apply AA_ext
      · intro γ
        simp [comulA_gr, counitA_gr]
      · simp [comulA_xx, counitA_gr, counitA_xx])
    (by
      apply AA_ext
      · intro γ
        simp [comulA_gr, counitA_gr]
      · simp [comulA_xx, counitA_gr, counitA_xx])

lemma comulAlgHom_AA : Bialgebra.comulAlgHom ℚ AA = comulA := by
  apply AlgHom.ext; intro x; rfl

lemma counitAlgHom_AA : Bialgebra.counitAlgHom ℚ AA = counitA := by
  apply AlgHom.ext; intro x; rfl

lemma comul_AA (x : AA) : Coalgebra.comul (R := ℚ) x = comulA x := rfl

noncomputable def antipodeA : AA →ₐ[ℚ] AA :=
  liftAA (grHom.comp (invMonoidHom : ℚˣ →* ℚˣ)) (-(gr γ0⁻¹ * xx))

lemma antipodeA_gr (γ : ℚˣ) : antipodeA (gr γ) = gr γ⁻¹ := by
  rw [antipodeA, liftAA_gr]; simp [grHom_apply]

lemma antipodeA_xx : antipodeA xx = -(gr γ0⁻¹ * xx) := by
  rw [antipodeA, liftAA_xx]

noncomputable instance hopfAA : HopfAlgebra ℚ AA :=
  HopfAlgebra.ofAlgHom antipodeA
    (by
      rw [comulAlgHom_AA, counitAlgHom_AA]
      apply AA_ext
      · intro γ
        show (Algebra.TensorProduct.lift antipodeA (AlgHom.id ℚ AA) (fun _ _ => Commute.all _ _))
          (comulA (gr γ)) = Algebra.ofId ℚ AA (counitA (gr γ))
        rw [comulA_gr, counitA_gr, map_one]
        show antipodeA (gr γ) * gr γ = 1
        rw [antipodeA_gr, gr_mul, inv_mul_cancel, gr_one]
      · show (Algebra.TensorProduct.lift antipodeA (AlgHom.id ℚ AA) (fun _ _ => Commute.all _ _))
          (comulA xx) = Algebra.ofId ℚ AA (counitA xx)
        rw [comulA_xx, counitA_xx, map_zero, map_add]
        show antipodeA xx * 1 + antipodeA (gr γ0) * xx = 0
        rw [antipodeA_gr, antipodeA_xx]
        ring)
    (by
      rw [comulAlgHom_AA, counitAlgHom_AA]
      apply AA_ext
      · intro γ
        show (Algebra.TensorProduct.lift (AlgHom.id ℚ AA) antipodeA (fun _ _ => Commute.all _ _))
          (comulA (gr γ)) = Algebra.ofId ℚ AA (counitA (gr γ))
        rw [comulA_gr, counitA_gr, map_one]
        show gr γ * antipodeA (gr γ) = 1
        rw [antipodeA_gr, gr_mul, mul_inv_cancel, gr_one]
      · show (Algebra.TensorProduct.lift (AlgHom.id ℚ AA) antipodeA (fun _ _ => Commute.all _ _))
          (comulA xx) = Algebra.ofId ℚ AA (counitA xx)
        rw [comulA_xx, counitA_xx, map_zero, map_add]
        show xx * antipodeA 1 + gr γ0 * antipodeA xx = 0
        have hg : gr γ0 * gr γ0⁻¹ = 1 := by rw [gr_mul, mul_inv_cancel, gr_one]
        rw [map_one, antipodeA_xx]
        linear_combination (-xx) * hg)

abbrev KQ := MonoidAlgebra ℚ ℚˣ

noncomputable def sAlg : AA →ₐ[ℚ] KQ :=
  liftAA (MonoidAlgebra.of ℚ ℚˣ) (1 - MonoidAlgebra.of ℚ ℚˣ γ0)

noncomputable def tAlg : AA →ₐ[ℚ] KQ := liftAA (MonoidAlgebra.of ℚ ℚˣ) 0

lemma counit_of (γ : ℚˣ) : Coalgebra.counit (R := ℚ) (MonoidAlgebra.of ℚ ℚˣ γ) = 1 := by
  simp [MonoidAlgebra.of_apply]

lemma comul_of (γ : ℚˣ) : Coalgebra.comul (R := ℚ) (MonoidAlgebra.of ℚ ℚˣ γ) =
    MonoidAlgebra.of ℚ ℚˣ γ ⊗ₜ MonoidAlgebra.of ℚ ℚˣ γ := by
  simp [MonoidAlgebra.of_apply]

noncomputable def sB : AA →ₐc[ℚ] KQ :=
  BialgHom.ofAlgHom sAlg
    (by
      rw [counitAlgHom_AA]
      apply AA_ext
      · intro γ
        simp [sAlg, liftAA_gr, counitA_gr, counit_of]
      · simp [sAlg, liftAA_xx, counitA_xx, counit_of])
    (by
      rw [comulAlgHom_AA]
      apply AA_ext
      · intro γ
        simp [sAlg, liftAA_gr, comulA_gr, comul_of]
      · simp [sAlg, liftAA_xx, liftAA_gr, comulA_xx, comul_of, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub]
        abel)

noncomputable def tB : AA →ₐc[ℚ] KQ :=
  BialgHom.ofAlgHom tAlg
    (by
      rw [counitAlgHom_AA]
      apply AA_ext
      · intro γ
        simp [tAlg, liftAA_gr, counitA_gr, counit_of]
      · simp [tAlg, liftAA_xx, counitA_xx])
    (by
      rw [comulAlgHom_AA]
      apply AA_ext
      · intro γ
        simp [tAlg, liftAA_gr, comulA_gr, comul_of]
      · simp [tAlg, liftAA_xx, liftAA_gr, comulA_xx])

lemma sB_gr (γ : ℚˣ) : sB (gr γ) = MonoidAlgebra.of ℚ ℚˣ γ := liftAA_gr _ _ _
lemma sB_xx : sB xx = 1 - MonoidAlgebra.of ℚ ℚˣ γ0 := liftAA_xx _ _
lemma tB_gr (γ : ℚˣ) : tB (gr γ) = MonoidAlgebra.of ℚ ℚˣ γ := liftAA_gr _ _ _
lemma tB_xx : tB xx = 0 := liftAA_xx _ _

noncomputable def χ0 : KQ →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ ℚˣ (Units.coeHom ℚ)

lemma χ0_of (γ : ℚˣ) : χ0 (MonoidAlgebra.of ℚ ℚˣ γ) = (γ : ℚ) := by
  simp [χ0]

open OMA.S_mo_394465 in
abbrev P0 : Subgroup (ℚˣ × ℚˣ) := fiberGroup (1 : ℚˣ →* Unit) (1 : ℚˣ →* Unit)

noncomputable def χ : MonoidAlgebra ℚ P0 →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ P0 ((Units.coeHom ℚ).comp ((MonoidHom.fst ℚˣ ℚˣ).comp P0.subtype))

noncomputable def ψ : MonoidAlgebra ℚ P0 →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ P0 ((Units.coeHom ℚ).comp ((MonoidHom.snd ℚˣ ℚˣ).comp P0.subtype))

lemma hχ (y : MonoidAlgebra ℚ P0) :
    χ y = χ0 (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.fst ℚˣ ℚˣ).comp P0.subtype) y) := by
  have : χ = χ0.comp (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.fst ℚˣ ℚˣ).comp P0.subtype) :
      MonoidAlgebra ℚ P0 →ₐ[ℚ] KQ) := by
    apply MonoidAlgebra.algHom_ext
    · intro p
      simp [χ, χ0]
    · apply AlgHom.ext; intro r; simp
  rw [this]; rfl

lemma hψ (y : MonoidAlgebra ℚ P0) :
    ψ y = χ0 (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.snd ℚˣ ℚˣ).comp P0.subtype) y) := by
  have : ψ = χ0.comp (MonoidAlgebra.mapDomainBialgHom ℚ ((MonoidHom.snd ℚˣ ℚˣ).comp P0.subtype) :
      MonoidAlgebra ℚ P0 →ₐ[ℚ] KQ) := by
    apply MonoidAlgebra.algHom_ext
    · intro p
      simp [ψ, χ0]
    · apply AlgHom.ext; intro r; simp
  rw [this]; rfl

lemma hsym (y : MonoidAlgebra ℚ P0) :
    LinearMap.mul' ℚ ℚ (TensorProduct.map χ.toLinearMap ψ.toLinearMap (Coalgebra.comul y)) =
    LinearMap.mul' ℚ ℚ (TensorProduct.map ψ.toLinearMap χ.toLinearMap (Coalgebra.comul y)) := by
  conv_lhs => rw [← Coalgebra.comm_comul ℚ y]
  generalize Coalgebra.comul (R := ℚ) y = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

end OMA.MO394465Aux

open OMA.MO394465Aux OMA.S_mo_394465 TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394465.main) := by
  intro hmain
  have hyp : (MonoidAlgebra.mapDomainBialgHom ℚ (1 : ℚˣ →* Unit)).comp sB =
      (MonoidAlgebra.mapDomainBialgHom ℚ (1 : ℚˣ →* Unit)).comp tB := by
    apply BialgHom.coe_toAlgHom_injective
    apply AA_ext
    · intro γ
      simp [sB_gr, tB_gr, MonoidAlgebra.of_apply]
    · simp only [BialgHom.coe_toAlgHom, BialgHom.comp_apply, sB_xx, tB_xx, map_sub, map_one,
        map_zero, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainBialgHom_single]
      rw [MonoidAlgebra.one_def]
      exact sub_self _
  obtain ⟨l, ⟨hl1, hl2⟩, -⟩ := hmain ℚ ℚˣ ℚˣ Unit 1 1 AA sB tB hyp
  have hls : ∀ a, χ (l a) = χ0 (sB a) := by
    intro a
    rw [← hl1, BialgHom.comp_apply]
    exact hχ (l a)
  have hlt : ∀ a, ψ (l a) = χ0 (tB a) := by
    intro a
    rw [← hl2, BialgHom.comp_apply]
    exact hψ (l a)
  have hcl : Coalgebra.comul (R := ℚ) (l xx) =
      TensorProduct.map (l : AA →ₗ[ℚ] MonoidAlgebra ℚ P0) (l : AA →ₗ[ℚ] MonoidAlgebra ℚ P0)
      (Coalgebra.comul (R := ℚ) xx) :=
    (LinearMap.congr_fun (CoalgHomClass.map_comp_comul l) xx).symm
  have key := hsym (l xx)
  rw [hcl, comul_AA, comulA_xx] at key
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    BialgHom.coe_toLinearMap, map_one] at key
  rw [hls, hls, hlt, hlt, sB_xx, tB_xx, sB_gr, tB_gr] at key
  simp only [map_sub, map_one, map_zero, χ0_of] at key
  norm_num [γ0] at key

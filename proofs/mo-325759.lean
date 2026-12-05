import OMAStatements.S_mo_325759

open Manifold
open scoped Manifold ContDiff Topology

namespace OMA.M_mo_325759

private abbrev EG := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)

private def e0 : Fin 2 → ℝ := ![1, 0]
private def e1 : Fin 2 → ℝ := ![0, 1]

private def detE (A : EG) : ℝ :=
  A e0 0 * A e1 1 - A e0 1 * A e1 0

private lemma continuous_detE : Continuous detE := by
  unfold detE
  fun_prop

private lemma detE_eq_toMatrix (A : EG) :
    detE A = (LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det := by
  rw [Matrix.det_fin_two]
  simp only [detE, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  have he0 : Pi.single (0 : Fin 2) (1 : ℝ) = e0 := by ext i; fin_cases i <;> rfl
  have he1 : Pi.single (1 : Fin 2) (1 : ℝ) = e1 := by ext i; fin_cases i <;> rfl
  rw [he0, he1]
  ring

private lemma detE_one : detE 1 = 1 := by
  simp [detE, e0, e1]

private lemma detE_mul (A B : EG) : detE (A * B) = detE A * detE B := by
  rw [detE_eq_toMatrix, detE_eq_toMatrix, detE_eq_toMatrix]
  have hmul : LinearMap.toMatrix' ((A * B : EG) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) *
        LinearMap.toMatrix' (B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
    rw [← LinearMap.toMatrix'_comp]
    rfl
  rw [hmul, Matrix.det_mul]

private noncomputable def invE (A : EG) : EG :=
  (Matrix.toLin' (LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))⁻¹).toContinuousLinearMap

private lemma mul_invE {A : EG} (hA : detE A ≠ 0) : A * invE A = 1 := by
  have hdet : IsUnit (LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det := by
    rw [← detE_eq_toMatrix]
    exact hA.isUnit
  ext v : 1
  change A (invE A v) = v
  have h1 : (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (invE A v) =
      (Matrix.toLin' (LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) *
        (LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))⁻¹)) v := by
    rw [Matrix.toLin'_mul]
    simp [invE]
  rw [← ContinuousLinearMap.coe_coe, h1, Matrix.mul_nonsing_inv _ hdet, Matrix.toLin'_one]
  rfl

private lemma invE_mul {A : EG} (hA : detE A ≠ 0) : invE A * A = 1 := by
  have hdet : IsUnit (LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).det := by
    rw [← detE_eq_toMatrix]
    exact hA.isUnit
  ext v : 1
  change invE A (A v) = v
  have h1 : invE A (A v) =
      (Matrix.toLin' ((LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))⁻¹ *
        LinearMap.toMatrix' (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))) v := by
    rw [Matrix.toLin'_mul]
    simp [invE]
  rw [h1, Matrix.nonsing_inv_mul _ hdet, Matrix.toLin'_one]
  rfl

private lemma isUnit_of_detE_ne_zero {A : EG} (hA : detE A ≠ 0) : IsUnit A :=
  ⟨⟨A, invE A, mul_invE hA, invE_mul hA⟩, rfl⟩

private def GPosSet : Set EG := {A : EG | 0 < detE A}

private abbrev GPos : Type := GPosSet

private lemma isOpen_GPos : IsOpen GPosSet :=
  isOpen_Ioi.preimage continuous_detE

private noncomputable instance : Group GPos where
  one := ⟨1, by change 0 < detE 1; rw [detE_one]; exact one_pos⟩
  mul A B := ⟨A.1 * B.1, by change 0 < detE (A.1 * B.1); rw [detE_mul]; exact mul_pos A.2 B.2⟩
  inv A := ⟨invE A.1, by
    change 0 < detE (invE A.1)
    have hmul : detE A.1 * detE (invE A.1) = 1 := by
      rw [← detE_mul, mul_invE A.2.ne', detE_one]
    exact pos_of_mul_pos_right (hmul ▸ one_pos) A.2.le⟩
  mul_assoc A B C := by ext1; exact mul_assoc _ _ _
  one_mul A := by ext1; exact one_mul _
  mul_one A := by ext1; exact mul_one _
  inv_mul_cancel A := by ext1; exact invE_mul A.2.ne'

private instance : Nonempty GPos := ⟨1⟩

private lemma GPos_val_inv (A : GPos) : (A⁻¹ : GPos).1 = Ring.inverse A.1 := by
  have hu := isUnit_of_detE_ne_zero A.2.ne'
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq, Ring.inverse_unit]
  exact (u.inv_eq_of_mul_eq_one_right (by rw [hu_eq]; exact mul_invE A.2.ne')).symm

private noncomputable instance : ChartedSpace EG GPos :=
  isOpen_GPos.isOpenEmbedding_subtypeVal.singletonChartedSpace

private instance : IsManifold 𝓘(ℝ, EG) ∞ GPos :=
  isOpen_GPos.isOpenEmbedding_subtypeVal.isManifold_singleton

private instance : LieGroup 𝓘(ℝ, EG) ∞ GPos where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpen_GPos.isOpenEmbedding_subtypeVal
    have hcomp : (Subtype.val : GPos → EG) ∘ (fun p : GPos × GPos => p.1 * p.2) =
        (fun q : EG × EG => q.1 * q.2) ∘ (fun p : GPos × GPos => (p.1.1, p.2.1)) := rfl
    rw [hcomp]
    have hval : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ (Subtype.val : GPos → EG) :=
      contMDiff_isOpenEmbedding isOpen_GPos.isOpenEmbedding_subtypeVal
    have hpair : ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, EG)) 𝓘(ℝ, EG × EG) ∞
        (fun p : GPos × GPos => (p.1.1, p.2.1)) :=
      (hval.comp contMDiff_fst).prodMk_space (hval.comp contMDiff_snd)
    exact (contMDiff_iff_contDiff.mpr contDiff_mul).comp hpair
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpen_GPos.isOpenEmbedding_subtypeVal
    have hcomp : (Subtype.val : GPos → EG) ∘ (fun A : GPos => A⁻¹) =
        Ring.inverse ∘ (Subtype.val : GPos → EG) := by
      funext A
      exact GPos_val_inv A
    rw [hcomp]
    intro A
    have hval : ContMDiffAt 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ (Subtype.val : GPos → EG) A :=
      (contMDiff_isOpenEmbedding isOpen_GPos.isOpenEmbedding_subtypeVal).contMDiffAt
    refine ContMDiffAt.comp A ?_ hval
    rw [contMDiffAt_iff_contDiffAt]
    obtain ⟨u, hu⟩ := isUnit_of_detE_ne_zero A.2.ne'
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u

private abbrev EH := ℝ × ℝ × ℝ

private def HPosSet : Set EH := {x : EH | 0 < x.1 ∧ 0 < x.2.2}

private abbrev HPos : Type := HPosSet

private lemma isOpen_HPos : IsOpen HPosSet :=
  (isOpen_Ioi.preimage continuous_fst).inter
    (isOpen_Ioi.preimage (continuous_snd.comp continuous_snd))

private def hOne : HPos := ⟨(1, 0, 1), one_pos, one_pos⟩

private def hMul (x y : HPos) : HPos :=
  ⟨(x.1.1 * y.1.1, x.1.1 * y.1.2.1 + x.1.2.1 * y.1.2.2, x.1.2.2 * y.1.2.2),
    mul_pos x.2.1 y.2.1, mul_pos x.2.2 y.2.2⟩

private noncomputable def hInv (x : HPos) : HPos :=
  ⟨(x.1.1⁻¹, -x.1.2.1 / (x.1.1 * x.1.2.2), x.1.2.2⁻¹),
    inv_pos.mpr x.2.1, inv_pos.mpr x.2.2⟩

private noncomputable instance : Group HPos where
  one := hOne
  mul := hMul
  inv := hInv
  mul_assoc x y z := by
    change hMul (hMul x y) z = hMul x (hMul y z)
    apply Subtype.ext
    ext <;> simp [hMul] <;> ring
  one_mul x := by
    change hMul hOne x = x
    apply Subtype.ext
    ext <;> simp [hMul, hOne]
  mul_one x := by
    change hMul x hOne = x
    apply Subtype.ext
    ext <;> simp [hMul, hOne]
  inv_mul_cancel x := by
    change hMul (hInv x) x = hOne
    have ha : x.1.1 ≠ 0 := x.2.1.ne'
    have hd : x.1.2.2 ≠ 0 := x.2.2.ne'
    apply Subtype.ext
    ext
    · change x.1.1⁻¹ * x.1.1 = 1
      exact inv_mul_cancel₀ ha
    · change x.1.1⁻¹ * x.1.2.1 + (-x.1.2.1 / (x.1.1 * x.1.2.2)) * x.1.2.2 = 0
      field_simp [ha, hd]
      ring
    · change x.1.2.2⁻¹ * x.1.2.2 = 1
      exact inv_mul_cancel₀ hd

private instance : Nonempty HPos := ⟨1⟩

private instance : ConnectedSpace HPos := by
  have hconv : Convex ℝ HPosSet := by
    intro x hx y hy a b ha hb hab
    rcases lt_or_eq_of_le ha with ha' | rfl
    · refine ⟨add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)⟩
    · simp only [zero_add] at hab
      subst hab
      simpa using hy
  have hne : HPosSet.Nonempty := ⟨(1, 0, 1), one_pos, one_pos⟩
  exact isConnected_iff_connectedSpace.mp (hconv.isPathConnected hne).isConnected

private noncomputable instance : ChartedSpace EH HPos :=
  isOpen_HPos.isOpenEmbedding_subtypeVal.singletonChartedSpace

private instance : IsManifold 𝓘(ℝ, EH) ∞ HPos :=
  isOpen_HPos.isOpenEmbedding_subtypeVal.isManifold_singleton

private instance : LieGroup 𝓘(ℝ, EH) ∞ HPos where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpen_HPos.isOpenEmbedding_subtypeVal
    have hcomp : (Subtype.val : HPos → EH) ∘ (fun p : HPos × HPos => p.1 * p.2) =
        (fun q : EH × EH => (q.1.1 * q.2.1, q.1.1 * q.2.2.1 + q.1.2.1 * q.2.2.2,
          q.1.2.2 * q.2.2.2)) ∘ (fun p : HPos × HPos => (p.1.1, p.2.1)) := rfl
    rw [hcomp]
    have hval : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EH) ∞ (Subtype.val : HPos → EH) :=
      contMDiff_isOpenEmbedding isOpen_HPos.isOpenEmbedding_subtypeVal
    have hpair : ContMDiff (𝓘(ℝ, EH).prod 𝓘(ℝ, EH)) 𝓘(ℝ, EH × EH) ∞
        (fun p : HPos × HPos => (p.1.1, p.2.1)) :=
      (hval.comp contMDiff_fst).prodMk_space (hval.comp contMDiff_snd)
    refine ContMDiff.comp ?_ hpair
    rw [contMDiff_iff_contDiff]
    fun_prop
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpen_HPos.isOpenEmbedding_subtypeVal
    have hcomp : (Subtype.val : HPos → EH) ∘ (fun x : HPos => x⁻¹) =
        (fun x : EH => (x.1⁻¹, -x.2.1 / (x.1 * x.2.2), x.2.2⁻¹)) ∘
          (Subtype.val : HPos → EH) := rfl
    rw [hcomp]
    intro x
    have hval : ContMDiffAt 𝓘(ℝ, EH) 𝓘(ℝ, EH) ∞ (Subtype.val : HPos → EH) x :=
      (contMDiff_isOpenEmbedding isOpen_HPos.isOpenEmbedding_subtypeVal).contMDiffAt
    refine ContMDiffAt.comp x ?_ hval
    rw [contMDiffAt_iff_contDiffAt]
    have ha : x.1.1 ≠ 0 := x.2.1.ne'
    have hd : x.1.2.2 ≠ 0 := x.2.2.ne'
    have h1 : ContDiffAt ℝ ∞ (fun p : EH => p.1⁻¹) x.1 := contDiffAt_fst.inv ha
    have h21 : ContDiffAt ℝ ∞ (fun p : EH => -p.2.1 / (p.1 * p.2.2)) x.1 :=
      (contDiffAt_fst.comp x.1 contDiffAt_snd).neg.div
        (contDiffAt_fst.mul (contDiffAt_snd.comp x.1 contDiffAt_snd)) (mul_ne_zero ha hd)
    have h22 : ContDiffAt ℝ ∞ (fun p : EH => p.2.2⁻¹) x.1 :=
      (contDiffAt_snd.comp x.1 contDiffAt_snd).inv hd
    exact h1.prodMk (h21.prodMk h22)

private noncomputable def upperLin (x : EH) : EG :=
  { toLinearMap :=
      { toFun := fun v => ![x.1 * v 0 + x.2.1 * v 1, x.2.2 * v 1]
        map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
    cont := by
      refine continuous_pi (fun i => ?_)
      fin_cases i <;> dsimp <;> fun_prop }

private noncomputable def upperLinMap : EH →ₗ[ℝ] EG :=
  { toFun := upperLin
    map_add' := fun x y => by
      ext v i
      fin_cases i <;> simp [upperLin] <;> ring
    map_smul' := fun c x => by
      ext v i
      fin_cases i <;> simp [upperLin] <;> ring }

private noncomputable def upperCLM : EH →L[ℝ] EG :=
  LinearMap.toContinuousLinearMap upperLinMap

private lemma upperLin_det (x : EH) : detE (upperLin x) = x.1 * x.2.2 := by
  simp [detE, upperLin, e0, e1]

private noncomputable def iotaHom : HPos →* GPos where
  toFun x := ⟨upperLin x.1, by
    change 0 < detE (upperLin x.1)
    rw [upperLin_det]
    exact mul_pos x.2.1 x.2.2⟩
  map_one' := by
    apply Subtype.ext
    ext v i
    change upperLin (1, 0, 1) v i = (1 : EG) v i
    fin_cases i <;> simp [upperLin]
  map_mul' x y := by
    apply Subtype.ext
    ext v i
    change upperLin (x.1.1 * y.1.1, x.1.1 * y.1.2.1 + x.1.2.1 * y.1.2.2, x.1.2.2 * y.1.2.2) v i =
      upperLin x.1 (upperLin y.1 v) i
    fin_cases i <;> simp [upperLin] <;> ring

private lemma iotaHom_contMDiff : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EG) ∞ iotaHom := by
  apply ContMDiff.of_comp_isOpenEmbedding isOpen_GPos.isOpenEmbedding_subtypeVal
  have hcomp : (Subtype.val : GPos → EG) ∘ iotaHom = upperCLM ∘ (Subtype.val : HPos → EH) := rfl
  rw [hcomp]
  have hval : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EH) ∞ (Subtype.val : HPos → EH) :=
    contMDiff_isOpenEmbedding isOpen_HPos.isOpenEmbedding_subtypeVal
  exact (contMDiff_iff_contDiff.mpr upperCLM.contDiff).comp hval

private lemma iotaHom_inj : Function.Injective iotaHom := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · have h0 := congrFun (congrArg (fun f : EG => f e0) h) 0
    simpa [iotaHom, upperLin, e0] using h0
  · have h1 := congrFun (congrArg (fun f : EG => f e1) h) 0
    simpa [iotaHom, upperLin, e1] using h1
  · have h2 := congrFun (congrArg (fun f : EG => f e1) h) 1
    simpa [iotaHom, upperLin, e1] using h2

private lemma hasMFDerivAt_openSubset {E₁ E₂ M₁ M₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    [Nonempty M₁] [Nonempty M₂]
    (e₁ : M₁ → E₁) (e₂ : M₂ → E₂)
    (he₁ : Topology.IsOpenEmbedding e₁) (he₂ : Topology.IsOpenEmbedding e₂)
    [c₁ : ChartedSpace E₁ M₁] [c₂ : ChartedSpace E₂ M₂]
    (hc₁ : c₁ = he₁.singletonChartedSpace)
    (hc₂ : c₂ = he₂.singletonChartedSpace)
    (f : M₁ → M₂) (g : E₁ → E₂) (L : E₁ →L[ℝ] E₂)
    (hfg : ∀ x : M₁, e₂ (f x) = g (e₁ x))
    (x₀ : M₁) (hg : HasFDerivAt g L (e₁ x₀)) :
    HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x₀
      { toLinearMap := L.toLinearMap
        cont := L.continuous } := by
  subst hc₁ hc₂
  let : ChartedSpace E₁ M₁ := he₁.singletonChartedSpace
  let : ChartedSpace E₂ M₂ := he₂.singletonChartedSpace
  have hcont : ContinuousAt f x₀ := by
    have hcomp : ContinuousAt (e₂ ∘ f) x₀ := by
      have hfun : e₂ ∘ f = fun x : M₁ => g (e₁ x) := funext hfg
      rw [hfun]
      exact hg.continuousAt.comp he₁.continuous.continuousAt
    exact he₂.isEmbedding.continuousAt_iff.mpr hcomp
  refine ⟨hcont, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) x₀ f =ᶠ[𝓝 (e₁ x₀)] g := by
    filter_upwards [he₁.isOpen_range.mem_nhds ⟨x₀, rfl⟩] with z hz
    obtain ⟨z', rfl⟩ := hz
    change e₂ (f (he₁.toOpenPartialHomeomorph.symm (e₁ z'))) = g (e₁ z')
    have hsymm : he₁.toOpenPartialHomeomorph.symm (e₁ z') = z' :=
      he₁.toOpenPartialHomeomorph.left_inv (Set.mem_univ z')
    rw [hsymm]
    exact hfg z'
  have hfd : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) x₀ f) L
      Set.univ (e₁ x₀) :=
    (hg.congr_of_eventuallyEq hev).hasFDerivWithinAt
  have hrange : Set.range (𝓘(ℝ, E₁)) = Set.univ := by simp [modelWithCornersSelf_coe]
  have hpt : extChartAt 𝓘(ℝ, E₁) x₀ x₀ = e₁ x₀ := rfl
  rw [hrange, hpt]
  refine ⟨⟨fun U hU => ?_⟩⟩
  have hU' : U ∈ 𝓝 (0 : E₂) := by exact hU
  obtain ⟨V, hV, hle⟩ := hfd.isLittleOTVS.exists_eventuallyLE_mul U hU'
  refine ⟨V, by exact hV, fun ε hε => ?_⟩
  change ∀ᶠ p in 𝓝[Set.univ] e₁ x₀ ×ˢ pure (e₁ x₀), _
  rw [Filter.eventually_prod_iff]
  refine ⟨_, hle ε hε, ({e₁ x₀} : Set E₁), Filter.mem_pure.mpr rfl, ?_⟩
  intro x hx y hy
  have hy' : y = e₁ x₀ := hy
  subst hy'
  exact hx

private lemma mfderiv_iota_apply (v : GroupLieAlgebra 𝓘(ℝ, EH) HPos) :
    mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) iotaHom (1 : HPos) v = upperCLM v := by
  have hhas := hasMFDerivAt_openSubset (Subtype.val : HPos → EH) (Subtype.val : GPos → EG)
    isOpen_HPos.isOpenEmbedding_subtypeVal isOpen_GPos.isOpenEmbedding_subtypeVal rfl rfl
    iotaHom upperCLM upperCLM
    (fun x => by
      ext w i
      fin_cases i <;> simp [iotaHom, upperCLM, upperLinMap, upperLin])
    (1 : HPos) upperCLM.hasFDerivAt
  exact congrArg (fun f => f v) hhas.mfderiv

private lemma mfderiv_conj_apply (h : HPos) (v : GroupLieAlgebra 𝓘(ℝ, EG) GPos) :
    OMA.S_mo_325759.adLie (E := EG) (iotaHom h) v =
      (iotaHom h).1 * (show EG from v) * ((iotaHom h)⁻¹).1 := by
  let conjL : EG →L[ℝ] EG :=
    { toLinearMap :=
        { toFun := fun X => (iotaHom h).1 * X * ((iotaHom h)⁻¹).1
          map_add' := fun X Y => by simp [mul_add, add_mul]
          map_smul' := fun c X => by simp }
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  have hhas := hasMFDerivAt_openSubset (Subtype.val : GPos → EG) (Subtype.val : GPos → EG)
    isOpen_GPos.isOpenEmbedding_subtypeVal isOpen_GPos.isOpenEmbedding_subtypeVal rfl rfl
    (fun x : GPos => iotaHom h * x * (iotaHom h)⁻¹) conjL conjL
    (fun x => rfl) (1 : GPos) conjL.hasFDerivAt
  exact congrArg (fun f => f v) hhas.mfderiv

private noncomputable def rotLin : (ℝ × ℝ) →ₗ[ℝ] EG :=
  { toFun := fun p =>
      LinearMap.toContinuousLinearMap
        { toFun := fun v => ![p.1 * v 0 - p.2 * v 1, p.2 * v 0 + p.1 * v 1]
          map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
    map_add' := fun p q => by ext v i; fin_cases i <;> simp <;> ring
    map_smul' := fun c p => by ext v i; fin_cases i <;> simp <;> ring }

private noncomputable def rotCLM : (ℝ × ℝ) →L[ℝ] EG :=
  LinearMap.toContinuousLinearMap rotLin

private lemma rotCLM_apply (p : ℝ × ℝ) (v : Fin 2 → ℝ) :
    rotCLM p v = ![p.1 * v 0 - p.2 * v 1, p.2 * v 0 + p.1 * v 1] := rfl

private noncomputable def rotG (θ : ℝ) : GPos :=
  ⟨rotCLM (Real.cos θ, Real.sin θ),
   by
     have h00 : rotCLM (Real.cos θ, Real.sin θ) e0 0 = Real.cos θ := by
       rw [rotCLM_apply]; simp [e0]
     have h11 : rotCLM (Real.cos θ, Real.sin θ) e1 1 = Real.cos θ := by
       rw [rotCLM_apply]; simp [e1]
     have h01 : rotCLM (Real.cos θ, Real.sin θ) e0 1 = Real.sin θ := by
       rw [rotCLM_apply]; simp [e0]
     have h10 : rotCLM (Real.cos θ, Real.sin θ) e1 0 = -Real.sin θ := by
       rw [rotCLM_apply]; simp [e1]
     have h : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
       simpa [sq] using Real.cos_sq_add_sin_sq θ
     change 0 < rotCLM (Real.cos θ, Real.sin θ) e0 0 * rotCLM (Real.cos θ, Real.sin θ) e1 1 -
       rotCLM (Real.cos θ, Real.sin θ) e0 1 * rotCLM (Real.cos θ, Real.sin θ) e1 0
     rw [h00, h11, h01, h10]
     linarith⟩

private lemma continuous_rotG : Continuous rotG :=
  Continuous.subtype_mk (rotCLM.continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin)) _

private lemma rotG_add (θ₁ θ₂ : ℝ) : rotG (θ₁ + θ₂) = rotG θ₁ * rotG θ₂ := by
  apply Subtype.ext
  ext v i
  change (rotG (θ₁ + θ₂)).1 v i = (rotG θ₁).1 ((rotG θ₂).1 v) i
  fin_cases i <;> simp [rotG, rotCLM_apply, Real.cos_add, Real.sin_add] <;> ring

private lemma rotG_zero : rotG 0 = 1 := by
  apply Subtype.ext
  ext v i
  change (rotG 0).1 v i = v i
  fin_cases i <;> simp [rotG, rotCLM_apply]

private lemma rotG_add_int_mul_two_pi (θ : ℝ) (k : ℤ) : rotG (θ + k * (2 * Real.pi)) = rotG θ := by
  apply Subtype.ext
  ext v i
  fin_cases i <;> simp [rotG, rotCLM_apply, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma GPos_qr (A : GPos) : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ h : HPos, A = rotG θ * iotaHom h := by
  let u0 : ℝ := A.1 e0 0
  let u1 : ℝ := A.1 e0 1
  let r : ℝ := Real.sqrt (u0 ^ 2 + u1 ^ 2)
  have hu_ne : (u0, u1) ≠ (0, 0) := by
    intro h0
    have h00 : u0 = 0 := congrArg Prod.fst h0
    have h01 : u1 = 0 := congrArg Prod.snd h0
    have hd : detE A.1 = 0 := by simp [detE, u0, u1, h00, h01]
    exact A.2.ne' hd
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.mpr ?_
    refine lt_of_le_of_ne (by positivity) (fun h0 => hu_ne ?_)
    have h0' : u0 ^ 2 + u1 ^ 2 = 0 := h0.symm
    have hu0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    have hu1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    exact Prod.ext hu0 hu1
  let z : ℂ := ⟨u0, u1⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hu_ne
    exact Prod.ext (congrArg Complex.re hz0) (congrArg Complex.im hz0)
  have hz_norm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, r, sq]
  let θ₀ : ℝ := z.arg
  let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  let θ : ℝ := θ₀ - k * (2 * Real.pi)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ₀ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have h2 : θ₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hrot_eq : rotG (-θ) = rotG (-θ₀) := by
    have hshift : -θ = -θ₀ + k * (2 * Real.pi) := by dsimp [θ]; ring
    rw [hshift, rotG_add_int_mul_two_pi]
  have hcos : Real.cos θ₀ = u0 / r := by
    rw [← hz_norm]
    exact Complex.cos_arg hz_ne
  have hsin : Real.sin θ₀ = u1 / r := by
    rw [← hz_norm]
    exact Complex.sin_arg z
  let B : GPos := rotG (-θ) * A
  have hB00 : B.1 e0 0 = r := by
    dsimp [B]
    rw [hrot_eq]
    have hval : (rotG (-θ₀) * A).1 e0 0 = Real.cos (-θ₀) * u0 - Real.sin (-θ₀) * u1 := by
      change (rotG (-θ₀)).1 (A.1 e0) 0 = _
      simp [rotG, rotCLM, rotLin, u0, u1]
    rw [hval, Real.cos_neg, Real.sin_neg, hcos, hsin]
    have hr0 : r ≠ 0 := hr_pos.ne'
    field_simp [hr0]
    simp [r, Real.sq_sqrt (add_nonneg (sq_nonneg u0) (sq_nonneg u1))]
  have hB01 : B.1 e0 1 = 0 := by
    dsimp [B]
    rw [hrot_eq]
    have hval : (rotG (-θ₀) * A).1 e0 1 = Real.sin (-θ₀) * u0 + Real.cos (-θ₀) * u1 := by
      change (rotG (-θ₀)).1 (A.1 e0) 1 = _
      simp [rotG, rotCLM, rotLin, u0, u1]
    rw [hval, Real.sin_neg, Real.cos_neg, hcos, hsin]
    have hr0 : r ≠ 0 := hr_pos.ne'
    field_simp [hr0]
    ring
  let b : ℝ := B.1 e1 0
  let d : ℝ := B.1 e1 1
  have hd_pos : 0 < d := by
    have hdetB : detE B.1 = r * d := by
      simp [detE, hB00, hB01, d]
    have hB_pos : 0 < detE B.1 := B.2
    rw [hdetB] at hB_pos
    exact pos_of_mul_pos_right hB_pos hr_pos.le
  let h : HPos := ⟨(r, b, d), hr_pos, hd_pos⟩
  refine ⟨θ, hθ_mem, h, ?_⟩
  have hB_eq : B = iotaHom h := by
    apply Subtype.ext
    ext v i
    have hv : v = v 0 • e0 + v 1 • e1 := by
      ext j; fin_cases j <;> simp [e0, e1]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    fin_cases i
    · simp [iotaHom, upperLin, h, hB00, b]
      ring
    · simp [iotaHom, upperLin, h, hB01, d]
      ring
  have hmul : A = rotG θ * B := by
    calc A = rotG 0 * A := by rw [rotG_zero, one_mul]
      _ = rotG (θ + (-θ)) * A := by simp
      _ = (rotG θ * rotG (-θ)) * A := by rw [rotG_add]
      _ = rotG θ * B := mul_assoc _ _ _
  rw [hmul, hB_eq]

private lemma connectedSpace_GPos : ConnectedSpace GPos := by
  have : ContinuousMul GPos := continuousMul_of_contMDiffMul 𝓘(ℝ, EG) ∞
  let f : ℝ × HPos → GPos := fun p => rotG p.1 * iotaHom p.2
  have hf_cont : Continuous f :=
    (continuous_rotG.comp continuous_fst).mul
      ((iotaHom_contMDiff.continuous).comp continuous_snd)
  have hf_surj : Function.Surjective f := by
    intro A
    obtain ⟨θ, _, h, rfl⟩ := GPos_qr A
    exact ⟨(θ, h), rfl⟩
  have hconn : IsConnected (Set.univ : Set GPos) := by
    rw [← hf_surj.range_eq, ← Set.image_univ]
    exact isConnected_univ.image f hf_cont.continuousOn
  exact { isPreconnected_univ := hconn.isPreconnected
          toNonempty := ⟨1⟩ }

private lemma compactSpace_quotient : CompactSpace (GPos ⧸ iotaHom.range) := by
  let q : ℝ → GPos ⧸ iotaHom.range := fun θ => QuotientGroup.mk (rotG θ)
  have hq_cont : Continuous q :=
    QuotientGroup.continuous_mk.comp continuous_rotG
  have hsub : Set.univ ⊆ q '' Set.Icc 0 (2 * Real.pi) := by
    rintro ⟨A⟩ _
    obtain ⟨θ, hθ, h, rfl⟩ := GPos_qr A
    refine ⟨θ, hθ, ?_⟩
    dsimp [q]
    symm
    change QuotientGroup.mk (rotG θ * iotaHom h) = QuotientGroup.mk (rotG θ)
    rw [QuotientGroup.eq]
    refine ⟨h⁻¹, ?_⟩
    simp [mul_assoc]
  exact ⟨IsCompact.of_isClosed_subset (isCompact_Icc.image hq_cont) isClosed_univ hsub⟩

end OMA.M_mo_325759

open OMA.M_mo_325759 in
theorem OMA.solution : type_of% @OMA.S_mo_325759.main := by
  have : ConnectedSpace GPos := connectedSpace_GPos
  have : CompactSpace (GPos ⧸ iotaHom.range) := compactSpace_quotient
  refine ⟨EG, inferInstance, inferInstance, inferInstance,
    GPos, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    EH, inferInstance, inferInstance, inferInstance,
    HPos, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    iotaHom, iotaHom_contMDiff, iotaHom_inj, ?_, ?_, ?_⟩
  · intro u v huv
    have huv' : upperCLM u = upperCLM v := by
      rw [← mfderiv_iota_apply u, ← mfderiv_iota_apply v]
      exact huv
    have h0 := congrFun (congrArg (fun f : EG => f e0) huv') 0
    have h1 := congrFun (congrArg (fun f : EG => f e1) huv') 0
    have h2 := congrFun (congrArg (fun f : EG => f e1) huv') 1
    simp only [upperCLM, upperLinMap, e0, e1] at h0 h1 h2
    have h1' : (u : EH).1 = (v : EH).1 := by simpa [upperLin] using h0
    have h21' : (u : EH).2.1 = (v : EH).2.1 := by simpa [upperLin] using h1
    have h22' : (u : EH).2.2 = (v : EH).2.2 := by simpa [upperLin] using h2
    exact Prod.ext h1' (Prod.ext h21' h22')
  · intro K _
    exact isClosed_closure.isCompact
  · intro hcomp
    let S := OMA.S_mo_325759.lieSubmodule (EG := EG) (EH := EH) iotaHom
    let φELin : EG →ₗ[ℝ] ℝ :=
      { toFun := fun M => M e0 1
        map_add' := fun M N => rfl
        map_smul' := fun c M => rfl }
    let φE : EG →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φELin
    let φ : GroupLieAlgebra 𝓘(ℝ, EG) GPos →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun M => (show EG from M) e0 1
            map_add' := fun M N => rfl
            map_smul' := fun c M => rfl }
        cont := φE.continuous }
    have hS_le_ker : S ≤ LinearMap.ker φ.toLinearMap := by
      rintro _ ⟨v, rfl⟩
      change φ (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) iotaHom (1 : HPos) v) = 0
      rw [mfderiv_iota_apply v]
      simp [φ, upperCLM, upperLinMap, upperLin, e0]
    let φQ : (GroupLieAlgebra 𝓘(ℝ, EG) GPos ⧸ S) →L[ℝ] ℝ :=
      { toLinearMap := S.liftQ φ.toLinearMap hS_le_ker
        cont := continuous_quot_lift _ φ.continuous }
    let v0 : EG :=
      { toLinearMap :=
          { toFun := fun v => ![0, v 0]
            map_add' := fun u v => by ext i; fin_cases i <;> simp
            map_smul' := fun c v => by ext i; fin_cases i <;> simp }
        cont := by
          refine continuous_pi (fun i => ?_)
          fin_cases i <;> dsimp <;> fun_prop }
    let evalFun : ((GroupLieAlgebra 𝓘(ℝ, EG) GPos ⧸ S) →L[ℝ]
        (GroupLieAlgebra 𝓘(ℝ, EG) GPos ⧸ S))ˣ → ℝ :=
      fun u => φQ (u.val (Submodule.Quotient.mk v0))
    have heval_cont : Continuous evalFun :=
      φQ.continuous.comp ((continuous_eval_const (Submodule.Quotient.mk v0)).comp
        Units.continuous_val)
    have himg_comp : IsCompact (evalFun '' Set.range (OMA.S_mo_325759.adQuot iotaHom iotaHom_contMDiff)) :=
      hcomp.image heval_cont
    obtain ⟨M, hM⟩ := himg_comp.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt M
    let hnPos : HPos := ⟨(1, 0, (n : ℝ) + 1), one_pos, by positivity⟩
    have heval_val : evalFun (OMA.S_mo_325759.adQuot iotaHom iotaHom_contMDiff hnPos) =
        (n : ℝ) + 1 := by
      change φQ (Submodule.Quotient.mk (OMA.S_mo_325759.adLie (E := EG) (iotaHom hnPos) v0)) =
        (n : ℝ) + 1
      rw [mfderiv_conj_apply hnPos v0]
      change (((iotaHom hnPos).1 * v0 * ((iotaHom hnPos)⁻¹).1 : EG) e0 1) = (n : ℝ) + 1
      change (iotaHom hnPos).1 (v0 (((iotaHom hnPos)⁻¹).1 e0)) 1 = (n : ℝ) + 1
      have he0_eig : (iotaHom hnPos).1 e0 = e0 := by
        ext i
        fin_cases i <;> simp [iotaHom, upperLin, hnPos, e0]
      have hinv_e0 : ((iotaHom hnPos)⁻¹).1 e0 = e0 := by
        calc ((iotaHom hnPos)⁻¹).1 e0
            = ((iotaHom hnPos)⁻¹).1 ((iotaHom hnPos).1 e0) := by rw [he0_eig]
          _ = (((iotaHom hnPos)⁻¹ * iotaHom hnPos) : GPos).1 e0 := rfl
          _ = (1 : GPos).1 e0 := by rw [inv_mul_cancel]
          _ = e0 := rfl
      rw [hinv_e0]
      simp [iotaHom, upperLin, hnPos, v0, e0]
    have hle : (n : ℝ) + 1 ≤ M := by
      rw [← heval_val]
      exact hM ⟨OMA.S_mo_325759.adQuot iotaHom iotaHom_contMDiff hnPos, ⟨hnPos, rfl⟩, rfl⟩
    linarith

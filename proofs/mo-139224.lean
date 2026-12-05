import OMAStatements.S_mo_139224

/-!
Disproof of MathOverflow #139224 (`0 ∈ σ_ac(A) ↔ 0 ∈ σ_ac(BAB)`).

On `H := L²([-1, 1]) ⊕ ℂ²`, let `A` be multiplication by `x` on `L²([-1, 1])` together with
`diag(1/3, -1/3)` on `ℂ²`, and let `B` be multiplication by `b(x) ∈ [1, √2]` on `L²([-1, 1])`
(chosen so that `x * b(x)^2` rounds `x` to `{0} ∪ {±2^(-n) : n ∈ ℕ}`) together with
`[[2, 1], [1, 2]]` on `ℂ²` (so `B ≥ I > 0`, `A * B ≠ B * A`, and `B * A * B` on `ℂ²` is
`diag(1, -1)`). Then `0 ∈ σ_ac(A)` (witnessed by `1_{[-1, 1]} ⊕ 0`), whereas `B * A * B` has
purely atomic spectral measures supported on the closed countable set `{0} ∪ {±2^(-n)}`, so
`0 ∉ σ_ac(B * A * B)`.
-/

namespace MO139224Proof

open MeasureTheory CompactlySupported Filter Topology
open scoped InnerProductSpace CompactlySupported ENNReal

noncomputable section

abbrev ν₀ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)

abbrev H₀ : Type := Lp ℂ 2 ν₀

abbrev E₂ : Type := EuclideanSpace ℂ (Fin 2)

abbrev H : Type := WithLp 2 (H₀ × E₂)

private instance instNontrivial_H0 : Nontrivial H₀ := by
  have hν₀_Icc : ν₀ (Set.Icc (-1 : ℝ) 1) ≠ ∞ := by
    rw [Measure.restrict_apply_self]
    exact measure_Icc_lt_top.ne
  let f₁ : H₀ := indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1))
    hν₀_Icc (1 : ℂ)
  refine ⟨⟨f₁, 0, fun h => ?_⟩⟩
  have hinner : @inner ℂ H₀ _ f₁ f₁ = (ν₀.real (Set.Icc (-1 : ℝ) 1) : ℂ) := by
    simpa using L2.inner_indicatorConstLp_one_indicatorConstLp_one
      (𝕜 := ℂ) (μ := ν₀) measurableSet_Icc measurableSet_Icc hν₀_Icc hν₀_Icc
  rw [h, inner_zero_left] at hinner
  have hpos : (0 : ℝ) < ν₀.real (Set.Icc (-1 : ℝ) 1) := by
    rw [Measure.real, Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hinner.symm)

private instance instCFC_H0 : ContinuousFunctionalCalculus ℝ (H₀ →L[ℂ] H₀) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := H₀ →L[ℂ] H₀)

private instance instCFC_H : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := H →L[ℂ] H)

/-! ### Multiplication operators on `H₀ = L²([-1, 1])` -/

private lemma memLp_mul_of_bound (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ)
    (hM : ∀ x, |m x| ≤ M) (f : H₀) :
    MemLp (fun x : ℝ => (m x : ℂ) * f x) 2 ν₀ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (m x : ℂ) * f x) ν₀ :=
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).of_le_mul (c := M) hmeas (Eventually.of_forall fun x => ?_)
  calc ‖(m x : ℂ) * f x‖
      = |m x| * ‖f x‖ := by simp [Complex.norm_real]
    _ ≤ M * ‖f x‖ := mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private lemma norm_mul_le (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |m x| ≤ M) (f : H₀) :
    ‖(memLp_mul_of_bound m hm M hM f).toLp (fun x => (m x : ℂ) * f x)‖ ≤ M * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hM0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
  calc eLpNorm (fun x => (m x : ℂ) * f x) 2 ν₀
      ≤ eLpNorm (fun x => M * ‖f x‖) 2 ν₀ := by
        refine eLpNorm_mono_ae (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    _ = ENNReal.ofReal M * eLpNorm f 2 ν₀ := by
        have h1 : (fun x : ℝ => M * ‖f x‖) = M • fun x => ‖f x‖ := rfl
        rw [h1, eLpNorm_const_smul, Real.enorm_of_nonneg hM0, eLpNorm_norm]

private def mulOp (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |m x| ≤ M) : H₀ →L[ℂ] H₀ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bound m hm M hM f).toLp (fun x => (m x : ℂ) * f x)
      map_add' := fun f g => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bound m hm M hM (f + g)),
          Lp.coeFn_add ((memLp_mul_of_bound m hm M hM f).toLp _)
            ((memLp_mul_of_bound m hm M hM g).toLp _),
          MemLp.coeFn_toLp (memLp_mul_of_bound m hm M hM f),
          MemLp.coeFn_toLp (memLp_mul_of_bound m hm M hM g),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4, h5]
        ring
      map_smul' := fun c f => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bound m hm M hM (c • f)),
          Lp.coeFn_smul c ((memLp_mul_of_bound m hm M hM f).toLp _),
          MemLp.coeFn_toLp (memLp_mul_of_bound m hm M hM f),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]
        ring }
    M (norm_mul_le m hm M hM0 hM)

private lemma mulOp_coeFn (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |m x| ≤ M) (f : H₀) :
    (mulOp m hm M hM0 hM f : ℝ → ℂ) =ᵐ[ν₀] fun x => (m x : ℂ) * f x :=
  MemLp.coeFn_toLp (memLp_mul_of_bound m hm M hM f)

private lemma mulOp_norm_le (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |m x| ≤ M) :
    ‖mulOp m hm M hM0 hM‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM0 _

private lemma isSelfAdjoint_mulOp (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |m x| ≤ M) :
    IsSelfAdjoint (mulOp m hm M hM0 hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coeFn m hm M hM0 hM f, mulOp_coeFn m hm M hM0 hM g] with x hf hg
  change @inner ℂ ℂ _ ((mulOp m hm M hM0 hM f) x) (g x) =
    @inner ℂ ℂ _ (f x) ((mulOp m hm M hM0 hM g) x)
  rw [hf, hg]
  simp only [inner, RCLike.star_def, Complex.conj_ofReal, star_mul']
  ring

private lemma mulOp_congr {m₁ m₂ : ℝ → ℝ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (M₁ M₂ : ℝ) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ x, |m₁ x| ≤ M₁) (hM₂ : ∀ x, |m₂ x| ≤ M₂) (h : ∀ x, m₁ x = m₂ x) :
    mulOp m₁ hm₁ M₁ hM₁0 hM₁ = mulOp m₂ hm₂ M₂ hM₂0 hM₂ := by
  ext1 f; ext1
  filter_upwards [mulOp_coeFn m₁ hm₁ M₁ hM₁0 hM₁ f,
    mulOp_coeFn m₂ hm₂ M₂ hM₂0 hM₂ f] with x h1 h2
  rw [h1, h2, h x]

private lemma mulOp_zero (M : ℝ) (hM0 : 0 ≤ M) :
    mulOp (fun _ => 0) measurable_const M hM0 (fun _ => by simp [hM0]) = 0 := by
  ext1 f; ext1
  filter_upwards [mulOp_coeFn (fun _ => 0) measurable_const M hM0
    (fun _ => by simp [hM0]) f, Lp.coeFn_zero ℂ 2 ν₀] with x hx hz
  simp only [zero_apply] at hz ⊢
  rw [hx, hz]
  simp

private lemma mulOp_mul (m₁ m₂ : ℝ → ℝ) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (M₁ M₂ : ℝ) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ x, |m₁ x| ≤ M₁) (hM₂ : ∀ x, |m₂ x| ≤ M₂) :
    mulOp m₁ hm₁ M₁ hM₁0 hM₁ * mulOp m₂ hm₂ M₂ hM₂0 hM₂ =
      mulOp (fun x => m₁ x * m₂ x) (hm₁.mul hm₂) (M₁ * M₂) (mul_nonneg hM₁0 hM₂0)
        (fun x => by rw [abs_mul]; exact mul_le_mul (hM₁ x) (hM₂ x) (abs_nonneg _) hM₁0) := by
  ext1 f; ext1
  filter_upwards [mulOp_coeFn m₁ hm₁ M₁ hM₁0 hM₁ (mulOp m₂ hm₂ M₂ hM₂0 hM₂ f),
    mulOp_coeFn m₂ hm₂ M₂ hM₂0 hM₂ f,
    mulOp_coeFn (fun x => m₁ x * m₂ x) (hm₁.mul hm₂) (M₁ * M₂) (mul_nonneg hM₁0 hM₂0)
      (fun x => by rw [abs_mul]; exact mul_le_mul (hM₁ x) (hM₂ x) (abs_nonneg _) hM₁0) f]
    with x h1 h2 h3
  change (mulOp m₁ hm₁ M₁ hM₁0 hM₁ (mulOp m₂ hm₂ M₂ hM₂0 hM₂ f)) x = _
  rw [h1, h2, h3]
  push_cast
  ring

private lemma cfc_mulOp (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |m x| ≤ M) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (Mφ : ℝ) (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ x, |φ (m x)| ≤ Mφ) :
    cfc φ (mulOp m hm M hM0 hM) =
      mulOp (fun x => φ (m x)) (hφ.measurable.comp hm) Mφ hMφ0 hMφ := by
  let T := mulOp m hm M hM0 hM
  have hT : IsSelfAdjoint T := isSelfAdjoint_mulOp m hm M hM0 hM
  let s : Set ℝ := Set.Icc (-M) M
  have hs_sub : spectrum ℝ T ⊆ s := by
    intro r hr
    have hle : ‖r‖ ≤ ‖T‖ := spectrum.norm_le_norm_of_mem hr
    have hleM : |r| ≤ M := hle.trans (mulOp_norm_le m hm M hM0 hM)
    exact abs_le.mp hleM
  let Φ₁ : C(s, ℝ) →⋆ₐ[ℝ] (H₀ →L[ℂ] H₀) :=
    (cfcHom hT).comp (ContinuousMap.compStarAlgHom' ℝ ℝ
      ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩)
  have hΦ₁_cont : Continuous Φ₁ :=
    (cfcHom_continuous hT).comp (ContinuousMap.continuous_precomp _)
  let mkOp : C(s, ℝ) → (H₀ →L[ℂ] H₀) := fun ψ =>
    mulOp (fun x => ψ ⟨m x, abs_le.mp (hM x)⟩)
      (ψ.continuous.measurable.comp (Measurable.subtype_mk hm))
      ‖ψ‖ (norm_nonneg _)
      (fun x => ψ.norm_coe_le_norm ⟨m x, abs_le.mp (hM x)⟩)
  let Φ₂ : C(s, ℝ) →⋆ₐ[ℝ] (H₀ →L[ℂ] H₀) :=
    { toFun := mkOp
      map_one' := by
        ext1 f; ext1
        dsimp only [mkOp]
        filter_upwards [mulOp_coeFn (fun x => (1 : C(s, ℝ)) ⟨m x, abs_le.mp (hM x)⟩)
          ((1 : C(s, ℝ)).continuous.measurable.comp (Measurable.subtype_mk hm))
          ‖(1 : C(s, ℝ))‖ (norm_nonneg _)
          (fun x => (1 : C(s, ℝ)).norm_coe_le_norm ⟨m x, abs_le.mp (hM x)⟩) f] with x hx
        simpa using hx
      map_mul' := fun ψ₁ ψ₂ => by
        ext1 f; ext1
        filter_upwards [mulOp_coeFn _ _ _ _ _ f,
          mulOp_coeFn _ _ _ _ _ (mkOp ψ₂ f),
          mulOp_coeFn _ _ _ _ _ f] with x h1 h2 h3
        change (mkOp (ψ₁ * ψ₂) f) x = (mkOp ψ₁ (mkOp ψ₂ f)) x
        rw [h1, h2, h3]
        simp [mul_assoc]
      map_zero' := by
        ext1 f; ext1
        filter_upwards [mulOp_coeFn _ _ _ _ _ f, Lp.coeFn_zero ℂ 2 ν₀] with x hx hz
        change (mkOp 0 f) x = (0 : H₀) x
        rw [hx, hz]
        simp
      map_add' := fun ψ₁ ψ₂ => by
        ext1 f; ext1
        filter_upwards [mulOp_coeFn _ _ _ _ _ f,
          mulOp_coeFn _ _ _ _ _ f,
          mulOp_coeFn _ _ _ _ _ f,
          Lp.coeFn_add (mkOp ψ₁ f) (mkOp ψ₂ f)] with x h1 h2 h3 h4
        change (mkOp (ψ₁ + ψ₂) f) x = (mkOp ψ₁ f + mkOp ψ₂ f) x
        rw [h1, h4, Pi.add_apply, h2, h3]
        simp [add_mul]
      commutes' := fun r => by
        ext1 f; ext1
        filter_upwards [mulOp_coeFn _ _ _ _ _ f, Lp.coeFn_smul r f] with x hx hsmul
        change (mkOp (algebraMap ℝ C(s, ℝ) r) f) x = ((algebraMap ℝ (H₀ →L[ℂ] H₀) r) f) x
        rw [hx]
        simp only [Algebra.algebraMap_eq_smul_one, ContinuousMap.coe_smul, ContinuousMap.coe_one,
          Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, smul_apply, one_apply_eq_self]
        rw [hsmul]
        simp [Complex.real_smul]
      map_star' := fun ψ => by
        have hsa := isSelfAdjoint_mulOp (fun x => ψ ⟨m x, abs_le.mp (hM x)⟩)
          (ψ.continuous.measurable.comp (Measurable.subtype_mk hm))
          ‖ψ‖ (norm_nonneg _)
          (fun x => ψ.norm_coe_le_norm ⟨m x, abs_le.mp (hM x)⟩)
        rw [hsa.star_eq]
        rfl }
  have hΦ₂_cont : Continuous Φ₂ := by
    refine AddMonoidHomClass.continuous_of_bound Φ₂ 1 fun ψ => ?_
    rw [one_mul]
    exact mulOp_norm_le (fun x => ψ ⟨m x, abs_le.mp (hM x)⟩)
      (ψ.continuous.measurable.comp (Measurable.subtype_mk hm))
      ‖ψ‖ (norm_nonneg _)
      (fun x => ψ.norm_coe_le_norm ⟨m x, abs_le.mp (hM x)⟩)
  have hmapX : Φ₁ (.restrict s (.id ℝ)) = Φ₂ (.restrict s (.id ℝ)) := by
    have h1 : Φ₁ (.restrict s (.id ℝ)) = T := by
      change cfcHom hT (ContinuousMap.compStarAlgHom' ℝ ℝ
        ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩ (.restrict s (.id ℝ))) = T
      have hres : ContinuousMap.compStarAlgHom' ℝ ℝ
          ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩ (.restrict s (.id ℝ)) =
          .restrict (spectrum ℝ T) (.id ℝ) := by
        ext ⟨r, hr⟩; rfl
      rw [hres, cfcHom_id hT]
    have h2 : Φ₂ (.restrict s (.id ℝ)) = T := by
      change mkOp (.restrict s (.id ℝ)) = mulOp m hm M hM0 hM
      exact mulOp_congr _ hm _ M _ hM0 _ hM fun _ => rfl
    rw [h1, h2]
  have hEq : Φ₁ = Φ₂ := ContinuousMap.starAlgHom_ext_map_X hΦ₁_cont hΦ₂_cont <| by
    convert! hmapX using 1 <;> exact congr_arg _ (by ext; simp)
  let ψφ : C(s, ℝ) := ContinuousMap.restrict s ⟨φ, hφ⟩
  have hcfc_eq : cfc φ T = Φ₁ ψφ := by
    rw [cfc_apply φ T hT hφ.continuousOn]
    rfl
  rw [hcfc_eq, hEq]
  change mkOp ψφ = _
  exact mulOp_congr _ _ _ _ _ _ _ _ fun _ => rfl

/-! ### Direct sum operators on `H = WithLp 2 (H₀ × E₂)` and 2×2 operators on `E₂` -/

private def diagOp (T₁ : H₀ →L[ℂ] H₀) (T₂ : E₂ →L[ℂ] E₂) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (T₁ (WithLp.ofLp x).1, T₂ (WithLp.ofLp x).2)
      map_add' := fun x y => by
        rw [WithLp.ofLp_add, ← WithLp.toLp_add]
        exact congrArg (WithLp.toLp 2)
          (Prod.ext (map_add T₁ (WithLp.ofLp x).1 (WithLp.ofLp y).1)
            (map_add T₂ (WithLp.ofLp x).2 (WithLp.ofLp y).2))
      map_smul' := fun c x => by
        rw [RingHom.id_apply, WithLp.ofLp_smul, ← WithLp.toLp_smul]
        exact congrArg (WithLp.toLp 2)
          (Prod.ext (map_smul T₁ c (WithLp.ofLp x).1)
            (map_smul T₂ c (WithLp.ofLp x).2)) }
    (max ‖T₁‖ ‖T₂‖)
    (fun x => by
      rw [← sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _))]
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      calc ‖T₁ (WithLp.ofLp x).1‖ ^ 2 + ‖T₂ (WithLp.ofLp x).2‖ ^ 2
          ≤ (‖T₁‖ * ‖(WithLp.ofLp x).1‖) ^ 2 + (‖T₂‖ * ‖(WithLp.ofLp x).2‖) ^ 2 := by
            gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (max ‖T₁‖ ‖T₂‖ * ‖(WithLp.ofLp x).1‖) ^ 2 +
              (max ‖T₁‖ ‖T₂‖ * ‖(WithLp.ofLp x).2‖) ^ 2 := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (max ‖T₁‖ ‖T₂‖) ^ 2 * (‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2) := by
            ring)

private lemma diagOp_norm_le (T₁ : H₀ →L[ℂ] H₀) (T₂ : E₂ →L[ℂ] E₂) :
    ‖diagOp T₁ T₂‖ ≤ max ‖T₁‖ ‖T₂‖ :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left (norm_nonneg _)) _

private lemma isSelfAdjoint_diagOp {T₁ : H₀ →L[ℂ] H₀} {T₂ : E₂ →L[ℂ] E₂}
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) :
    IsSelfAdjoint (diagOp T₁ T₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at h₁ h₂ ⊢
  intro x y
  simp only [WithLp.prod_inner_apply]
  change @inner ℂ H₀ _ (T₁ (WithLp.ofLp x).1) (WithLp.ofLp y).1 +
      @inner ℂ E₂ _ (T₂ (WithLp.ofLp x).2) (WithLp.ofLp y).2 =
    @inner ℂ H₀ _ (WithLp.ofLp x).1 (T₁ (WithLp.ofLp y).1) +
      @inner ℂ E₂ _ (WithLp.ofLp x).2 (T₂ (WithLp.ofLp y).2)
  exact congrArg₂ (· + ·) (h₁ (WithLp.ofLp x).1 (WithLp.ofLp y).1)
    (h₂ (WithLp.ofLp x).2 (WithLp.ofLp y).2)

private lemma diagOp_mul (T₁ S₁ : H₀ →L[ℂ] H₀) (T₂ S₂ : E₂ →L[ℂ] E₂) :
    diagOp T₁ T₂ * diagOp S₁ S₂ = diagOp (T₁ * S₁) (T₂ * S₂) := by
  ext x
  rfl

private lemma cfc_diagOp {T₁ : H₀ →L[ℂ] H₀} {T₂ : E₂ →L[ℂ] E₂}
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    cfc φ (diagOp T₁ T₂) = diagOp (cfc φ T₁) (cfc φ T₂) := by
  let T := diagOp T₁ T₂
  have hT : IsSelfAdjoint T := isSelfAdjoint_diagOp h₁ h₂
  let M : ℝ := max ‖T₁‖ ‖T₂‖
  let s : Set ℝ := Set.Icc (-M) M
  have hs_sub : spectrum ℝ T ⊆ s := by
    intro r hr
    exact abs_le.mp ((spectrum.norm_le_norm_of_mem hr).trans (diagOp_norm_le T₁ T₂))
  have hs_sub₁ : spectrum ℝ T₁ ⊆ s := by
    intro r hr
    exact abs_le.mp ((spectrum.norm_le_norm_of_mem hr).trans (le_max_left _ _))
  have hs_sub₂ : spectrum ℝ T₂ ⊆ s := by
    intro r hr
    exact abs_le.mp ((spectrum.norm_le_norm_of_mem hr).trans (le_max_right _ _))
  let Φ₁ : C(s, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
    (cfcHom hT).comp (ContinuousMap.compStarAlgHom' ℝ ℝ
      ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩)
  let cfc₁ : C(s, ℝ) →⋆ₐ[ℝ] (H₀ →L[ℂ] H₀) :=
    (cfcHom h₁).comp (ContinuousMap.compStarAlgHom' ℝ ℝ
      ⟨Set.inclusion hs_sub₁, continuous_inclusion hs_sub₁⟩)
  let cfc₂ : C(s, ℝ) →⋆ₐ[ℝ] (E₂ →L[ℂ] E₂) :=
    (cfcHom h₂).comp (ContinuousMap.compStarAlgHom' ℝ ℝ
      ⟨Set.inclusion hs_sub₂, continuous_inclusion hs_sub₂⟩)
  have hΦ₁_cont : Continuous Φ₁ :=
    (cfcHom_continuous hT).comp (ContinuousMap.continuous_precomp _)
  have hcfc₁_cont : Continuous cfc₁ :=
    (cfcHom_continuous h₁).comp (ContinuousMap.continuous_precomp _)
  have hcfc₂_cont : Continuous cfc₂ :=
    (cfcHom_continuous h₂).comp (ContinuousMap.continuous_precomp _)
  let Φ₂ : C(s, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
    { toFun := fun ψ => diagOp (cfc₁ ψ) (cfc₂ ψ)
      map_one' := by
        simp only [map_one]
        ext x
        apply WithLp.ofLp_injective
        rfl
      map_mul' := fun ψ₁ ψ₂ => by
        simp only [map_mul, diagOp_mul]
      map_zero' := by
        simp only [map_zero]
        ext x
        apply WithLp.ofLp_injective
        rfl
      map_add' := fun ψ₁ ψ₂ => by
        simp only [map_add]
        ext x
        apply WithLp.ofLp_injective
        rfl
      commutes' := fun r => by
        rw [AlgHomClass.commutes cfc₁ r, AlgHomClass.commutes cfc₂ r]
        ext x
        apply (WithLp.equiv 2 (H₀ × E₂)).injective
        simp [diagOp, Algebra.algebraMap_eq_smul_one]
        rfl
      map_star' := fun ψ => by
        have hsa₁ : IsSelfAdjoint (cfc₁ ψ) := by
          rw [IsSelfAdjoint, ← map_star, star_trivial]
        have hsa₂ : IsSelfAdjoint (cfc₂ ψ) := by
          rw [IsSelfAdjoint, ← map_star, star_trivial]
        have hsa : IsSelfAdjoint (diagOp (cfc₁ ψ) (cfc₂ ψ)) :=
          isSelfAdjoint_diagOp hsa₁ hsa₂
        rw [star_trivial, hsa.star_eq] }
  let diagL : ((H₀ →L[ℂ] H₀) × (E₂ →L[ℂ] E₂)) →+ (H →L[ℂ] H) :=
    { toFun := fun p => diagOp p.1 p.2
      map_zero' := by
        ext x
        apply WithLp.ofLp_injective
        rfl
      map_add' := fun p q => by
        ext x
        apply WithLp.ofLp_injective
        rfl }
  have hdiag_cont : Continuous diagL := by
    refine AddMonoidHomClass.continuous_of_bound diagL 1 fun p => ?_
    rw [one_mul]
    exact diagOp_norm_le p.1 p.2
  have hΦ₂_cont : Continuous Φ₂ := hdiag_cont.comp (hcfc₁_cont.prodMk hcfc₂_cont)
  have hmapX : Φ₁ (.restrict s (.id ℝ)) = Φ₂ (.restrict s (.id ℝ)) := by
    have h1 : Φ₁ (.restrict s (.id ℝ)) = T := by
      change cfcHom hT (ContinuousMap.compStarAlgHom' ℝ ℝ
        ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩ (.restrict s (.id ℝ))) = T
      have hres : ContinuousMap.compStarAlgHom' ℝ ℝ
          ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩ (.restrict s (.id ℝ)) =
          .restrict (spectrum ℝ T) (.id ℝ) := by
        ext ⟨r, hr⟩; rfl
      rw [hres, cfcHom_id hT]
    have h2 : cfc₁ (.restrict s (.id ℝ)) = T₁ := by
      change cfcHom h₁ (ContinuousMap.compStarAlgHom' ℝ ℝ
        ⟨Set.inclusion hs_sub₁, continuous_inclusion hs_sub₁⟩ (.restrict s (.id ℝ))) = T₁
      have hres : ContinuousMap.compStarAlgHom' ℝ ℝ
          ⟨Set.inclusion hs_sub₁, continuous_inclusion hs_sub₁⟩ (.restrict s (.id ℝ)) =
          .restrict (spectrum ℝ T₁) (.id ℝ) := by
        ext ⟨r, hr⟩; rfl
      rw [hres, cfcHom_id h₁]
    have h3 : cfc₂ (.restrict s (.id ℝ)) = T₂ := by
      change cfcHom h₂ (ContinuousMap.compStarAlgHom' ℝ ℝ
        ⟨Set.inclusion hs_sub₂, continuous_inclusion hs_sub₂⟩ (.restrict s (.id ℝ))) = T₂
      have hres : ContinuousMap.compStarAlgHom' ℝ ℝ
          ⟨Set.inclusion hs_sub₂, continuous_inclusion hs_sub₂⟩ (.restrict s (.id ℝ)) =
          .restrict (spectrum ℝ T₂) (.id ℝ) := by
        ext ⟨r, hr⟩; rfl
      rw [hres, cfcHom_id h₂]
    change Φ₁ (.restrict s (.id ℝ)) = diagOp (cfc₁ (.restrict s (.id ℝ))) (cfc₂ (.restrict s (.id ℝ)))
    rw [h1, h2, h3]
  have hEq : Φ₁ = Φ₂ := ContinuousMap.starAlgHom_ext_map_X hΦ₁_cont hΦ₂_cont <| by
    convert! hmapX using 1 <;> exact congr_arg _ (by ext; simp)
  let ψφ : C(s, ℝ) := ContinuousMap.restrict s ⟨φ, hφ⟩
  have hcfcT : cfc φ T = Φ₁ ψφ := by rw [cfc_apply φ T hT hφ.continuousOn]; rfl
  have hcfc1 : cfc φ T₁ = cfc₁ ψφ := by rw [cfc_apply φ T₁ h₁ hφ.continuousOn]; rfl
  have hcfc2 : cfc φ T₂ = cfc₂ ψφ := by rw [cfc_apply φ T₂ h₂ hφ.continuousOn]; rfl
  rw [hcfcT, hEq]
  change diagOp (cfc₁ ψφ) (cfc₂ ψφ) = diagOp (cfc φ T₁) (cfc φ T₂)
  rw [← hcfc1, ← hcfc2]

/-! ### The 2×2 block `A₂`, `B₂` on `E₂` -/

private def diag2 (a b : ℝ) : E₂ →L[ℂ] E₂ :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 =>
        if i = 0 then (a : ℂ) * (WithLp.ofLp v) 0 else (b : ℂ) * (WithLp.ofLp v) 1
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp <;> ring }
    (max |a| |b|)
    (fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (le_max_of_le_left (abs_nonneg _)) (norm_nonneg _))]
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte,
        one_ne_zero, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc (|a| * ‖(WithLp.ofLp v) 0‖) ^ 2 + (|b| * ‖(WithLp.ofLp v) 1‖) ^ 2
          ≤ (max |a| |b| * ‖(WithLp.ofLp v) 0‖) ^ 2 +
              (max |a| |b| * ‖(WithLp.ofLp v) 1‖) ^ 2 := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (max |a| |b|) ^ 2 * (‖(WithLp.ofLp v) 0‖ ^ 2 + ‖(WithLp.ofLp v) 1‖ ^ 2) := by
            ring)

private lemma diag2_norm_le (a b : ℝ) : ‖diag2 a b‖ ≤ max |a| |b| :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left (abs_nonneg _)) _

private lemma isSelfAdjoint_diag2 (a b : ℝ) : IsSelfAdjoint (diag2 a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, diag2]
  ring

private lemma cfc_diag2 (a b : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    cfc φ (diag2 a b) = diag2 (φ a) (φ b) := by
  let T := diag2 a b
  have hT : IsSelfAdjoint T := isSelfAdjoint_diag2 a b
  let M : ℝ := max |a| |b|
  let s : Set ℝ := Set.Icc (-M) M
  have hs_sub : spectrum ℝ T ⊆ s := by
    intro r hr
    exact abs_le.mp ((spectrum.norm_le_norm_of_mem hr).trans (diag2_norm_le a b))
  have ha_mem : a ∈ s := abs_le.mp (le_max_left _ _)
  have hb_mem : b ∈ s := abs_le.mp (le_max_right _ _)
  let Φ₁ : C(s, ℝ) →⋆ₐ[ℝ] (E₂ →L[ℂ] E₂) :=
    (cfcHom hT).comp (ContinuousMap.compStarAlgHom' ℝ ℝ
      ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩)
  have hΦ₁_cont : Continuous Φ₁ :=
    (cfcHom_continuous hT).comp (ContinuousMap.continuous_precomp _)
  let Φ₂ : C(s, ℝ) →⋆ₐ[ℝ] (E₂ →L[ℂ] E₂) :=
    { toFun := fun ψ => diag2 (ψ ⟨a, ha_mem⟩) (ψ ⟨b, hb_mem⟩)
      map_one' := by ext v i; fin_cases i <;> simp [diag2]
      map_mul' := fun ψ₁ ψ₂ => by
        ext v i
        fin_cases i <;> simp [diag2, mul_assoc]
      map_zero' := by ext v i; fin_cases i <;> simp [diag2]
      map_add' := fun ψ₁ ψ₂ => by
        ext v i
        fin_cases i <;> simp [diag2, add_mul]
      commutes' := fun r => by
        ext v i
        fin_cases i <;> simp [diag2, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
      map_star' := fun ψ => by
        rw [star_trivial, (isSelfAdjoint_diag2 _ _).star_eq] }
  have hΦ₂_cont : Continuous Φ₂ := by
    refine AddMonoidHomClass.continuous_of_bound Φ₂ 1 fun ψ => ?_
    rw [one_mul]
    refine (diag2_norm_le _ _).trans (max_le ?_ ?_)
    · exact ψ.norm_coe_le_norm ⟨a, ha_mem⟩
    · exact ψ.norm_coe_le_norm ⟨b, hb_mem⟩
  have hmapX : Φ₁ (.restrict s (.id ℝ)) = Φ₂ (.restrict s (.id ℝ)) := by
    have h1 : Φ₁ (.restrict s (.id ℝ)) = T := by
      change cfcHom hT (ContinuousMap.compStarAlgHom' ℝ ℝ
        ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩ (.restrict s (.id ℝ))) = T
      have hres : ContinuousMap.compStarAlgHom' ℝ ℝ
          ⟨Set.inclusion hs_sub, continuous_inclusion hs_sub⟩ (.restrict s (.id ℝ)) =
          .restrict (spectrum ℝ T) (.id ℝ) := by
        ext ⟨r, hr⟩; rfl
      rw [hres, cfcHom_id hT]
    have h2 : Φ₂ (.restrict s (.id ℝ)) = T := rfl
    rw [h1, h2]
  have hEq : Φ₁ = Φ₂ := ContinuousMap.starAlgHom_ext_map_X hΦ₁_cont hΦ₂_cont <| by
    convert! hmapX using 1 <;> exact congr_arg _ (by ext; simp)
  let ψφ : C(s, ℝ) := ContinuousMap.restrict s ⟨φ, hφ⟩
  have hcfc_eq : cfc φ T = Φ₁ ψφ := by rw [cfc_apply φ T hT hφ.continuousOn]; rfl
  rw [hcfc_eq, hEq]
  rfl

private def A₂ : E₂ →L[ℂ] E₂ := diag2 (1 / 3 : ℝ) (-1 / 3 : ℝ)

private def B₂ : E₂ →L[ℂ] E₂ :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 =>
        if i = 0 then 2 * v 0 + v 1 else v 0 + 2 * v 1
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp <;> ring }
    3
    (fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte]
      have h0 : ‖2 * (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1‖ ^ 2 ≤
          (2 * ‖(WithLp.ofLp v) 0‖ + ‖(WithLp.ofLp v) 1‖) ^ 2 := by
        gcongr
        calc ‖2 * (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1‖
            ≤ ‖2 * (WithLp.ofLp v) 0‖ + ‖(WithLp.ofLp v) 1‖ := norm_add_le _ _
          _ = 2 * ‖(WithLp.ofLp v) 0‖ + ‖(WithLp.ofLp v) 1‖ := by simp
      have h1 : ‖(WithLp.ofLp v) 0 + 2 * (WithLp.ofLp v) 1‖ ^ 2 ≤
          (‖(WithLp.ofLp v) 0‖ + 2 * ‖(WithLp.ofLp v) 1‖) ^ 2 := by
        gcongr
        calc ‖(WithLp.ofLp v) 0 + 2 * (WithLp.ofLp v) 1‖
            ≤ ‖(WithLp.ofLp v) 0‖ + ‖2 * (WithLp.ofLp v) 1‖ := norm_add_le _ _
          _ = ‖(WithLp.ofLp v) 0‖ + 2 * ‖(WithLp.ofLp v) 1‖ := by simp
      change ‖2 * (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1‖ ^ 2 +
          ‖(WithLp.ofLp v) 0 + 2 * (WithLp.ofLp v) 1‖ ^ 2 ≤
          3 ^ 2 * (‖(WithLp.ofLp v) 0‖ ^ 2 + ‖(WithLp.ofLp v) 1‖ ^ 2)
      nlinarith [sq_nonneg (‖(WithLp.ofLp v) 0‖ - ‖(WithLp.ofLp v) 1‖)])

private lemma isSelfAdjoint_B₂ : IsSelfAdjoint B₂ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, B₂, map_ofNat]
  ring

private lemma B₂_pos (v : E₂) : 1 * ‖v‖ ^ 2 ≤ (@inner ℂ E₂ _ v (B₂ v)).re := by
  rw [one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [B₂, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    Fin.isValue, ↓reduceIte, one_ne_zero, Pi.star_apply, RCLike.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  norm_num
  have h0 : ‖v 0‖ ^ 2 = (v 0).re ^ 2 + (v 0).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : ‖v 1‖ ^ 2 = (v 1).re ^ 2 + (v 1).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h0, h1]
  nlinarith [sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im)]

private lemma B₂_mul_A₂_mul_B₂ : B₂ * A₂ * B₂ = diag2 1 (-1) := by
  ext v i
  fin_cases i
  · simp [B₂, A₂, diag2, ContinuousLinearMap.mul_def]; ring
  · simp [B₂, A₂, diag2, ContinuousLinearMap.mul_def]; ring

/-! ### Explicit functions `aFun`, `bFun`, `gFun` and the closed countable target `S` -/

private def aFun (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma measurable_aFun : Measurable aFun :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma aFun_abs_le (x : ℝ) : |aFun x| ≤ 1 := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma aFun_eq_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : aFun x = x := by
  simp only [aFun, min_eq_right hx.2, max_eq_right hx.1]

private def bPos (r : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (Int.ceil (Real.logb 2 r)) / r)

private def bFun (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then bPos x
  else if -1 ≤ x ∧ x < 0 then bPos (-x)
  else 1

private lemma measurable_bPos : Measurable bPos := by
  refine Measurable.sqrt (Measurable.div ?_ measurable_id)
  have hlog : Measurable (fun r : ℝ => Real.logb 2 r) :=
    (Real.measurable_log).div_const _
  have hceil : Measurable (fun r : ℝ => Int.ceil (Real.logb 2 r)) :=
    Int.measurable_ceil.comp hlog
  exact (measurable_of_countable (fun k : ℤ => (2 : ℝ) ^ k)).comp hceil

private lemma measurable_bFun : Measurable bFun := by
  have h1 : MeasurableSet {x : ℝ | 0 < x ∧ x ≤ 1} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  have h2 : MeasurableSet {x : ℝ | -1 ≤ x ∧ x < 0} :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  exact Measurable.ite h1 measurable_bPos
    (Measurable.ite h2 (measurable_bPos.comp measurable_neg) measurable_const)

private lemma bPos_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 ≤ bPos r ∧ bPos r ≤ Real.sqrt 2 ∧ Int.ceil (Real.logb 2 r) ≤ 0 ∧
      r * (bPos r) ^ 2 = (2 : ℝ) ^ (Int.ceil (Real.logb 2 r)) := by
  set k : ℤ := Int.ceil (Real.logb 2 r)
  have hlog_le : Real.logb 2 r ≤ k := Int.le_ceil _
  have hlt_log : (k : ℝ) - 1 < Real.logb 2 r := by linarith [Int.ceil_lt_add_one (Real.logb 2 r)]
  have hk_nonpos : k ≤ 0 := by
    rw [Int.ceil_le]
    have : Real.logb 2 r ≤ 0 := Real.logb_nonpos (by norm_num) hr0.le hr1
    simpa using this
  have hr_le : r ≤ (2 : ℝ) ^ k := by
    rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hr0]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le).trans_eq (Real.rpow_intCast 2 k)
  have hlt_r : (2 : ℝ) ^ (k - 1) < r := by
    rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hr0]
    calc (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) := (Real.rpow_intCast 2 (k - 1)).symm
      _ = (2 : ℝ) ^ ((k : ℝ) - 1) := by push_cast; rfl
      _ < (2 : ℝ) ^ Real.logb 2 r := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_log
  have hratio_ge : 1 ≤ (2 : ℝ) ^ k / r := (one_le_div hr0).mpr hr_le
  have hratio_le : (2 : ℝ) ^ k / r ≤ 2 := by
    rw [div_le_iff₀ hr0]
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have hk1 : k = 1 + (k - 1) := by ring
      conv_lhs => rw [hk1, zpow_add₀ (by norm_num), zpow_one]
    rw [h2k]
    linarith
  have hratio_nonneg : 0 ≤ (2 : ℝ) ^ k / r := le_trans zero_le_one hratio_ge
  have hb1 : 1 ≤ bPos r := by
    rw [bPos, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hratio_ge
  have hb2 : bPos r ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hratio_le
  have hsq : r * (bPos r) ^ 2 = (2 : ℝ) ^ k := by
    rw [bPos, Real.sq_sqrt hratio_nonneg, mul_div_cancel₀ _ hr0.ne']
  exact ⟨hb1, hb2, hk_nonpos, hsq⟩

private lemma bFun_bounds (x : ℝ) : 1 ≤ bFun x ∧ bFun x ≤ Real.sqrt 2 := by
  by_cases h1 : 0 < x ∧ x ≤ 1
  · simp only [bFun, if_pos h1]
    exact ⟨(bPos_bounds h1.1 h1.2).1, (bPos_bounds h1.1 h1.2).2.1⟩
  · by_cases h2 : -1 ≤ x ∧ x < 0
    · simp only [bFun, if_neg h1, if_pos h2]
      have hx1 : 0 < -x := by linarith [h2.2]
      have hx2 : -x ≤ 1 := by linarith [h2.1]
      exact ⟨(bPos_bounds hx1 hx2).1, (bPos_bounds hx1 hx2).2.1⟩
    · simp only [bFun, if_neg h1, if_neg h2]
      refine ⟨le_rfl, ?_⟩
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)

private lemma bFun_abs_le (x : ℝ) : |bFun x| ≤ Real.sqrt 2 := by
  rw [abs_of_nonneg (le_trans zero_le_one (bFun_bounds x).1)]
  exact (bFun_bounds x).2

private def gFun (x : ℝ) : ℝ := bFun x * aFun x * bFun x

private lemma measurable_gFun : Measurable gFun :=
  (measurable_bFun.mul measurable_aFun).mul measurable_bFun

private lemma gFun_abs_le (x : ℝ) : |gFun x| ≤ 2 := by
  rw [gFun, abs_mul, abs_mul]
  calc |bFun x| * |aFun x| * |bFun x|
      ≤ Real.sqrt 2 * 1 * Real.sqrt 2 := by
        gcongr
        · exact bFun_abs_le x
        · exact aFun_abs_le x
        · exact bFun_abs_le x
    _ = 2 := by
        rw [mul_one, Real.mul_self_sqrt (by norm_num)]

private def S : Set ℝ :=
  {0} ∪ Set.range (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) ∪
    Set.range (fun n : ℕ => -((2 : ℝ) ^ (-(n : ℤ))))

private lemma one_mem_S : (1 : ℝ) ∈ S := by
  left; right
  exact ⟨0, by norm_num⟩

private lemma neg_one_mem_S : (-1 : ℝ) ∈ S := by
  right
  exact ⟨0, by norm_num⟩

private lemma gFun_mem_S (x : ℝ) : gFun x ∈ S := by
  by_cases h0 : x = 0
  · subst h0
    left; left
    simp [gFun, aFun]
  · by_cases hpos : 0 < x ∧ x ≤ 1
    · have ha : aFun x = x := aFun_eq_on_Icc ⟨by linarith [hpos.1], hpos.2⟩
      have hb : bFun x = bPos x := by simp [bFun, hpos]
      have hprop := (bPos_bounds hpos.1 hpos.2).2.2
      have hg : gFun x = (2 : ℝ) ^ (Int.ceil (Real.logb 2 x)) := by
        calc gFun x = x * (bPos x) ^ 2 := by rw [gFun, ha, hb]; ring
          _ = (2 : ℝ) ^ (Int.ceil (Real.logb 2 x)) := hprop.2
      left; right
      refine ⟨(-Int.ceil (Real.logb 2 x)).toNat, ?_⟩
      have hcast : -(((-Int.ceil (Real.logb 2 x)).toNat : ℤ)) = Int.ceil (Real.logb 2 x) := by
        omega
      change (2 : ℝ) ^ (-((-Int.ceil (Real.logb 2 x)).toNat : ℤ)) = gFun x
      rw [hcast, hg]
    · by_cases hneg : -1 ≤ x ∧ x < 0
      · have ha : aFun x = x := aFun_eq_on_Icc ⟨hneg.1, by linarith [hneg.2]⟩
        have hb : bFun x = bPos (-x) := by simp [bFun, hpos, hneg]
        have hx1 : 0 < -x := by linarith [hneg.2]
        have hx2 : -x ≤ 1 := by linarith [hneg.1]
        have hprop := (bPos_bounds hx1 hx2).2.2
        have hg : gFun x = -((2 : ℝ) ^ (Int.ceil (Real.logb 2 (-x)))) := by
          calc gFun x = -((-x) * (bPos (-x)) ^ 2) := by rw [gFun, ha, hb]; ring
            _ = -((2 : ℝ) ^ (Int.ceil (Real.logb 2 (-x)))) := by rw [hprop.2]
        right
        refine ⟨(-Int.ceil (Real.logb 2 (-x))).toNat, ?_⟩
        have hcast : -(((-Int.ceil (Real.logb 2 (-x))).toNat : ℤ)) =
            Int.ceil (Real.logb 2 (-x)) := by omega
        change -((2 : ℝ) ^ (-((-Int.ceil (Real.logb 2 (-x))).toNat : ℤ))) = gFun x
        rw [hcast, hg]
      · have hgt : 1 < x ∨ x < -1 := by
          rcases lt_trichotomy x 0 with hx | hx | hx
          · right; by_contra hle; exact hneg ⟨not_lt.mp hle, hx⟩
          · exact absurd hx h0
          · left; by_contra hle; exact hpos ⟨hx, not_lt.mp hle⟩
        rcases hgt with hx | hx
        · have ha : aFun x = 1 := by simp [aFun, min_eq_left hx.le]
          have hb : bFun x = 1 := by simp [bFun, hpos, hneg]
          have hg : gFun x = 1 := by simp [gFun, ha, hb]
          rw [hg]
          exact one_mem_S
        · have ha : aFun x = -1 := by
            have hmin : min 1 x = x := min_eq_right (by linarith)
            simp [aFun, hmin, max_eq_left hx.le]
          have hb : bFun x = 1 := by simp [bFun, hpos, hneg]
          have hg : gFun x = -1 := by simp [gFun, ha, hb]
          rw [hg]
          exact neg_one_mem_S

private lemma S_countable : S.Countable :=
  ((Set.countable_singleton (0 : ℝ)).union (Set.countable_range _)).union (Set.countable_range _)

private lemma S_isClosed : IsClosed S := by
  have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have hpow : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ => (1 / 2 : ℝ) ^ n := by
      ext n
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hpow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend_neg : Tendsto (fun n : ℕ => -((2 : ℝ) ^ (-(n : ℤ)))) atTop (𝓝 0) := by
    simpa using htend.neg
  have h1 : IsClosed (insert (0 : ℝ) (Set.range (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))))) :=
    htend.isCompact_insert_range.isClosed
  have h2 : IsClosed (insert (0 : ℝ) (Set.range (fun n : ℕ => -((2 : ℝ) ^ (-(n : ℤ)))))) :=
    htend_neg.isCompact_insert_range.isClosed
  have hS_eq : S =
      (insert (0 : ℝ) (Set.range (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))))) ∪
      (insert (0 : ℝ) (Set.range (fun n : ℕ => -((2 : ℝ) ^ (-(n : ℤ)))))) := by
    ext x
    simp only [S, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  rw [hS_eq]
  exact h1.union h2

/-! ### Putting the counterexample together -/

private def A₁ : H₀ →L[ℂ] H₀ := mulOp aFun measurable_aFun 1 zero_le_one aFun_abs_le
private def B₁ : H₀ →L[ℂ] H₀ :=
  mulOp bFun measurable_bFun (Real.sqrt 2) (Real.sqrt_nonneg _) bFun_abs_le

private def A : H →L[ℂ] H := diagOp A₁ A₂
private def B : H →L[ℂ] H := diagOp B₁ B₂

private lemma isSelfAdjoint_A : IsSelfAdjoint A :=
  isSelfAdjoint_diagOp (isSelfAdjoint_mulOp _ _ _ _ _) (isSelfAdjoint_diag2 _ _)

private lemma isSelfAdjoint_B : IsSelfAdjoint B :=
  isSelfAdjoint_diagOp (isSelfAdjoint_mulOp _ _ _ _ _) isSelfAdjoint_B₂

private lemma B_strictly_positive :
    ∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ^ 2 ≤ (@inner ℂ H _ f (B f)).re := by
  refine ⟨1, zero_lt_one, fun f => ?_⟩
  rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply, Complex.add_re]
  have h1 : ‖(WithLp.ofLp f).1‖ ^ 2 ≤
      (@inner ℂ H₀ _ (WithLp.ofLp f).1 (B₁ (WithLp.ofLp f).1)).re := by
    have hnorm : ‖(WithLp.ofLp f).1‖ ^ 2 =
        (@inner ℂ H₀ _ (WithLp.ofLp f).1 (WithLp.ofLp f).1).re :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (WithLp.ofLp f).1
    rw [hnorm]
    simp only [L2.inner_def]
    have hre1 : (∫ x, @inner ℂ ℂ _ ((WithLp.ofLp f).1 x) ((WithLp.ofLp f).1 x) ∂ν₀).re =
        ∫ x, (@inner ℂ ℂ _ ((WithLp.ofLp f).1 x) ((WithLp.ofLp f).1 x)).re ∂ν₀ := by
      simpa using (Complex.reCLM.integral_comp_comm
        (L2.integrable_inner ((WithLp.ofLp f).1) ((WithLp.ofLp f).1))).symm
    have hre2 : (∫ x, @inner ℂ ℂ _ ((WithLp.ofLp f).1 x) ((B₁ (WithLp.ofLp f).1) x) ∂ν₀).re =
        ∫ x, (@inner ℂ ℂ _ ((WithLp.ofLp f).1 x) ((B₁ (WithLp.ofLp f).1) x)).re ∂ν₀ := by
      simpa using (Complex.reCLM.integral_comp_comm
        (L2.integrable_inner ((WithLp.ofLp f).1) (B₁ (WithLp.ofLp f).1))).symm
    rw [hre1, hre2]
    refine integral_mono_ae ?_ ?_ ?_
    · exact Complex.reCLM.integrable_comp
        (L2.integrable_inner ((WithLp.ofLp f).1) ((WithLp.ofLp f).1))
    · exact Complex.reCLM.integrable_comp
        (L2.integrable_inner ((WithLp.ofLp f).1) (B₁ (WithLp.ofLp f).1))
    · dsimp only [B₁]
      filter_upwards [mulOp_coeFn bFun measurable_bFun (Real.sqrt 2) (Real.sqrt_nonneg _)
        bFun_abs_le (WithLp.ofLp f).1] with x hx
      rw [hx]
      simp only [inner, RCLike.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      have hsq : 0 ≤ ((WithLp.ofLp f).1 x).re ^ 2 + ((WithLp.ofLp f).1 x).im ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (bFun_bounds x).1 hsq]
  have h2 : ‖(WithLp.ofLp f).2‖ ^ 2 ≤
      (@inner ℂ E₂ _ (WithLp.ofLp f).2 (B₂ (WithLp.ofLp f).2)).re := by
    simpa using B₂_pos (WithLp.ofLp f).2
  change ‖(WithLp.ofLp f).1‖ ^ 2 + ‖(WithLp.ofLp f).2‖ ^ 2 ≤
    (@inner ℂ H₀ _ (WithLp.ofLp f).1 (B₁ (WithLp.ofLp f).1)).re +
    (@inner ℂ E₂ _ (WithLp.ofLp f).2 (B₂ (WithLp.ofLp f).2)).re
  exact add_le_add h1 h2

private lemma A_in_acSpectrum :
    OMA.S_mo_139224.InAcSpectrum A isSelfAdjoint_A 0 := by
  have hν₀_Icc : ν₀ (Set.Icc (-1 : ℝ) 1) ≠ ∞ := by
    rw [Measure.restrict_apply_self]
    exact measure_Icc_lt_top.ne
  let f₁ : H₀ := indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1))
    hν₀_Icc (1 : ℂ)
  let f : H := WithLp.toLp 2 (f₁, 0)
  have hΛ : ∀ φ : C_c(ℝ, ℝ),
      OMA.S_mo_139224.spectralFunctional A isSelfAdjoint_A f φ =
        ∫ x in Set.Icc (-1 : ℝ) 1, φ x ∂volume := by
    intro φ
    have hbd : ∀ x, |φ (aFun x)| ≤ ⨆ y : Set.Icc (-1 : ℝ) 1, |φ y| := by
      intro x
      have hc : Continuous (fun y : Set.Icc (-1 : ℝ) 1 => |φ y|) :=
        φ.continuous.abs.comp continuous_subtype_val
      have hbdd : BddAbove (Set.range fun y : Set.Icc (-1 : ℝ) 1 => |φ y|) := by
        rw [← Set.image_univ]
        exact (isCompact_univ.image hc).bddAbove
      exact le_ciSup hbdd ⟨aFun x, abs_le.mp (aFun_abs_le x)⟩
    change (@inner ℂ H _ f ((cfc (fun r : ℝ => φ r) A) f)).re = _
    rw [show A = diagOp A₁ A₂ from rfl]
    rw [show A₁ = mulOp aFun measurable_aFun 1 zero_le_one aFun_abs_le from rfl]
    rw [show A₂ = diag2 (1 / 3 : ℝ) (-1 / 3 : ℝ) from rfl]
    rw [cfc_diagOp (isSelfAdjoint_mulOp aFun measurable_aFun 1 zero_le_one aFun_abs_le)
      (isSelfAdjoint_diag2 (1 / 3 : ℝ) (-1 / 3 : ℝ)) (fun r => φ r) φ.continuous]
    rw [cfc_mulOp aFun measurable_aFun 1 zero_le_one aFun_abs_le
      (fun r => φ r) φ.continuous _ (Real.iSup_nonneg fun _ => abs_nonneg _) hbd]
    simp only [f, diagOp, LinearMap.mkContinuous_apply, WithLp.prod_inner_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, map_zero, inner_zero_right,
      add_zero]
    rw [L2.inner_indicatorConstLp_one measurableSet_Icc hν₀_Icc]
    have hcongr : (fun x : ℝ => ((mulOp (fun x => φ (aFun x))
        (φ.continuous.measurable.comp measurable_aFun)
        (⨆ y : Set.Icc (-1 : ℝ) 1, |φ y|) (Real.iSup_nonneg fun _ => abs_nonneg _) hbd f₁) x : ℂ)) =ᵐ[ν₀]
        fun x : ℝ => (φ x : ℂ) := by
      filter_upwards [mulOp_coeFn (fun x => φ (aFun x))
          (φ.continuous.measurable.comp measurable_aFun)
          (⨆ y : Set.Icc (-1 : ℝ) 1, |φ y|) (Real.iSup_nonneg fun _ => abs_nonneg _) hbd f₁,
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (μ := ν₀) (s := Set.Icc (-1 : ℝ) 1)
          (hs := measurableSet_Icc) (hμs := hν₀_Icc) (c := (1 : ℂ)),
        ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hxIcc
      dsimp only [f₁]
      rw [hx1, hx2, Set.indicator_of_mem hxIcc, aFun_eq_on_Icc hxIcc, mul_one]
    rw [setIntegral_congr_ae measurableSet_Icc (hcongr.mono fun x hx _ => hx)]
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
    have hint : IntegrableOn (fun x : ℝ => (φ x : ℂ)) (Set.Icc (-1 : ℝ) 1) volume :=
      (Complex.continuous_ofReal.comp φ.continuous).continuousOn.integrableOn_compact isCompact_Icc
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    simp
  let Λ := OMA.S_mo_139224.spectralFunctional A isSelfAdjoint_A f
  let μ : Measure ℝ := RealRMK.rieszMeasure Λ
  have : μ.Regular := RealRMK.regular_rieszMeasure Λ
  have hμ_int : ∀ φ : C_c(ℝ, ℝ), ∫ x, φ x ∂μ = ∫ x, φ x ∂ν₀ := by
    intro φ
    rw [RealRMK.integral_rieszMeasure, hΛ φ]
  have hμ_le_compact : ∀ K : Set ℝ, IsCompact K → μ K ≤ volume K := by
    intro K hK
    calc μ K ≤ ν₀ K :=
          RealRMK.measure_le_of_isCompact_of_integral (μ := μ) (ν := ν₀)
            (fun φ => (hμ_int φ).le) hK
      _ ≤ volume K := Measure.restrict_apply_le _ _
  have hμ_le_open : ∀ U : Set ℝ, IsOpen U → μ U ≤ volume U := by
    intro U hU
    rw [Measure.Regular.innerRegular.measure_eq_iSup hU]
    refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
    exact (hμ_le_compact K hK).trans (measure_mono hKU)
  have hμ_ac : μ ≪ volume := by
    intro E hE
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨U, hEU, hUopen, hUvol⟩ :=
      Set.exists_isOpen_le_add E volume (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    rw [hE] at hUvol
    exact (measure_mono hEU).trans ((hμ_le_open U hUopen).trans hUvol)
  intro ε hε
  refine ⟨f, hμ_ac, ?_⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let K : Set ℝ := Set.Icc (-δ) δ
  have hK_comp : IsCompact K := isCompact_Icc
  have hKU : K ⊆ Set.Ioo (-ε) ε := by
    intro x hx
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKIcc : K ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨φ₀, hφ₀_eq, hφ₀_supp, hφ₀_tsupp, hφ₀_rng⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_Ioo hKU
  let φ : C_c(ℝ, ℝ) := ⟨φ₀, hasCompactSupport_def.mpr hφ₀_supp⟩
  have hle_meas : ENNReal.ofReal (Λ φ) ≤ μ (Set.Ioo (-ε) ε) :=
    RealRMK.le_rieszMeasure_tsupport_subset Λ (fun x => ⟨(hφ₀_rng x).1, (hφ₀_rng x).2⟩)
      hφ₀_tsupp
  have hpos_int : 0 < Λ φ := by
    change 0 < OMA.S_mo_139224.spectralFunctional A isSelfAdjoint_A f φ
    rw [hΛ φ]
    have hK_le : ∫ x in K, (1 : ℝ) ∂volume ≤ ∫ x in Set.Icc (-1 : ℝ) 1, φ x ∂volume := by
      have h1 : ∫ x in K, (1 : ℝ) ∂volume = ∫ x in K, φ x ∂volume :=
        setIntegral_congr_fun measurableSet_Icc fun x hx => (hφ₀_eq hx).symm
      rw [h1]
      refine setIntegral_mono_set ?_ ?_ hKIcc.eventuallyLE
      · exact φ.continuous.continuousOn.integrableOn_compact isCompact_Icc
      · exact Eventually.of_forall fun x => (hφ₀_rng x).1
    have hK_val : 0 < ∫ x in K, (1 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
      linarith
    exact lt_of_lt_of_le hK_val hK_le
  simpa [μ, OMA.S_mo_139224.spectralMeasure, Λ] using
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos_int) hle_meas

private lemma isSelfAdjoint_BAB : IsSelfAdjoint (B * A * B) := by
  rw [IsSelfAdjoint, star_mul, star_mul, isSelfAdjoint_A.star_eq, isSelfAdjoint_B.star_eq,
    mul_assoc]

private lemma BAB_eq :
    B * A * B =
      diagOp (mulOp gFun measurable_gFun 2 (by norm_num) gFun_abs_le) (diag2 1 (-1)) := by
  have hmul : B₁ * A₁ * B₁ = mulOp gFun measurable_gFun 2 (by norm_num) gFun_abs_le := by
    rw [B₁, A₁, mulOp_mul, mulOp_mul]
    refine mulOp_congr _ _ _ _ _ _ _ _ fun x => ?_
    simp only [gFun]
  calc B * A * B = diagOp (B₁ * A₁ * B₁) (B₂ * A₂ * B₂) := by
        simp only [A, B, diagOp_mul]
    _ = diagOp (mulOp gFun measurable_gFun 2 (by norm_num) gFun_abs_le) (diag2 1 (-1)) := by
        rw [hmul, B₂_mul_A₂_mul_B₂]

private lemma BAB_not_in_acSpectrum :
    ¬ OMA.S_mo_139224.InAcSpectrum (B * A * B) isSelfAdjoint_BAB 0 := by
  intro hAc
  obtain ⟨f, hf_ac, hf_pos⟩ := hAc 1 zero_lt_one
  let Λ := OMA.S_mo_139224.spectralFunctional (B * A * B) isSelfAdjoint_BAB f
  let μ : Measure ℝ := RealRMK.rieszMeasure Λ
  have : μ.Regular := RealRMK.regular_rieszMeasure Λ
  have hμ_S : μ S = 0 := hf_ac (S_countable.measure_zero volume)
  have hμ_K : ∀ K : Set ℝ, IsCompact K → K ⊆ Sᶜ → μ K = 0 := by
    intro K hK hKS
    obtain ⟨φ₀, hφ₀_eq, hφ₀_supp, hφ₀_tsupp, hφ₀_rng⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK S_isClosed.isOpen_compl hKS
    let φ : C_c(ℝ, ℝ) := ⟨φ₀, hasCompactSupport_def.mpr hφ₀_supp⟩
    have hφ_S : ∀ y ∈ S, φ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun hmem => hφ₀_tsupp hmem hy
    have hΛ0 : Λ φ = 0 := by
      change (@inner ℂ H _ f ((cfc (fun r : ℝ => φ r) (B * A * B)) f)).re = 0
      rw [BAB_eq, cfc_diagOp (isSelfAdjoint_mulOp gFun measurable_gFun 2 (by norm_num) gFun_abs_le)
        (isSelfAdjoint_diag2 1 (-1)) (fun r => φ r) φ.continuous]
      rw [cfc_mulOp gFun measurable_gFun 2 (by norm_num) gFun_abs_le
        (fun r => φ r) φ.continuous 0 le_rfl
        (fun x => by simp [hφ_S (gFun x) (gFun_mem_S x)])]
      rw [mulOp_congr (m₁ := fun x => φ (gFun x)) (m₂ := fun _ => 0)
        (φ.continuous.measurable.comp measurable_gFun) measurable_const 0 0 le_rfl
        le_rfl (fun x => by simp [hφ_S (gFun x) (gFun_mem_S x)]) (fun _ => by simp)
        (fun x => hφ_S (gFun x) (gFun_mem_S x))]
      rw [mulOp_zero 0 le_rfl, cfc_diag2 1 (-1) (fun r => φ r) φ.continuous,
        hφ_S 1 one_mem_S, hφ_S (-1) neg_one_mem_S]
      have hdiag0 : diag2 (0 : ℝ) 0 = 0 := by
        ext v i
        fin_cases i <;> simp [diag2]
      have hop0 : diagOp (0 : H₀ →L[ℂ] H₀) (0 : E₂ →L[ℂ] E₂) = 0 := by
        ext x
        simp [diagOp]
      rw [hdiag0, hop0]
      simp
    have hle : μ K ≤ 0 := by
      have h := RealRMK.rieszMeasure_le_of_eq_one Λ (f := φ)
        (fun x => (hφ₀_rng x).1) hK (fun x hx => hφ₀_eq hx)
      simpa [hΛ0] using h
    exact le_antisymm hle bot_le
  have hμ_Sc : μ Sᶜ = 0 := by
    rw [Measure.Regular.innerRegular.measure_eq_iSup S_isClosed.isOpen_compl]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun K hKS => iSup_le fun hK => ?_
    exact (hμ_K K hK hKS).le
  have hμ_univ : μ Set.univ = 0 := by
    refine le_antisymm ?_ bot_le
    calc μ Set.univ ≤ μ (S ∪ Sᶜ) := measure_mono (by simp)
      _ ≤ μ S + μ Sᶜ := measure_union_le _ _
      _ = 0 := by rw [hμ_S, hμ_Sc, add_zero]
  have hlt : μ (Set.Ioo (0 - 1 : ℝ) (0 + 1)) ≤ 0 := by
    calc μ (Set.Ioo (0 - 1 : ℝ) (0 + 1)) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 0 := hμ_univ
  exact (hlt.not_gt hf_pos).elim

end

end MO139224Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139224.main) := by
  intro hconj
  have hiff := hconj MO139224Proof.H MO139224Proof.A MO139224Proof.B
    MO139224Proof.isSelfAdjoint_A MO139224Proof.isSelfAdjoint_B
    MO139224Proof.B_strictly_positive
  exact MO139224Proof.BAB_not_in_acSpectrum (hiff.mp MO139224Proof.A_in_acSpectrum)

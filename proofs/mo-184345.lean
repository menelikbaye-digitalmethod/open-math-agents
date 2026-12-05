import OMAStatements.S_mo_184345

open OMA.S_mo_184345
open scoped InnerProductSpace

noncomputable section

private theorem compatible {𝕜 V₁ V₂ H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (j₁ : V₁ →L[𝕜] H₁) (j₂ : V₂ →L[𝕜] H₂) (e : V₁ ≃L[𝕜] V₂) (p : H₁ ≃L[𝕜] H₂)
    (d : Dual 𝕜 V₂ ≃L[𝕜] Dual 𝕜 V₁) (hDense : DenseRange j₁)
    (hUpper : upperSquare j₁ j₂ e p) :
    lowerSquare j₁ j₂ p d ∧ preservesPairing e d ↔
      (∀ x y, ⟪p x, p y⟫_𝕜 = ⟪x, y⟫_𝕜) ∧
      ∀ φ, d φ = φ.comp (e : V₁ →L[𝕜] V₂) := by
  constructor
  · rintro ⟨hLower, hPair⟩
    constructor
    · intro x y
      refine hDense.induction_on (p := fun z => ⟪p x, p z⟫_𝕜 = ⟪x, z⟫_𝕜) y ?_ ?_
      · exact isClosed_eq (continuous_const.inner p.continuous) (continuous_const.inner continuous_id)
      · intro v
        rw [hUpper v]
        calc
          ⟪p x, j₂ (e v)⟫_𝕜 = canonical j₂ (p x) (e v) := rfl
          _ = d (canonical j₂ (p x)) v := (hPair _ _).symm
          _ = canonical j₁ x v := congrArg (fun φ : Dual 𝕜 V₁ => φ v) (hLower x)
          _ = ⟪x, j₁ v⟫_𝕜 := rfl
    · intro φ
      ext v
      exact hPair φ v
  · rintro ⟨hInner, hTranspose⟩
    have hPair : preservesPairing e d := fun φ v =>
      congrArg (fun ψ : Dual 𝕜 V₁ => ψ v) (hTranspose φ)
    refine ⟨fun x => ?_, hPair⟩
    ext v
    calc
      d (canonical j₂ (p x)) v = canonical j₂ (p x) (e v) := hPair _ _
      _ = ⟪p x, j₂ (e v)⟫_𝕜 := rfl
      _ = ⟪p x, p (j₁ v)⟫_𝕜 := by rw [hUpper v]
      _ = ⟪x, j₁ v⟫_𝕜 := hInner x (j₁ v)
      _ = canonical j₁ x v := rfl

private theorem realExample :
    ∃ (e p : ℝ ≃L[ℝ] ℝ) (d : Dual ℝ ℝ ≃L[ℝ] Dual ℝ ℝ),
      upperSquare realInclusion realInclusion e p ∧
      lowerSquare realInclusion realInclusion p d ∧ ¬preservesPairing e d := by
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft u
  let d : Dual ℝ ℝ ≃L[ℝ] Dual ℝ ℝ := ContinuousLinearEquiv.smulLeft u⁻¹
  have he (x : ℝ) : e x = 2 * x := rfl
  have hd (φ : Dual ℝ ℝ) (x : ℝ) : d φ x = (2 : ℝ)⁻¹ * φ x := rfl
  refine ⟨e, e, d, fun _ => rfl, ?_, ?_⟩
  · intro x
    apply ContinuousLinearMap.ext
    intro v
    simp only [hd, he, canonical, ContinuousLinearMap.comp_apply, realInclusion,
      ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rw [show (2 : ℝ) * x = (2 : ℝ) • x from rfl, real_inner_smul_left]
    ring
  · intro hp
    have h := hp (ContinuousLinearMap.id ℝ ℝ) 1
    rw [hd, he, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at h
    norm_num at h

theorem OMA.solution : type_of% @OMA.S_mo_184345.main := by
  refine ⟨?_, realExample⟩
  intro 𝕜 V₁ V₂ H₁ H₂ _ _ _ _ _ _ _ _ _ j₁ j₂ e p d hDense hUpper
  exact compatible j₁ j₂ e p d hDense hUpper

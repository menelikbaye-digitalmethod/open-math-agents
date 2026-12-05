import OMAStatements.S_mo_53248

open OMA.S_mo_53248
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_53248.main := by
  intro 𝕜 E V H M _ _ _ _ _ _ _ _ _ _ _ _ _ I _ ωform hωform p w
  dsimp only
  have hval : ContMDiff 𝓘(ℝ, E →L[𝕜] E) 𝓘(ℝ, E →L[𝕜] E) 1
      (Units.val : (E →L[𝕜] E)ˣ → _) :=
    contMDiff_isOpenEmbedding Units.isOpenEmbedding_val
  have hsd : ContMDiff (frameModel I 𝕜 E) 𝓘(ℝ, E →L[𝕜] E) 1
      (tautological : M × (E →L[𝕜] E)ˣ → _) :=
    hval.comp contMDiff_snd
  have hderiv (e : E) :
      (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E) (fun q => (tautological q) e) p) w =
        (show E →L[𝕜] E from
          (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E →L[𝕜] E) tautological p) w) e := by
    let ev : (E →L[𝕜] E) →L[ℝ] E :=
      LinearMap.mkContinuous
        { toFun := fun a => a e
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        ‖e‖ (fun a => by rw [mul_comm]; exact ContinuousLinearMap.le_opNorm _ _)
    change (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E) (ev ∘ tautological) p) w = _
    have hev : MDifferentiableAt 𝓘(ℝ, E →L[𝕜] E) 𝓘(ℝ, E) ev (tautological p) :=
      mdifferentiableAt_iff_differentiableAt.mpr ev.differentiableAt
    rw [mfderiv_comp _ hev ((hsd p).mdifferentiableAt one_ne_zero),
      mfderiv_eq_fderiv, ev.fderiv]
    rfl
  let dg : E →L[𝕜] E := (mfderiv (frameModel I 𝕜 E) 𝓘(ℝ, E →L[𝕜] E) tautological p) w
  let ωvalue := ωform p.1 ((mfderiv (frameModel I 𝕜 E) I Prod.fst p) w)
  let ig : E →L[𝕜] E := (p.2⁻¹ : (E →L[𝕜] E)ˣ).val
  let a := ig * (ωvalue * p.2.val) + ig * dg
  change IsFrameConnection I ωform p w a ∧ _
  have ha : IsFrameConnection I ωform p w a := by
    intro e
    rw [hderiv]
    change (p.2.val * a) e = dg e + (ωvalue * p.2.val) e
    dsimp only [a, ig]
    rw [mul_add, p.2.mul_inv_cancel_left, p.2.mul_inv_cancel_left]
    exact add_comm _ _
  refine ⟨ha, ?_, ?_⟩
  · intro a' ha'
    change a' = a
    have heq : tautological p * a' = tautological p * a := by
      apply ContinuousLinearMap.ext
      intro e
      exact (ha' e).trans (ha e).symm
    have hinv := congrArg (fun b : E →L[𝕜] E => p.2.inv * b) heq
    simpa only [tautological, Units.inv_eq_val_inv, p.2.inv_mul_cancel_left] using hinv
  · intro hω
    simp [hω]

import OMAStatements.S_mo_377738
import Mathlib

open Set
open OMA.S_mo_377738

noncomputable section

private theorem forms_eq {α β : TorusForm} (h : α.coeff = β.coeff) : α = β := by
  cases α with
  | mk f hdiff hx hy =>
    cases β with
    | mk g hdiff' hx' hy' =>
      change f = g at h
      subst g
      rfl

private theorem derivative_along_flow {s : ℝ} {α : TorusForm}
    (hα : α ∈ admissible s) (p : Plane) :
    fderiv ℝ α.coeff p (1, s) = 0 := by
  rcases hα with ⟨hclosed, hnormal, _⟩
  let L := fderiv ℝ α.coeff p
  let E : Plane →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hD : HasFDerivAt (E ∘ α.coeff) (E.comp L) p :=
    E.hasFDerivAt.comp p (α.smooth.differentiable_one p).hasFDerivAt
  have hconst : E ∘ α.coeff = fun _ => (1 : ℝ) := by
    funext q
    exact hnormal q
  rw [hconst] at hD
  have hzero : E.comp L = 0 := by
    simpa only [fderiv_const_apply] using hD.fderiv.symm
  have hnormal' (v : Plane) : (L v).1 + s * (L v).2 = 0 := by
    have hz := congrArg (fun T : Plane →L[ℝ] ℝ => T v) hzero
    simpa [E, smul_eq_mul] using hz
  have hsplit : (1, s) = ((1, 0) : Plane) + s • ((0, 1) : Plane) := by
    apply Prod.ext <;> simp
  change L (1, s) = 0
  rw [hsplit, map_add, map_smul]
  have hcross : (L (1, 0)).2 = (L (0, 1)).1 := hclosed p
  apply Prod.ext
  · change (L (1, 0)).1 + s * (L (0, 1)).1 = 0
    rw [← hcross]
    exact hnormal' (1, 0)
  · change (L (1, 0)).2 + s * (L (0, 1)).2 = 0
    rw [hcross]
    exact hnormal' (0, 1)

private theorem constant_along_flow {s : ℝ} {α : TorusForm} (hα : α ∈ admissible s)
    (p : Plane) (t : ℝ) : α.coeff (p.1 + t, p.2 + t * s) = α.coeff p := by
  let path : ℝ → Plane := fun u => (p.1 + u, p.2 + u * s)
  have hpath (u : ℝ) : HasDerivAt path (1, s) u := by
    exact ((hasDerivAt_id' u).const_add p.1).prodMk
      (by simpa only [one_mul] using ((hasDerivAt_id' u).mul_const s).const_add p.2)
  have hder (u : ℝ) : HasDerivAt (α.coeff ∘ path) 0 u := by
    simpa only [derivative_along_flow hα (path u)] using
      ((α.smooth.differentiable_one (path u)).hasFDerivAt.comp_hasDerivAt u (hpath u))
  simpa [path, Function.comp_def] using
    is_const_of_deriv_eq_zero (fun u => (hder u).differentiableAt)
      (fun u => (hder u).deriv) t 0

private theorem coefficients_constant {s : ℝ} (hs : Irrational s) {α : TorusForm}
    (hα : α ∈ admissible s) (p : Plane) : α.coeff p = α.coeff (0, 0) := by
  let g : ℝ → Plane := fun y => α.coeff (0, y)
  let periods : AddSubgroup ℝ :=
    { carrier := {u | ∀ x, g (x + u) = g x}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv x
        change ∀ y, g (y + u) = g y at hu
        change ∀ y, g (y + v) = g y at hv
        change g (x + (u + v)) = g x
        rw [← add_assoc, hv (x + u), hu x]
      neg_mem' := by
        intro u hu x
        change ∀ y, g (y + u) = g y at hu
        change g (x + -u) = g x
        simpa using (hu (x + -u)).symm }
  have h1 : (1 : ℝ) ∈ periods := fun x => α.period_y 0 x
  have hs' : s ∈ periods := by
    intro x
    change α.coeff (0, x + s) = α.coeff (0, x)
    have h := constant_along_flow hα (0, x) 1
    rw [← α.period_x 0 (x + s)]
    simpa using h
  have hsub : AddSubgroup.closure ({s, 1} : Set ℝ) ≤ periods :=
    (AddSubgroup.closure_le periods).mpr (pair_subset_iff.mpr ⟨hs', h1⟩)
  have hd : Dense (periods : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr (by simpa using hs)).mono hsub
  have hg : Continuous g :=
    α.smooth.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).prodMk
      continuous_id)
  have hlevel : IsClosed {x | g x = g 0} := isClosed_eq hg continuous_const
  have hwithin : (periods : Set ℝ) ⊆ {x | g x = g 0} := by
    intro x hx
    change ∀ y, g (y + x) = g y at hx
    simpa using hx 0
  have hpoint : (0 + p.1, p.2 - s * p.1 + p.1 * s) = p := by
    apply Prod.ext <;> dsimp <;> ring
  have hflow := constant_along_flow hα (0, p.2 - s * p.1) p.1
  change α.coeff (0 + p.1, p.2 - s * p.1 + p.1 * s) = g (p.2 - s * p.1) at hflow
  rw [hpoint] at hflow
  exact hflow.trans (closure_minimal hwithin hlevel (hd (p.2 - s * p.1)))

private theorem coefficient_identities (s t : ℝ) :
    evaluate s (coefficients s t) = 1 ∧ starEvaluate s (coefficients s t) = t := by
  have hd : 0 < 1 + s ^ 2 := by positivity
  constructor <;> dsimp [evaluate, starEvaluate, coefficients] <;>
    field_simp [ne_of_gt hd] <;> ring

private theorem recover_coefficients {s : ℝ} {c : Plane} (h : evaluate s c = 1) :
    c = coefficients s (starEvaluate s c) := by
  have hd : 0 < 1 + s ^ 2 := by positivity
  have hm := congrArg (fun x : ℝ => s * x) h
  apply Prod.ext <;> dsimp [evaluate, starEvaluate, coefficients] at * <;>
    field_simp [ne_of_gt hd] <;> nlinarith

private theorem constantForm_admissible (s t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    constantForm (coefficients s t) ∈ admissible s := by
  refine ⟨?_, fun _ => (coefficient_identities s t).1, ?_⟩
  · intro p
    simp [constantForm, fderiv_const_apply]
  · intro p
    change |starEvaluate s (coefficients s t)| ≤ 1
    rw [(coefficient_identities s t).2, abs_le]
    exact ht

private theorem admissible_image {s : ℝ} (hs : Irrational s) :
    admissible s = (fun t => constantForm (coefficients s t)) '' Icc (-1 : ℝ) 1 := by
  ext α
  constructor
  · intro hα
    let t := starEvaluate s (α.coeff (0, 0))
    have ht : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hα.2.2 (0, 0))
    refine ⟨t, ht, ?_⟩
    apply forms_eq
    funext p
    exact (recover_coefficients (hα.2.1 (0, 0))).symm.trans
      (coefficients_constant hs hα p).symm
  · rintro ⟨t, ht, rfl⟩
    exact constantForm_admissible s t ht

private theorem continuous_constant_family (s : ℝ) :
    Continuous (fun t : ℝ => constantForm (coefficients s t)) := by
  change @Continuous ℝ TorusForm _ (TopologicalSpace.induced c1Data inferInstance) _
  apply continuous_induced_rng.mpr
  have heq :
      c1Data ∘ (fun t => constantForm (coefficients s t)) =
      fun t => (ContinuousMap.const UnitSquare (coefficients s t),
        ContinuousMap.const UnitSquare (0 : Plane →L[ℝ] Plane)) := by
    funext t
    apply Prod.ext
    · rfl
    · apply ContinuousMap.ext
      intro p
      exact fderiv_const_apply (coefficients s t)
  rw [heq]
  have hcoeff : Continuous (coefficients s) := by
    unfold coefficients
    fun_prop
  exact (ContinuousMap.continuous_const'.comp hcoeff).prodMk continuous_const

private def coefficientLine (s : ℝ) : ℝ →ᵃ[ℝ] (Plane → Plane) where
  toFun := fun t _ => coefficients s t
  linear := LinearMap.toSpanSingleton ℝ (Plane → Plane)
    (fun _ => (s / (1 + s ^ 2), -1 / (1 + s ^ 2)))
  map_vadd' := by
    intro t u
    funext p
    apply Prod.ext
    · change (1 + s * (u + t)) / (1 + s ^ 2) =
        u * (s / (1 + s ^ 2)) + (1 + s * t) / (1 + s ^ 2)
      ring
    · change (s - (u + t)) / (1 + s ^ 2) =
        u * (-1 / (1 + s ^ 2)) + (s - t) / (1 + s ^ 2)
      ring

private theorem extremePoints_affine_image {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ℝ →ᵃ[ℝ] F) (hf : Function.Injective f) (A : Set ℝ) :
    (f '' A).extremePoints ℝ = f '' A.extremePoints ℝ := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := extremePoints_subset hy
    refine ⟨x, mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩, rfl⟩
    intro a ha b hb hab
    apply hf
    apply (mem_extremePoints_iff_left.mp hy).2 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← image_openSegment ℝ f]
    exact ⟨x, hab, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_extremePoints_iff_left] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [← image_openSegment ℝ f] at hab
    obtain ⟨z, hz, hz'⟩ := hab
    rw [hf hz'] at hz
    exact congrArg f (hx.2 a ha b hb hz)

private theorem extreme_forms {s : ℝ} (hs : Irrational s) :
    (TorusForm.coeff '' admissible s).extremePoints ℝ =
      {(constantForm (coefficients s (-1))).coeff, (constantForm (coefficients s 1)).coeff} := by
  have hinj : Function.Injective (coefficientLine s) := by
    intro t u h
    have hv := congrArg (fun f : Plane → Plane => starEvaluate s (f (0, 0))) h
    change starEvaluate s (coefficients s t) = starEvaluate s (coefficients s u) at hv
    simpa only [(coefficient_identities s t).2, (coefficient_identities s u).2] using hv
  rw [admissible_image hs, image_image]
  change ((coefficientLine s) '' Icc (-1 : ℝ) 1).extremePoints ℝ =
    {coefficientLine s (-1), coefficientLine s 1}
  rw [extremePoints_affine_image _ hinj, Set.extremePoints_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
  simp only [image_insert_eq, image_singleton]

private theorem interval_homeomorph {s : ℝ} (hs : Irrational s) :
    Nonempty (↥(admissible s) ≃ₜ ↥(Icc (-1 : ℝ) 1)) := by
  let value : TorusForm → ℝ := fun α => starEvaluate s (α.coeff (0, 0))
  have hvalue (α : ↥(admissible s)) : value α.val ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp (α.property.2.2 (0, 0))
  let origin : UnitSquare := ⟨(0, 0), ⟨le_rfl, ⟨zero_le_one, zero_le_one⟩⟩⟩
  have heval : Continuous (fun α : TorusForm => α.coeff (0, 0)) :=
    (continuous_eval_const origin).comp (continuous_fst.comp
      (show Continuous c1Data from continuous_induced_dom))
  have hstar : Continuous (starEvaluate s) := by
    unfold starEvaluate
    fun_prop
  refine ⟨{
    toFun := fun α => ⟨value α.val, hvalue α⟩
    invFun := fun t => ⟨constantForm (coefficients s t.val), constantForm_admissible s _ t.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ((hstar.comp heval).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((continuous_constant_family s).comp continuous_subtype_val).subtype_mk _
  }⟩
  · intro α
    apply Subtype.ext
    apply forms_eq
    funext p
    exact (recover_coefficients (α.property.2.1 (0, 0))).symm.trans
      (coefficients_constant hs α.property p).symm
  · intro t
    apply Subtype.ext
    exact (coefficient_identities s t.val).2

theorem OMA.solution : type_of% @OMA.S_mo_377738.main := by
  intro s hs
  refine ⟨?_, extreme_forms hs, interval_homeomorph hs⟩
  rw [admissible_image hs]
  exact isCompact_Icc.image (continuous_constant_family s)

end

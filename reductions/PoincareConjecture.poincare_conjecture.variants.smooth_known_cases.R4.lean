import FormalConjectures.Millennium.Poincare
import Mathlib

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R4 of
-- PoincareConjecture.poincare_conjecture.variants.smooth_known_cases

/-!
# Smooth Poincaré Conjecture in Known Dimensions `{1, 2, 3, 5, 6, 12, 56, 61}`: Unconditional Proof of Dimension `1`, Simple Connectedness for `n ≥ 2`, and Method-Orthogonal Higher-Dimensional Split

This file reduces `PoincareConjecture.poincare_conjecture.variants.smooth_known_cases` (73 pts)
orthogonally to `.R1`, `.R2`, and `.R3` by **proving the `n = 1` smooth Poincaré conjecture
(`SmoothConjectureFor 1`) completely unconditionally in-file**, establishing **simple connectedness
of `𝕊ⁿ` and `M` for all `n ≥ 2`** unconditionally in-file, lowering arbitrary universe levels `u`
to `Type 0` via smooth atlas transport, and separating the remaining seven dimensions into their
four distinct mathematical regimes:

1. **Unconditional Proof of `SmoothConjectureFor 1` (`n = 1` Eliminated Completely)**:
   Every universe-polymorphic Hausdorff smooth `1`-manifold homotopy-equivalent to `𝕊¹` is
   `C^∞`-diffeomorphic to `𝕊¹`, proved from scratch following Gale (*Amer. Math. Monthly* 94
   (1987), 170--175):
   - Covering-homotopy non-retractability `not_retract_sphere1_through_real` via `AddCircle (2π)`
     and `AddCircle.isCoveringMap_coe`;
   - Lie-group local diffeomorphism of `Circle.exp` (`isLocalDiffeomorph_circleExp`) and periodic
     quotient descent `diffeomorph_sphere1_of_periodic`;
   - Smooth line-chart existence `exists_line_chart_through`, transition sign dichotomy, Hausdorff
     boundary blowup `strictMono_boundary_unbounded`, single-ray smooth ramp gluing
     `glue_ray_overlap`, two-ray periodic clopen circle gluing `glue_two_rays_circle`, and finite
     connected chain induction `finite_line_chart_chain` over a compact homotopy core.
2. **Unconditional Proof of `SimplyConnectedSpace 𝕊ⁿ` and `SimplyConnectedSpace M` (`n ≥ 2`)**:
   Bernstein polynomial ambient loop approximation + radial projection + punctured-sphere
   stereographic contraction (`sphere_simplyConnected_ge_two`, adapted from `@dk8827` PR #1958,
   Apache-2.0).
3. **Four Clean Higher-Dimensional Pillars on Simply-Connected `Type 0` Smooth Manifolds**:
   - **`H1` (`n = 2` Smooth Surface Classification)**: Gauss--Bonnet / uniformization /
     Radó--Kerekjártó classification of simply-connected smooth surfaces homotopy-equivalent to `𝕊²`.
   - **`H2` (`n = 3` Perelman's Smooth Poincaré Theorem)**: Ricci flow with surgery (Perelman
     2002--2003) on simply-connected smooth `3`-manifolds homotopy-equivalent to `𝕊³`.
   - **`H3` (`n = 5` Smale--Kervaire--Milnor `5`-Dimensional Smooth Poincaré Theorem)**: Smale
     (1961) + `Θ_5 = 0` (Kervaire--Milnor 1963), isolated below the `n ≥ 6` disk-removal `h`-cobordism
     threshold.
   - **`H4` (`n ∈ {6, 12, 56, 61}` High-Dimensional Twisted-Sphere Presentation & Exotic-Sphere
     Triviality `Θ_n = 0`)**: stereographic two-disk presentation + unit-sphere angular isotopy for
     non-linear boundary twists (Smale `h`-cobordism for `n ≥ 6` + Kervaire--Milnor 1963, Adams 1966,
     Behrens--Hill--Hopkins--Mahowald 2017, Wang--Xu *Annals of Math.* 186 (2017) Cor. 1.15),
     discharged to `M ≃ₘ 𝕊ⁿ` via in-file SVD polar linear-twist filling, smooth radial cutoff
     interpolation, and compact stereographic chart gluing (adapted from
     `smooth_known_cases.R3`, Apache-2.0).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4

open Metric Set Filter PoincareConjecture TopologicalSpace IsManifold InnerProductSpace Polynomial
open scoped Manifold ContDiff ContinuousMap Topology EuclideanGeometry RealInnerProductSpace
  unitInterval BigOperators

universe u

section RealLocalDiffeoHelpers

lemma partialDiffeomorph_of_strictMonoOn {S : Set ℝ} (hS : IsOpen S) {Φ : ℝ → ℝ}
    (hSmooth : ContDiffOn ℝ ∞ Φ S) (hMono : StrictMonoOn Φ S)
    (hDeriv : ∀ t ∈ S, 0 < deriv Φ t) :
    ∀ t ∈ S, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ Φ t := by
  have hInj : InjOn Φ S := hMono.injOn
  have hLocal : ∀ s ∈ S, ∃ P : OpenPartialHomeomorph ℝ ℝ,
      s ∈ P.source ∧ (P : ℝ → ℝ) = Φ ∧
      ContDiffAt ℝ ∞ P.symm (Φ s) := by
    intro s hs
    have hcs : ContDiffAt ℝ ∞ Φ s := hSmooth.contDiffAt (hS.mem_nhds hs)
    have hds : deriv Φ s ≠ 0 := (hDeriv s hs).ne'
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv Φ s) hds)
    have hLeq : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (deriv Φ s) := by
      ext
      simp [L, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]
    have hfd : HasFDerivAt Φ (L : ℝ →L[ℝ] ℝ) s := by
      rw [hLeq]
      exact (hcs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let P := hcs.toOpenPartialHomeomorph Φ hfd hn0
    refine ⟨P, hcs.mem_toOpenPartialHomeomorph_source hfd hn0,
      hcs.toOpenPartialHomeomorph_coe hfd hn0, ?_⟩
    exact hcs.to_localInverse hfd hn0
  have hOpenT : IsOpen (Φ '' S) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨P, hsP, hPcoe, _⟩ := hLocal s hs
    have hSub : P.source ∩ S ∈ 𝓝 s :=
      Filter.inter_mem (P.open_source.mem_nhds hsP) (hS.mem_nhds hs)
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hSub
    have hSubP : Metric.ball s δ ⊆ P.source := fun z hz => (hBall hz).1
    have hSubS : Metric.ball s δ ⊆ S := fun z hz => (hBall hz).2
    have hOpenImg : IsOpen (P '' Metric.ball s δ) := P.isOpen_image_of_subset_source Metric.isOpen_ball hSubP
    have hMemImg : Φ s ∈ P '' Metric.ball s δ := by
      refine ⟨s, Metric.mem_ball_self hδ, ?_⟩
      rw [hPcoe]
    refine Filter.mem_of_superset (hOpenImg.mem_nhds hMemImg) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hPcoe]
    exact ⟨z, hSubS hz, rfl⟩
  let invF : ℝ → ℝ := Function.invFunOn Φ S
  have hLeft : LeftInvOn invF Φ S := hInj.leftInvOn_invFunOn
  have hRight : RightInvOn invF Φ (Φ '' S) := SurjOn.rightInvOn_invFunOn (surjOn_image Φ S)
  have hMapsInv : MapsTo invF (Φ '' S) S := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hLeft hs]
    exact hs
  have hInvSmooth : ContDiffOn ℝ ∞ invF (Φ '' S) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨P, hsP, hPcoe, hPsymm⟩ := hLocal s hs
    have hSub : P.source ∩ S ∈ 𝓝 s :=
      Filter.inter_mem (P.open_source.mem_nhds hsP) (hS.mem_nhds hs)
    have hImgNhds : P '' (P.source ∩ S) ∈ 𝓝 (Φ s) := by
      obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hSub
      have hOpenB : IsOpen (P '' Metric.ball s δ) :=
        P.isOpen_image_of_subset_source Metric.isOpen_ball (fun z hz => (hBall hz).1)
      refine Filter.mem_of_superset (hOpenB.mem_nhds ⟨s, Metric.mem_ball_self hδ, by rw [hPcoe]⟩) ?_
      exact image_mono hBall
    have hEq : invF =ᶠ[𝓝 (Φ s)] P.symm := by
      filter_upwards [hImgNhds] with y hy
      rcases hy with ⟨z, ⟨hzP, hzS⟩, rfl⟩
      have hPz : (P : ℝ → ℝ) z = Φ z := by rw [hPcoe]
      rw [hPz, hLeft hzS]
      have hsymm := P.left_inv hzP
      rw [hPz] at hsymm
      exact hsymm.symm
    exact (hPsymm.congr_of_eventuallyEq hEq).contDiffWithinAt
  let PD : PartialDiffeomorph (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ℝ ℝ ∞ :=
    { toFun := Φ
      invFun := invF
      source := S
      target := Φ '' S
      map_source' := fun s hs => ⟨s, hs, rfl⟩
      map_target' := fun y hy => hMapsInv hy
      left_inv' := fun s hs => hLeft hs
      right_inv' := fun y hy => hRight hy
      open_source := hS
      open_target := hOpenT
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr hSmooth
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hInvSmooth }
  intro t ht
  exact PD.isLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ ht

lemma isLocalDiffeomorphAt_congr_nhds {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {E F H₁ H₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E H₁} {I₂ : ModelWithCorners ℝ F H₂}
    [ChartedSpace H₁ M] [ChartedSpace H₂ N] {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) (hfg : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I₁ I₂ ∞ g x := by
  obtain ⟨Φ, hx, heq⟩ := hf
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hfg
  let W : Set M := Φ.source ∩ U
  have hWopen : IsOpen W := Φ.open_source.inter hUopen
  have hxW : x ∈ W := ⟨hx, hxU⟩
  let OPH := Φ.toOpenPartialHomeomorph.restrOpen W hWopen
  have hSrc : OPH.source = W := by
    ext z
    simp [OPH, W]
  have hTgtSub : OPH.target ⊆ Φ.target := by
    change Φ.target ∩ Φ.symm ⁻¹' W ⊆ Φ.target
    exact inter_subset_left
  let PD : PartialDiffeomorph I₁ I₂ M N ∞ :=
    { toPartialEquiv := OPH.toPartialEquiv
      open_source := OPH.open_source
      open_target := OPH.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono (by rw [hSrc]; exact inter_subset_left)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono hTgtSub }
  refine ⟨PD, by rw [show PD.source = W from hSrc]; exact hxW, ?_⟩
  intro y hy
  have hyW : y ∈ W := by rwa [show PD.source = W from hSrc] at hy
  calc g y = f y := hUsub hyW.2
    _ = Φ y := heq hyW.1
    _ = PD y := rfl

lemma localDiffeoAt_comp {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F G H₁ H₂ H₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {I₁ : ModelWithCorners ℝ E H₁} {I₂ : ModelWithCorners ℝ F H₂} {I₃ : ModelWithCorners ℝ G H₃}
    [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H₃ P]
    {f : M → N} {g : N → P} {x : M}
    (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) (hg : IsLocalDiffeomorphAt I₂ I₃ ∞ g (f x)) :
    IsLocalDiffeomorphAt I₁ I₃ ∞ (g ∘ f) x :=
  IsLocalDiffeomorphAt.comp (K := I₃) (P := P) hf hg

end RealLocalDiffeoHelpers

section CircleTopologyAndSmoothness

lemma circle_diffeomorph_sphere1 :
    Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let toE : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if i = 0 then Complex.reCLM else Complex.imCLM)
  let ofE' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℂ) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight Complex.I
  have htoE_apply (z : ℂ) (i : Fin 2) : toE z i = if i = 0 then z.re else z.im := by
    fin_cases i <;> simp [toE]
  have hofE_apply (v : EuclideanSpace ℝ (Fin 2)) : ofE' v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
    simp [ofE', Complex.real_smul]
  have hnorm_to (z : Circle) : toE (z : ℂ) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 : Complex.normSq (z : ℂ) = 1 := by simp
      simpa [Complex.normSq_apply, sq] using h1
    simp [htoE_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hz]
  have hnorm_of (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ofE' (v : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hv : ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv2 : (v : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
      have hsq := congrArg (fun x : ℝ => x ^ 2) hv
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    rw [hofE_apply, Complex.norm_add_mul_I]
    simp [hv2]
  have hSmoothTo : ContMDiff (𝓡 1) (𝓡 1) ∞
      (Set.codRestrict (fun z : Circle => toE (z : ℂ)) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) hnorm_to) := by
    apply ContMDiff.codRestrict_sphere
    exact toE.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hSmoothOf : ContMDiff (𝓡 1) (𝓡 1) ∞
      (Set.codRestrict (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => ofE' (v : EuclideanSpace ℝ (Fin 2)))
        (sphere (0 : ℂ) 1) hnorm_of) := by
    apply ContMDiff.codRestrict_sphere
    exact ofE'.contDiff.contMDiff.comp contMDiff_coe_sphere
  refine ⟨{
    toFun := Set.codRestrict (fun z : Circle => toE (z : ℂ)) _ hnorm_to
    invFun := Set.codRestrict (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => ofE' (v : EuclideanSpace ℝ (Fin 2)))
      (sphere (0 : ℂ) 1) hnorm_of
    left_inv := fun z => by
      apply Subtype.ext
      change ofE' (toE (z : ℂ)) = (z : ℂ)
      rw [hofE_apply, htoE_apply, htoE_apply]
      simp [Complex.re_add_im]
    right_inv := fun v => by
      apply Subtype.ext
      ext i
      change toE (ofE' (v : EuclideanSpace ℝ (Fin 2))) i = (v : EuclideanSpace ℝ (Fin 2)) i
      rw [htoE_apply, hofE_apply]
      fin_cases i <;> simp
    contMDiff_toFun := hSmoothTo
    contMDiff_invFun := hSmoothOf }⟩

lemma isLocalDiffeomorph_circleExp :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ Circle.exp := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) (by simp)
  have hAtZero : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ Circle.exp 0 := by
    let U : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let V : Set Circle := {z : Circle | 0 < (z : ℂ).re}
    have hUopen : IsOpen U := isOpen_Ioo
    have hVopen : IsOpen V := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    let inv0 : Circle → ℝ := fun z => Real.arcsin (z : ℂ).im
    have hMapUV : MapsTo Circle.exp U V := by
      intro t ht
      change 0 < (Circle.exp t : ℂ).re
      rw [Circle.coe_exp, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
        Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact Real.cos_pos_of_mem_Ioo ht
    have hIm_lt_one : ∀ z ∈ V, |(z : ℂ).im| < 1 := by
      intro z hz
      change 0 < (z : ℂ).re at hz
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have h1 : Complex.normSq (z : ℂ) = 1 := by simp
        simpa [Complex.normSq_apply, sq] using h1
      rw [← sq_lt_one_iff_abs_lt_one]
      nlinarith [sq_pos_of_pos hz]
    have hMapVU : MapsTo inv0 V U := by
      intro z hz
      have habs := abs_lt.mp (hIm_lt_one z hz)
      dsimp [U, inv0]
      exact ⟨by
        have h1 := Real.arcsin_lt_arcsin (by norm_num) habs.1 habs.2.le
        simpa [Real.arcsin_neg, Real.arcsin_one] using h1,
        by
        have h2 := Real.arcsin_lt_arcsin habs.1.le habs.2 (by norm_num)
        simpa [Real.arcsin_one] using h2⟩
    have hLeft : LeftInvOn inv0 Circle.exp U := by
      intro t ht
      change Real.arcsin (Circle.exp t : ℂ).im = t
      have him : (Circle.exp t : ℂ).im = Real.sin t := by
        rw [Circle.coe_exp, Complex.exp_mul_I]
        simp [Complex.sin_ofReal_re]
      rw [him]
      exact Real.arcsin_sin ht.1.le ht.2.le
    have hRight : RightInvOn inv0 Circle.exp V := by
      intro z hz
      apply Subtype.ext
      rw [Circle.coe_exp, Complex.exp_mul_I]
      dsimp [inv0]
      have habs := abs_lt.mp (hIm_lt_one z hz)
      have hsin : Real.sin (Real.arcsin (z : ℂ).im) = (z : ℂ).im :=
        Real.sin_arcsin habs.1.le habs.2.le
      have hcos : Real.cos (Real.arcsin (z : ℂ).im) = (z : ℂ).re := by
        rw [Real.cos_arcsin]
        have hsq : 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 := by
          have h1 : Complex.normSq (z : ℂ) = 1 := by simp
          have h2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
            simpa [Complex.normSq_apply, sq] using h1
          linarith
        have hre_pos : 0 < (z : ℂ).re := hz
        rw [hsq, Real.sqrt_sq hre_pos.le]
      apply Complex.ext
      · simp [Complex.cos_ofReal_re, hcos]
      · simp [Complex.sin_ofReal_re, hsin]
    have hSmoothInv : ContMDiffOn (𝓡 1) (𝓘(ℝ, ℝ)) ∞ inv0 V := by
      intro z hz
      have habs := abs_lt.mp (hIm_lt_one z hz)
      have hArc : ContDiffAt ℝ ∞ Real.arcsin (z : ℂ).im :=
        Real.contDiffAt_arcsin habs.1.ne' habs.2.ne
      have hIm : ContMDiff (𝓡 1) (𝓘(ℝ, ℝ)) ∞ (fun w : Circle => (w : ℂ).im) :=
        Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
      exact ((contMDiffAt_iff_contDiffAt.mpr hArc).comp z (hIm z)).contMDiffWithinAt
    let PD0 : PartialDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ℝ Circle ∞ :=
      { toFun := Circle.exp
        invFun := inv0
        source := U
        target := V
        map_source' := hMapUV
        map_target' := hMapVU
        left_inv' := hLeft
        right_inv' := hRight
        open_source := hUopen
        open_target := hVopen
        contMDiffOn_toFun := contMDiff_circleExp.contMDiffOn
        contMDiffOn_invFun := hSmoothInv }
    exact PD0.isLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞
      (show (0 : ℝ) ∈ U by dsimp [U]; constructor <;> linarith [Real.pi_pos])
  intro t0
  let shiftR : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun t => t - t0
      invFun := fun t => t + t0
      left_inv := fun t => by ring
      right_inv := fun t => by ring
      contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have : LieGroup (𝓡 1) ∞ Circle := LieGroup.of_le (n := ω) (by simp)
  let mulC : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toFun := fun z => Circle.exp t0 * z
      invFun := fun z => (Circle.exp t0)⁻¹ * z
      left_inv := fun z => inv_mul_cancel_left _ z
      right_inv := fun z => mul_inv_cancel_left _ z
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  have hShifted : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ (mulC ∘ Circle.exp ∘ shiftR) t0 := by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ shiftR t0 :=
      shiftR.isLocalDiffeomorph t0
    have hst0 : shiftR t0 = 0 := sub_self t0
    have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ Circle.exp (shiftR t0) := by
      rw [hst0]; exact hAtZero
    have h3 : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ mulC (Circle.exp (shiftR t0)) :=
      mulC.isLocalDiffeomorph _
    exact localDiffeoAt_comp (localDiffeoAt_comp h1 h2) h3
  refine isLocalDiffeomorphAt_congr_nhds hShifted ?_
  filter_upwards with t
  change Circle.exp t = Circle.exp t0 * Circle.exp (t - t0)
  rw [← Circle.exp_add]
  congr 1
  ring

lemma circleExp_eq_iff (θ₁ θ₂ : ℝ) :
    Circle.exp θ₁ = Circle.exp θ₂ ↔ ∃ k : ℤ, θ₁ = θ₂ + k * (2 * Real.pi) := by
  rw [← Circle.coe_inj, Circle.coe_exp, Circle.coe_exp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : ((θ₁ : ℂ) - ((θ₂ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ)))) * Complex.I = 0 := by
      linear_combination hk
    have hzero := (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
    have hre := congrArg Complex.re hzero
    simp at hre
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

lemma int_multiple_const_on_unitInterval {f : C(I, ℝ)} {p : ℝ} (hp : p ≠ 0)
    (hf : ∀ t : I, ∃ k : ℤ, f t = k * p) : ∀ t : I, f t = f 0 := by
  let g : I → ℝ := fun t => f t / p
  have hg_cont : Continuous g := f.continuous.div_const p
  have hg_int : ∀ t : I, ∃ k : ℤ, g t = k := by
    intro t
    obtain ⟨k, hk⟩ := hf t
    exact ⟨k, by dsimp [g]; rw [hk, mul_div_cancel_right₀ _ hp]⟩
  intro t
  have hge : g t = g 0 := by
    obtain ⟨kt, hkt⟩ := hg_int t
    obtain ⟨k0, hk0⟩ := hg_int 0
    by_contra hne
    have hkne : kt ≠ k0 := by
      intro he; apply hne; rw [hkt, hk0, he]
    have hconn : IsPreconnected (range g) := by
      rw [← image_univ]
      exact isPreconnected_univ.image g hg_cont.continuousOn
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hmid : ((kt : ℝ) + 1 / 2) ∈ Icc (g t) (g 0) := by
        rw [hkt, hk0]
        constructor
        · linarith
        · have : (kt : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hlt
          linarith
      obtain ⟨s, hs⟩ := hconn.ordConnected.out (mem_range_self t) (mem_range_self (0 : I)) hmid
      obtain ⟨ks, hks⟩ := hg_int s
      rw [hks] at hs
      have h2 := congrArg (fun x : ℝ => 2 * x) hs
      norm_num [mul_add] at h2
      have hpar : (2 * ks : ℤ) = 2 * kt + 1 := by exact_mod_cast h2
      omega
    · have hmid : ((k0 : ℝ) + 1 / 2) ∈ Icc (g 0) (g t) := by
        rw [hkt, hk0]
        constructor
        · linarith
        · have : (k0 : ℝ) + 1 ≤ (kt : ℝ) := by exact_mod_cast hgt
          linarith
      obtain ⟨s, hs⟩ := hconn.ordConnected.out (mem_range_self (0 : I)) (mem_range_self t) hmid
      obtain ⟨ks, hks⟩ := hg_int s
      rw [hks] at hs
      have h2 := congrArg (fun x : ℝ => 2 * x) hs
      norm_num [mul_add] at h2
      have hpar : (2 * ks : ℤ) = 2 * k0 + 1 := by exact_mod_cast h2
      omega
  dsimp [g] at hge
  exact (div_left_inj' hp).mp hge

lemma not_retract_sphere1_through_real
    {V : Type*} [TopologicalSpace V] (hV : Nonempty (ℝ ≃ₜ V))
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, V))
    (r : C(V, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ¬ (r.comp g).Homotopic (ContinuousMap.id _) := by
  obtain ⟨eR⟩ := hV
  obtain ⟨dS⟩ := circle_diffeomorph_sphere1
  let eAC : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    AddCircle.homeomorphCircle'.trans dS.toHomeomorph
  intro hHom
  let gR : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ) :=
    ContinuousMap.comp ⟨eR.symm, eR.symm.continuous⟩ g
  let rR : C(ℝ, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    r.comp ⟨eR, eR.continuous⟩
  have hrg_eq : r.comp g = rR.comp gR := by
    ext x; simp [rR, gR]
  let c0 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := rR 0
  have hNull : (rR.comp gR).Homotopic (ContinuousMap.const _ c0) := by
    refine ⟨{
      toFun := fun p => rR ((1 - (p.1 : ℝ)) * gR p.2)
      continuous_toFun := rR.continuous.comp
        ((continuous_const.sub continuous_subtype_val).comp continuous_fst |>.mul
          (gR.continuous.comp continuous_snd))
      map_zero_left := fun x => by simp [rR, gR]
      map_one_left := fun x => by simp [c0] }⟩
  have hIdConst : (ContinuousMap.id _).Homotopic (ContinuousMap.const _ c0) :=
    hHom.symm.trans (hrg_eq ▸ hNull)
  obtain ⟨H⟩ := hIdConst
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨h2pi_pos⟩
  let q : ℝ → AddCircle (2 * Real.pi) := QuotientAddGroup.mk
  have hcov : IsCoveringMap q := AddCircle.isCoveringMap_coe (2 * Real.pi)
  let loopBase : C(I, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun t => eAC (q (2 * Real.pi * (t : ℝ))),
      eAC.continuous.comp (continuous_quotient_mk'.comp (continuous_const.mul continuous_subtype_val))⟩
  let K : C(I × I, AddCircle (2 * Real.pi)) :=
    ⟨fun p => eAC.symm (H (p.1, loopBase p.2)),
      eAC.symm.continuous.comp (H.continuous.comp (continuous_fst.prodMk (loopBase.continuous.comp continuous_snd)))⟩
  let f0 : C(I, ℝ) := ⟨fun t => 2 * Real.pi * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
  have hf0 : ∀ t : I, K (0, t) = q (f0 t) := by
    intro t
    change eAC.symm (H (0, loopBase t)) = q (2 * Real.pi * (t : ℝ))
    rw [H.apply_zero]
    simp [loopBase]
  let L := hcov.liftHomotopy K f0 hf0
  have hL_lifts : ∀ s t : I, q (L (s, t)) = K (s, t) :=
    fun s t => congrFun (hcov.liftHomotopy_lifts K f0 hf0) (s, t)
  have hL_zero : ∀ t : I, L (0, t) = f0 t :=
    fun t => hcov.liftHomotopy_zero K f0 hf0 t
  let diffS : C(I, ℝ) :=
    ⟨fun s => L (s, 1) - L (s, 0),
      (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (L.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hdiffS_mult : ∀ s : I, ∃ k : ℤ, diffS s = k * (2 * Real.pi) := by
    intro s
    have hLoop01 : loopBase 1 = loopBase 0 := by
      change eAC (q (2 * Real.pi * 1)) = eAC (q (2 * Real.pi * 0))
      rw [mul_one, mul_zero]
      congr 1
      exact AddCircle.coe_period (2 * Real.pi)
    have hq_eq : q (L (s, 1)) = q (L (s, 0)) := by
      rw [hL_lifts s 1, hL_lifts s 0]
      change eAC.symm (H (s, loopBase 1)) = eAC.symm (H (s, loopBase 0))
      rw [hLoop01]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq_eq)
    refine ⟨-k, ?_⟩
    have hk' : (-k : ℝ) * (2 * Real.pi) = -(k • (2 * Real.pi)) := by simp [zsmul_eq_mul]
    push_cast
    rw [hk', hk]
    simp [diffS]
    ring
  have hdiffS_const := int_multiple_const_on_unitInterval h2pi_pos.ne' hdiffS_mult 1
  have hdiff0 : diffS 0 = 2 * Real.pi := by
    change L (0, 1) - L (0, 0) = 2 * Real.pi
    rw [hL_zero 1, hL_zero 0]
    simp [f0]
  let diffT : C(I, ℝ) :=
    ⟨fun t => L (1, t) - L (1, 0),
      (L.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const⟩
  have hdiffT_mult : ∀ t : I, ∃ k : ℤ, diffT t = k * (2 * Real.pi) := by
    intro t
    have hq_eq : q (L (1, t)) = q (L (1, 0)) := by
      rw [hL_lifts 1 t, hL_lifts 1 0]
      change eAC.symm (H (1, loopBase t)) = eAC.symm (H (1, loopBase 0))
      simp only [H.apply_one, ContinuousMap.const_apply]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq_eq)
    refine ⟨-k, ?_⟩
    have hk' : (-k : ℝ) * (2 * Real.pi) = -(k • (2 * Real.pi)) := by simp [zsmul_eq_mul]
    push_cast
    rw [hk', hk]
    simp [diffT]
    ring
  have hdiff1 : diffS 1 = 0 := by
    have h1 := int_multiple_const_on_unitInterval h2pi_pos.ne' hdiffT_mult 1
    simpa [diffS, diffT] using h1
  linarith

lemma diffeomorph_sphere1_of_periodic
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {P : ℝ → N} {L : ℝ} (hL : 0 < L)
    (hSurj : Function.Surjective P)
    (hLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ P)
    (hPer : ∀ t₁ t₂ : ℝ, P t₁ = P t₂ ↔ ∃ k : ℤ, t₁ = t₂ + k * L) :
    Nonempty (N ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let c : ℝ := L / (2 * Real.pi)
  have hc : 0 < c := div_pos hL h2pi
  let scale : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun θ => c * θ
      invFun := fun t => c⁻¹ * t
      left_inv := fun θ => by field_simp [hc.ne']
      right_inv := fun t => by field_simp [hc.ne']
      contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  let Q : ℝ → N := P ∘ scale
  have hQ_surj : Function.Surjective Q := hSurj.comp scale.surjective
  have hQ_loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ Q :=
    fun θ => localDiffeoAt_comp (scale.isLocalDiffeomorph θ) (hLoc (scale θ))
  have hQ_eq : ∀ θ₁ θ₂ : ℝ, Q θ₁ = Q θ₂ ↔ Circle.exp θ₁ = Circle.exp θ₂ := by
    intro θ₁ θ₂
    rw [circleExp_eq_iff]
    dsimp [Q, scale]
    rw [hPer]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk' : c * θ₁ = c * (θ₂ + k * (2 * Real.pi)) := by
        calc c * θ₁ = c * θ₂ + k * L := hk
          _ = c * θ₂ + k * (c * (2 * Real.pi)) := by
            have : c * (2 * Real.pi) = L := div_mul_cancel₀ L h2pi.ne'
            rw [this]
          _ = c * (θ₂ + k * (2 * Real.pi)) := by ring
      exact mul_left_cancel₀ hc.ne' hk'
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      have : c * (2 * Real.pi) = L := div_mul_cancel₀ L h2pi.ne'
      calc c * (θ₂ + k * (2 * Real.pi)) = c * θ₂ + k * (c * (2 * Real.pi)) := by ring
        _ = c * θ₂ + k * L := by rw [this]
  let sec : Circle → ℝ := Function.surjInv Circle.exp_surjective
  have hsec : ∀ z : Circle, Circle.exp (sec z) = z := Function.rightInverse_surjInv Circle.exp_surjective
  let p : Circle → N := fun z => Q (sec z)
  have hp_comp : ∀ θ : ℝ, p (Circle.exp θ) = Q θ := by
    intro θ
    dsimp [p]
    exact (hQ_eq (sec (Circle.exp θ)) θ).mpr (hsec (Circle.exp θ))
  have hp_inj : Function.Injective p := by
    intro z₁ z₂ hz
    have h1 := (hQ_eq (sec z₁) (sec z₂)).mp hz
    rwa [hsec z₁, hsec z₂] at h1
  have hp_surj : Function.Surjective p := by
    intro y
    obtain ⟨θ, rfl⟩ := hQ_surj y
    exact ⟨Circle.exp θ, hp_comp θ⟩
  have hp_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ p := by
    intro z
    let θ := sec z
    have hce := isLocalDiffeomorph_circleExp θ
    have hi := hce.localInverse_left_inv hce.localInverse_mem_target
    have hEqQ : p ∘ Circle.exp = Q := funext hp_comp
    have hQat : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ (p ∘ Circle.exp) θ := by
      rw [hEqQ]; exact (hQ_loc θ).contMDiffAt
    have hcomp := (hQat.comp_of_eq hce.localInverse_contMDiffAt hi).congr_of_eventuallyEq
      (by filter_upwards [hce.localInverse_eventuallyEq_right] with w hw; exact congrArg p hw.symm)
    simpa [θ, hsec z] using hcomp
  let invP : N → Circle := Function.surjInv hp_surj
  have hRightP : Function.RightInverse invP p := Function.rightInverse_surjInv hp_surj
  have hLeftP : Function.LeftInverse invP p := fun z => hp_inj (hRightP (p z))
  have hinv_comp : ∀ θ : ℝ, invP (Q θ) = Circle.exp θ := by
    intro θ
    rw [← hp_comp θ, hLeftP]
  have hinv_smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ invP := by
    intro y
    obtain ⟨θ, rfl⟩ := hQ_surj y
    have hqe := hQ_loc θ
    have hi := hqe.localInverse_left_inv hqe.localInverse_mem_target
    have hEqE : invP ∘ Q = Circle.exp := funext hinv_comp
    have hEat : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ (invP ∘ Q) θ := by
      rw [hEqE]
      have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
      exact contMDiff_circleExp.contMDiffAt
    exact (hEat.comp_of_eq hqe.localInverse_contMDiffAt hi).congr_of_eventuallyEq
      (by filter_upwards [hqe.localInverse_eventuallyEq_right] with w hw; exact congrArg invP hw.symm)
  let dCircleN : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ N :=
    { toFun := p
      invFun := invP
      left_inv := hLeftP
      right_inv := hRightP
      contMDiff_toFun := hp_smooth
      contMDiff_invFun := hinv_smooth }
  obtain ⟨dCS⟩ := circle_diffeomorph_sphere1
  exact ⟨dCircleN.symm.trans dCS⟩

lemma exists_line_chart_through
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    [IsManifold (𝓡 1) ∞ N] (x : N) :
    ∃ f : ℝ → N, Function.Injective f ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f ∧ x ∈ range f := by
  let c := chartAt (EuclideanSpace ℝ (Fin 1)) x
  have hx_src : x ∈ c.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x
  have hcx_tgt : c x ∈ c.target := c.map_source hx_src
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp c.open_target (c x) hcx_tgt
  let squash : ℝ → ℝ := fun t => t / Real.sqrt (1 + t ^ 2)
  have hsq_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have hsqrt_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + t ^ 2) := fun t => Real.sqrt_pos.mpr (hsq_pos t)
  have hsquash_smooth : ContDiff ℝ ∞ squash :=
    contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => (hsq_pos t).ne')
      fun t => (hsqrt_pos t).ne'
  have hsquash_deriv : ∀ t : ℝ, HasDerivAt squash (1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
    intro t
    have hd_num : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hd_inner : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).pow 2 |>.const_add 1
    have hd_sqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2))
        ((2 * t) / (2 * Real.sqrt (1 + t ^ 2))) t :=
      hd_inner.sqrt (hsq_pos t).ne'
    have hq := hd_num.div hd_sqrt (hsqrt_pos t).ne'
    refine hq.congr_deriv ?_
    symm
    have hsq_eq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hsq_pos t).le
    have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (hsqrt_pos t).ne'
    have h1_ne : 1 + t ^ 2 ≠ 0 := (hsq_pos t).ne'
    have h2s_ne : 2 * Real.sqrt (1 + t ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hs_ne
    rw [div_eq_div_iff (mul_ne_zero h1_ne hs_ne) (pow_ne_zero 2 hs_ne)]
    rw [hsq_eq]
    field_simp [h2s_ne, hs_ne]
    linarith [hsq_eq]
  have hsquash_deriv_pos : ∀ t : ℝ, 0 < deriv squash t := by
    intro t
    rw [(hsquash_deriv t).deriv]
    exact div_pos one_pos (mul_pos (hsq_pos t) (hsqrt_pos t))
  have hsquash_mono : StrictMono squash :=
    strictMono_of_deriv_pos hsquash_deriv_pos
  have hsquash_abs : ∀ t : ℝ, |squash t| < 1 := by
    intro t
    have h1 : |t| < Real.sqrt (1 + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
    dsimp [squash]
    rw [abs_div, abs_of_pos (hsqrt_pos t), div_lt_one (hsqrt_pos t)]
    exact h1
  let u0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu0_norm : ‖u0‖ = 1 := by simp [u0]
  let e1 : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearMap := LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 1)) u0
      invFun := fun v => v 0
      left_inv := fun s => by simp [u0]
      right_inv := fun v => by
        ext i; fin_cases i; simp [u0]
      continuous_toFun := (ContinuousLinearMap.toSpanSingleton ℝ u0).continuous
      continuous_invFun := (EuclideanSpace.proj (0 : Fin 1)).continuous }
  have he1_norm : ∀ s : ℝ, ‖e1 s‖ = |s| := by
    intro s
    change ‖s • u0‖ = |s|
    rw [norm_smul, Real.norm_eq_abs, hu0_norm, mul_one]
  let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => c x + e1 (r * squash t)
  have hg_mem_ball : ∀ t : ℝ, g t ∈ Metric.ball (c x) r := by
    intro t
    rw [Metric.mem_ball, dist_self_add_left, he1_norm, abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (hsquash_abs t)
  have hg_mem_tgt : ∀ t : ℝ, g t ∈ c.target := fun t => hBall (hg_mem_ball t)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ hg12
    have h1 : e1 (r * squash t₁) = e1 (r * squash t₂) := add_left_cancel hg12
    have h2 : r * squash t₁ = r * squash t₂ := e1.injective h1
    exact hsquash_mono.injective (mul_left_cancel₀ hr.ne' h2)
  have hg_loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g := by
    have hr_squash_loc : ∀ t ∈ (univ : Set ℝ),
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s => r * squash s) t := by
      apply partialDiffeomorph_of_strictMonoOn isOpen_univ
      · exact (contDiff_const.mul hsquash_smooth).contDiffOn
      · exact fun a _ b _ hab => mul_lt_mul_of_pos_left (hsquash_mono hab) hr
      · intro t _
        have hd : HasDerivAt (fun s => r * squash s) (r * (1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)))) t :=
          (hsquash_deriv t).const_mul r
        rw [hd.deriv]
        exact mul_pos hr (div_pos one_pos (mul_pos (hsq_pos t) (hsqrt_pos t)))
    let dE1 : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓡 1⟯ EuclideanSpace ℝ (Fin 1) :=
      { toEquiv := e1.toEquiv
        contMDiff_toFun := contMDiff_iff_contDiff.mpr e1.contDiff
        contMDiff_invFun := contMDiff_iff_contDiff.mpr e1.symm.contDiff }
    let addCx : EuclideanSpace ℝ (Fin 1) ≃ₘ⟮𝓡 1, 𝓡 1⟯ EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun v => c x + v
        invFun := fun v => v - c x
        left_inv := fun v => add_sub_cancel_left (c x) v
        right_inv := fun v => add_sub_cancel (c x) v
        contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
        contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const) }
    intro t
    exact localDiffeoAt_comp
      (localDiffeoAt_comp (hr_squash_loc t (mem_univ t)) (dE1.isLocalDiffeomorph _))
      (addCx.isLocalDiffeomorph _)
  have hc_mem : c ∈ maximalAtlas (𝓡 1) ∞ N :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanSpace ℝ (Fin 1)) x)
  let cPD : PartialDiffeomorph (𝓡 1) (𝓡 1) N (EuclideanSpace ℝ (Fin 1)) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc_mem
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc_mem }
  let f : ℝ → N := fun t => c.symm (g t)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t₁ t₂ hf12
    have h1 : c (c.symm (g t₁)) = c (c.symm (g t₂)) := congrArg c hf12
    rw [c.right_inv (hg_mem_tgt t₁), c.right_inv (hg_mem_tgt t₂)] at h1
    exact hg_inj h1
  · intro t
    exact localDiffeoAt_comp (hg_loc t)
      (cPD.symm.isLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (hg_mem_tgt t))
  · refine ⟨0, ?_⟩
    dsimp [f, g, squash]
    simp [c.left_inv hx_src]

end CircleTopologyAndSmoothness

section OpenOrdConnectedAndTransitions

lemma ordConnected_convex {K : Set ℝ} (hK : K.OrdConnected) : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hb1 : b = 1 - a := by linarith
  subst hb1
  rcases le_total x y with hxy | hyx
  · exact hK.out hx hy ⟨by nlinarith, by nlinarith⟩
  · exact hK.out hy hx ⟨by nlinarith, by nlinarith⟩

lemma open_ordConnected_csInf_notMem {K : Set ℝ} (hOpen : IsOpen K) (hBdd : BddBelow K) :
    sInf K ∉ K := by
  intro hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen (sInf K) hmem
  have hlt : sInf K - δ / 2 ∈ K := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : sInf K - δ / 2 - sInf K = -(δ / 2) := by ring
    rw [hsub, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hle : sInf K ≤ sInf K - δ / 2 := csInf_le hBdd hlt
  linarith

lemma open_ordConnected_csSup_notMem {K : Set ℝ} (hOpen : IsOpen K) (hBdd : BddAbove K) :
    sSup K ∉ K := by
  intro hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen (sSup K) hmem
  have hgt : sSup K + δ / 2 ∈ K := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : sSup K + δ / 2 - sSup K = δ / 2 := by ring
    rw [hsub, abs_of_pos (half_pos hδ)]
    linarith
  have hge : sSup K + δ / 2 ≤ sSup K := le_csSup hBdd hgt
  linarith

lemma open_ordConnected_eq_Ioi {K : Set ℝ} (hNE : K.Nonempty) (hOpen : IsOpen K)
    (hOrd : K.OrdConnected) (hBelow : BddBelow K) (hNotAbove : ¬ BddAbove K) :
    K = Ioi (sInf K) := by
  have ha_not : sInf K ∉ K := open_ordConnected_csInf_notMem hOpen hBelow
  ext x
  constructor
  · intro hx
    exact lt_of_le_of_ne (csInf_le hBelow hx) (fun h => ha_not (h ▸ hx))
  · intro hax
    obtain ⟨y, hyK, hyx⟩ := exists_lt_of_csInf_lt hNE hax
    obtain ⟨z, hzK, hxz⟩ := not_bddAbove_iff.mp hNotAbove x
    exact hOrd.out hyK hzK ⟨hyx.le, hxz.le⟩

lemma open_ordConnected_eq_Iio {K : Set ℝ} (hNE : K.Nonempty) (hOpen : IsOpen K)
    (hOrd : K.OrdConnected) (hNotBelow : ¬ BddBelow K) (hAbove : BddAbove K) :
    K = Iio (sSup K) := by
  have hb_not : sSup K ∉ K := open_ordConnected_csSup_notMem hOpen hAbove
  ext x
  constructor
  · intro hx
    exact lt_of_le_of_ne (le_csSup hAbove hx) (fun h => hb_not (h.symm ▸ hx))
  · intro hxb
    obtain ⟨y, hyK, hyx⟩ := not_bddBelow_iff.mp hNotBelow x
    obtain ⟨z, hzK, hxz⟩ := exists_lt_of_lt_csSup hNE hxb
    exact hOrd.out hyK hzK ⟨hyx.le, hxz.le⟩

lemma open_ordConnected_eq_univ {K : Set ℝ} (hOrd : K.OrdConnected)
    (hNotBelow : ¬ BddBelow K) (hNotAbove : ¬ BddAbove K) :
    K = univ := by
  ext x
  simp only [mem_univ, iff_true]
  obtain ⟨y, hyK, hyx⟩ := not_bddBelow_iff.mp hNotBelow x
  obtain ⟨z, hzK, hxz⟩ := not_bddAbove_iff.mp hNotAbove x
  exact hOrd.out hyK hzK ⟨hyx.le, hxz.le⟩

lemma component_closure_disjoint_open {U : Set ℝ} (hU : IsOpen U) {t0 : ℝ} (ht0 : t0 ∈ U)
    {x : ℝ} (hx_cl : x ∈ closure (connectedComponentIn U t0)) (hx_not : x ∉ connectedComponentIn U t0) :
    x ∉ U := by
  intro hxU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨y, hyK, hyB⟩ := Metric.mem_closure_iff.mp hx_cl δ hδ
  rw [dist_comm] at hyB
  have hBconn : IsPreconnected (Metric.ball x δ) := (convex_ball x δ).isPreconnected
  have hSub : connectedComponentIn U t0 ∪ Metric.ball x δ ⊆ U :=
    union_subset (connectedComponentIn_subset U t0) hball
  have hUnionConn : IsPreconnected (connectedComponentIn U t0 ∪ Metric.ball x δ) :=
    isPreconnected_connectedComponentIn.union y hyK hyB hBconn
  have hSubK : connectedComponentIn U t0 ∪ Metric.ball x δ ⊆ connectedComponentIn U t0 :=
    hUnionConn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn ht0)) hSub
  exact hx_not (hSubK (Or.inr (Metric.mem_ball_self hδ)))

lemma line_chart_homeomorph_range {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f : ℝ → N}
    (hInj : Function.Injective f) (hLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f) :
    Nonempty (ℝ ≃ₜ range f) := by
  have hCont : Continuous f := hLoc.contMDiff.continuous
  have hOpenMap : IsOpenMap f := hLoc.isOpenMap
  let invR : range f → ℝ := fun y => Function.invFun f y.1
  have hLeft : Function.LeftInverse invR (rangeFactorization f) := by
    intro t
    dsimp [invR, rangeFactorization]
    exact Function.leftInverse_invFun hInj t
  have hRight : Function.RightInverse invR (rangeFactorization f) := by
    rintro ⟨_, ⟨t, rfl⟩⟩
    apply Subtype.ext
    dsimp [invR, rangeFactorization]
    rw [Function.leftInverse_invFun hInj t]
  have hInvCont : Continuous invR := by
    rw [continuous_def]
    intro W hW
    have hEq : invR ⁻¹' W = (Subtype.val : range f → N) ⁻¹' (f '' W) := by
      ext ⟨_, ⟨t, rfl⟩⟩
      simp only [mem_preimage, invR, Function.leftInverse_invFun hInj t]
      exact ⟨fun ht => ⟨t, ht, rfl⟩, fun ⟨s, hs, hsf⟩ => hInj hsf ▸ hs⟩
    rw [hEq]
    exact (hOpenMap W hW).preimage continuous_subtype_val
  exact ⟨{
    toFun := rangeFactorization f
    invFun := invR
    left_inv := hLeft
    right_inv := hRight
    continuous_toFun := hCont.rangeFactorization
    continuous_invFun := hInvCont }⟩

lemma transition_localDiffeo_and_deriv {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgInj : Function.Injective g) (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g) :
    let U := f ⁻¹' range g
    let V := g ⁻¹' range f
    let φ := fun t => Function.invFun g (f t)
    let ψ := fun s => Function.invFun f (g s)
    IsOpen U ∧ IsOpen V ∧
    (∀ t ∈ U, g (φ t) = f t ∧ φ t ∈ V ∧ ψ (φ t) = t) ∧
    (∀ s ∈ V, f (ψ s) = g s ∧ ψ s ∈ U ∧ φ (ψ s) = s) ∧
    InjOn φ U ∧
    (∀ t ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ φ t ∧
      ContDiffAt ℝ ∞ φ t ∧ deriv φ t ≠ 0) := by
  intro U V φ ψ
  have hU : IsOpen U := hgLoc.isOpen_range.preimage hfLoc.contMDiff.continuous
  have hV : IsOpen V := hfLoc.isOpen_range.preimage hgLoc.contMDiff.continuous
  have hUprop : ∀ t ∈ U, g (φ t) = f t ∧ φ t ∈ V ∧ ψ (φ t) = t := by
    intro t ht
    have hgf : g (φ t) = f t := Function.invFun_eq ht
    have hφV : φ t ∈ V := by change g (φ t) ∈ range f; rw [hgf]; exact mem_range_self t
    have hψφ : ψ (φ t) = t := by
      dsimp [ψ]; rw [hgf]; exact Function.leftInverse_invFun hfInj t
    exact ⟨hgf, hφV, hψφ⟩
  have hVprop : ∀ s ∈ V, f (ψ s) = g s ∧ ψ s ∈ U ∧ φ (ψ s) = s := by
    intro s hs
    have hfg : f (ψ s) = g s := Function.invFun_eq hs
    have hψU : ψ s ∈ U := by change f (ψ s) ∈ range g; rw [hfg]; exact mem_range_self s
    have hφψ : φ (ψ s) = s := by
      dsimp [φ]; rw [hfg]; exact Function.leftInverse_invFun hgInj s
    exact ⟨hfg, hψU, hφψ⟩
  have hInj : InjOn φ U := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [← (hUprop t₁ ht₁).2.2, ← (hUprop t₂ ht₂).2.2, heq]
  have hLoc_φ : ∀ t ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ φ t := by
    intro t ht
    have hgf := (hUprop t ht).1
    let gloc := hgLoc (φ t)
    have hMemSrc : f t ∈ gloc.localInverse.source := by
      rw [← hgf]; exact gloc.localInverse_mem_source
    have hInvLoc : IsLocalDiffeomorphAt (𝓡 1) (𝓘(ℝ, ℝ)) ∞ gloc.localInverse (f t) := by
      simpa [hgf] using gloc.localInverse_isLocalDiffeomorphAt
    have hComp := localDiffeoAt_comp (hfLoc t) hInvLoc
    refine isLocalDiffeomorphAt_congr_nhds hComp ?_
    have hNhds : f ⁻¹' gloc.localInverse.source ∈ 𝓝 t :=
      (gloc.localInverse_open_source.preimage hfLoc.contMDiff.continuous).mem_nhds hMemSrc
    filter_upwards [hNhds] with z hz
    dsimp [φ]
    have hgz : g (gloc.localInverse (f z)) = f z := gloc.localInverse_right_inv hz
    calc Function.invFun g (f z) = Function.invFun g (g (gloc.localInverse (f z))) := by rw [hgz]
      _ = gloc.localInverse (f z) := Function.leftInverse_invFun hgInj _
  have hLoc_ψ : ∀ s ∈ V, ContDiffAt ℝ ∞ ψ s := by
    intro s hs
    have hfg := (hVprop s hs).1
    let floc := hfLoc (ψ s)
    have hMemSrc : g s ∈ floc.localInverse.source := by
      rw [← hfg]; exact floc.localInverse_mem_source
    have hInvLoc : IsLocalDiffeomorphAt (𝓡 1) (𝓘(ℝ, ℝ)) ∞ floc.localInverse (g s) := by
      simpa [hfg] using floc.localInverse_isLocalDiffeomorphAt
    have hComp := localDiffeoAt_comp (hgLoc s) hInvLoc
    have hCongr : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ ψ s := by
      refine isLocalDiffeomorphAt_congr_nhds hComp ?_
      have hNhds : g ⁻¹' floc.localInverse.source ∈ 𝓝 s :=
        (floc.localInverse_open_source.preimage hgLoc.contMDiff.continuous).mem_nhds hMemSrc
      filter_upwards [hNhds] with w hw
      dsimp [ψ]
      have hfw : f (floc.localInverse (g w)) = g w := floc.localInverse_right_inv hw
      calc Function.invFun f (g w) = Function.invFun f (f (floc.localInverse (g w))) := by rw [hfw]
        _ = floc.localInverse (g w) := Function.leftInverse_invFun hfInj _
    exact contMDiffAt_iff_contDiffAt.mp hCongr.contMDiffAt
  refine ⟨hU, hV, hUprop, hVprop, hInj, fun t ht => ?_⟩
  have h1 := hLoc_φ t ht
  have h2 : ContDiffAt ℝ ∞ φ t := contMDiffAt_iff_contDiffAt.mp h1.contMDiffAt
  refine ⟨h1, h2, ?_⟩
  have hψc : ContDiffAt ℝ ∞ ψ (φ t) := hLoc_ψ (φ t) (hUprop t ht).2.1
  have hd_comp : HasDerivAt (ψ ∘ φ) (deriv ψ (φ t) * deriv φ t) t :=
    (hψc.differentiableAt (by simp)).hasDerivAt.comp t (h2.differentiableAt (by simp)).hasDerivAt
  have hev : ψ ∘ φ =ᶠ[𝓝 t] id := by
    filter_upwards [hU.mem_nhds ht] with z hz
    exact (hUprop z hz).2.2
  have hd_id : HasDerivAt (ψ ∘ φ) 1 t := (hasDerivAt_id t).congr_of_eventuallyEq hev
  have hmul : deriv ψ (φ t) * deriv φ t = 1 := hd_comp.unique hd_id
  intro hz0
  rw [hz0, mul_zero] at hmul
  exact zero_ne_one hmul

lemma deriv_sign_on_ordConnected_open {K : Set ℝ} (hOpen : IsOpen K) (hConn : IsPreconnected K)
    {φ : ℝ → ℝ} (hSmooth : ContDiffOn ℝ ∞ φ K) (hNe : ∀ t ∈ K, deriv φ t ≠ 0) :
    (∀ t ∈ K, 0 < deriv φ t) ∨ (∀ t ∈ K, deriv φ t < 0) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · exact Or.inl (fun t ht => False.elim ht)
  have hContD : ContinuousOn (deriv φ) K :=
    hSmooth.continuousOn_deriv_of_isOpen hOpen (by simp)
  have hImgConn : IsPreconnected (deriv φ '' K) := hConn.image (deriv φ) hContD
  rcases lt_trichotomy (deriv φ t0) 0 with hneg0 | hzero0 | hpos0
  · refine Or.inr (fun t ht => ?_)
    rcases lt_trichotomy (deriv φ t) 0 with hlt | h0 | hgt
    · exact hlt
    · exact False.elim (hNe t ht h0)
    · have h0mem : (0 : ℝ) ∈ Icc (deriv φ t0) (deriv φ t) := ⟨hneg0.le, hgt.le⟩
      obtain ⟨s, hsK, hs0⟩ := hImgConn.ordConnected.out ⟨t0, ht0, rfl⟩ ⟨t, ht, rfl⟩ h0mem
      exact False.elim (hNe s hsK hs0)
  · exact False.elim (hNe t0 ht0 hzero0)
  · refine Or.inl (fun t ht => ?_)
    rcases lt_trichotomy (deriv φ t) 0 with hlt | h0 | hgt
    · have h0mem : (0 : ℝ) ∈ Icc (deriv φ t) (deriv φ t0) := ⟨hlt.le, hpos0.le⟩
      obtain ⟨s, hsK, hs0⟩ := hImgConn.ordConnected.out ⟨t, ht, rfl⟩ ⟨t0, ht0, rfl⟩ h0mem
      exact False.elim (hNe s hsK hs0)
    · exact False.elim (hNe t ht h0)
    · exact hgt

lemma strictMono_boundary_unbounded {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgInj : Function.Injective g) (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g)
    {t0 : ℝ} (ht0 : t0 ∈ f ⁻¹' range g)
    (hMono : StrictMonoOn (fun t => Function.invFun g (f t)) (connectedComponentIn (f ⁻¹' range g) t0)) :
    let U := f ⁻¹' range g
    let K := connectedComponentIn U t0
    let φ := fun t => Function.invFun g (f t)
    (BddAbove K → sSup K ∉ U ∧ ¬ BddAbove (φ '' K)) ∧
    (BddBelow K → sInf K ∉ U ∧ ¬ BddBelow (φ '' K)) := by
  intro U K φ
  obtain ⟨hU, _, hUprop, _, _, _⟩ := transition_localDiffeo_and_deriv hfInj hfLoc hgInj hgLoc
  have ht0K : t0 ∈ K := mem_connectedComponentIn ht0
  have hKopen : IsOpen K := hU.connectedComponentIn
  have hKord : K.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hfCont : Continuous f := hfLoc.contMDiff.continuous
  have hgCont : Continuous g := hgLoc.contMDiff.continuous
  constructor
  · intro hAbove
    have hb_notK : sSup K ∉ K := open_ordConnected_csSup_notMem hKopen hAbove
    have hb_cl : sSup K ∈ closure K := csSup_mem_closure ⟨t0, ht0K⟩ hAbove
    have hb_notU : sSup K ∉ U := component_closure_disjoint_open hU ht0 hb_cl hb_notK
    refine ⟨hb_notU, fun hPhiAbove => ?_⟩
    let b := sSup K
    let d := sSup (φ '' K)
    have ht0_lt_b : t0 < b := lt_of_le_of_ne (le_csSup hAbove ht0K) (fun h => by
      change b ∉ K at hb_notK; exact hb_notK (h ▸ ht0K))
    let seq : ℕ → ℝ := fun n => max t0 (b - 1 / ((n : ℝ) + 1))
    have hseq_lt_b : ∀ n, seq n < b := by
      intro n
      dsimp [seq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact max_lt ht0_lt_b (by linarith)
    have hseq_memK : ∀ n, seq n ∈ K := by
      intro n
      obtain ⟨z, hzK, hlt⟩ := exists_lt_of_lt_csSup ⟨t0, ht0K⟩ (hseq_lt_b n)
      exact hKord.out ht0K hzK ⟨le_max_left _ _, hlt.le⟩
    have hseq_tend : Tendsto seq atTop (𝓝 b) := by
      have hsub : Tendsto (fun n : ℕ => b - 1 / ((n : ℝ) + 1)) atTop (𝓝 (b - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hsub
      have htend_max : Tendsto (fun n : ℕ => max t0 (b - 1 / ((n : ℝ) + 1))) atTop (𝓝 (max t0 b)) :=
        tendsto_const_nhds.max hsub
      rwa [max_eq_right ht0_lt_b.le] at htend_max
    have hphi_tend : Tendsto (φ ∘ seq) atTop (𝓝 d) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hd_lt : d - ε < d := by linarith
      obtain ⟨_, ⟨s, hsK, rfl⟩, hs_gt⟩ := exists_lt_of_lt_csSup (Nonempty.image φ ⟨t0, ht0K⟩) hd_lt
      have hs_lt_b : s < b := lt_of_le_of_ne (le_csSup hAbove hsK) (fun h => by
        change b ∉ K at hb_notK; exact hb_notK (h ▸ hsK))
      have hev : ∀ᶠ n in atTop, s < seq n := hseq_tend.eventually (eventually_gt_nhds hs_lt_b)
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
      refine ⟨N0, fun n hn => ?_⟩
      have hlt_phi : φ s < φ (seq n) := hMono hsK (hseq_memK n) (hN0 n hn)
      have hle_d : φ (seq n) ≤ d := le_csSup hPhiAbove ⟨seq n, hseq_memK n, rfl⟩
      change dist (φ (seq n)) d < ε
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hf_tend1 : Tendsto (f ∘ seq) atTop (𝓝 (f b)) := hfCont.continuousAt.tendsto.comp hseq_tend
    have hf_tend2 : Tendsto (f ∘ seq) atTop (𝓝 (g d)) := by
      have hEq : f ∘ seq = g ∘ φ ∘ seq := funext fun n => ((hUprop (seq n) (connectedComponentIn_subset U t0 (hseq_memK n))).1).symm
      rw [hEq]
      exact hgCont.continuousAt.tendsto.comp hphi_tend
    have hfb_eq : f b = g d := tendsto_nhds_unique hf_tend1 hf_tend2
    exact hb_notU ⟨d, hfb_eq.symm⟩
  · intro hBelow
    have ha_notK : sInf K ∉ K := open_ordConnected_csInf_notMem hKopen hBelow
    have ha_cl : sInf K ∈ closure K := csInf_mem_closure ⟨t0, ht0K⟩ hBelow
    have ha_notU : sInf K ∉ U := component_closure_disjoint_open hU ht0 ha_cl ha_notK
    refine ⟨ha_notU, fun hPhiBelow => ?_⟩
    let a := sInf K
    let c := sInf (φ '' K)
    have ha_lt_t0 : a < t0 := lt_of_le_of_ne (csInf_le hBelow ht0K) (fun h => by
      change a ∉ K at ha_notK; exact ha_notK (h.symm ▸ ht0K))
    let seq : ℕ → ℝ := fun n => min t0 (a + 1 / ((n : ℝ) + 1))
    have ha_lt_seq : ∀ n, a < seq n := by
      intro n
      dsimp [seq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_min ha_lt_t0 (by linarith)
    have hseq_memK : ∀ n, seq n ∈ K := by
      intro n
      obtain ⟨z, hzK, hlt⟩ := exists_lt_of_csInf_lt ⟨t0, ht0K⟩ (ha_lt_seq n)
      exact hKord.out hzK ht0K ⟨hlt.le, min_le_left _ _⟩
    have hseq_tend : Tendsto seq atTop (𝓝 a) := by
      have hadd : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hadd
      have htend_min : Tendsto (fun n : ℕ => min t0 (a + 1 / ((n : ℝ) + 1))) atTop (𝓝 (min t0 a)) :=
        tendsto_const_nhds.min hadd
      rwa [min_eq_right ha_lt_t0.le] at htend_min
    have hphi_tend : Tendsto (φ ∘ seq) atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hc_gt : c < c + ε := by linarith
      obtain ⟨_, ⟨s, hsK, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt (Nonempty.image φ ⟨t0, ht0K⟩) hc_gt
      have ha_lt_s : a < s := lt_of_le_of_ne (csInf_le hBelow hsK) (fun h => by
        change a ∉ K at ha_notK; exact ha_notK (h.symm ▸ hsK))
      have hev : ∀ᶠ n in atTop, seq n < s := hseq_tend.eventually (eventually_lt_nhds ha_lt_s)
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
      refine ⟨N0, fun n hn => ?_⟩
      have hlt_phi : φ (seq n) < φ s := hMono (hseq_memK n) hsK (hN0 n hn)
      have hge_c : c ≤ φ (seq n) := csInf_le hPhiBelow ⟨seq n, hseq_memK n, rfl⟩
      change dist (φ (seq n)) c < ε
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hf_tend1 : Tendsto (f ∘ seq) atTop (𝓝 (f a)) := hfCont.continuousAt.tendsto.comp hseq_tend
    have hf_tend2 : Tendsto (f ∘ seq) atTop (𝓝 (g c)) := by
      have hEq : f ∘ seq = g ∘ φ ∘ seq := funext fun n => ((hUprop (seq n) (connectedComponentIn_subset U t0 (hseq_memK n))).1).symm
      rw [hEq]
      exact hgCont.continuousAt.tendsto.comp hphi_tend
    have hfa_eq : f a = g c := tendsto_nhds_unique hf_tend1 hf_tend2
    exact ha_notU ⟨c, hfa_eq.symm⟩

lemma ray_image_csSup_not_in_V {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g)
    {α : ℝ} (hSub : Ioi α ⊆ f ⁻¹' range g)
    (hMono : StrictMonoOn (fun t => Function.invFun g (f t)) (Ioi α))
    (hBdd : BddAbove ((fun t => Function.invFun g (f t)) '' Ioi α)) :
    sSup ((fun t => Function.invFun g (f t)) '' Ioi α) ∉ g ⁻¹' range f := by
  let φ := fun t => Function.invFun g (f t)
  let δ₁ := sSup (φ '' Ioi α)
  rintro ⟨tStar, htStar⟩
  let seq : ℕ → ℝ := fun n => max (α + 1) (n : ℝ)
  have hseq_mem : ∀ n, seq n ∈ Ioi α := fun n => mem_Ioi.mpr (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hphi_tend : Tendsto (φ ∘ seq) atTop (𝓝 δ₁) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨s, hs, rfl⟩, hs_gt⟩ := exists_lt_of_lt_csSup
      (Nonempty.image φ ⟨α + 1, mem_Ioi.mpr (by linarith)⟩) (by linarith : δ₁ - ε < δ₁)
    obtain ⟨N0, hN0⟩ := exists_nat_gt s
    refine ⟨N0, fun n hn => ?_⟩
    have hs_lt_seq : s < seq n := by
      have : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact lt_of_lt_of_le (lt_of_lt_of_le hN0 this) (le_max_right _ _)
    have hlt_phi : φ s < φ (seq n) := hMono hs (hseq_mem n) hs_lt_seq
    have hle_d : φ (seq n) ≤ δ₁ := le_csSup hBdd ⟨seq n, hseq_mem n, rfl⟩
    change dist (φ (seq n)) δ₁ < ε
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have hf_tend : Tendsto (f ∘ seq) atTop (𝓝 (f tStar)) := by
    have hEq : f ∘ seq = g ∘ φ ∘ seq := funext fun n => (Function.invFun_eq (hSub (hseq_mem n))).symm
    rw [hEq, htStar]
    exact hgLoc.contMDiff.continuous.continuousAt.tendsto.comp hphi_tend
  have hOpenImg : IsOpen (f '' Ioo (tStar - 1) (tStar + 1)) :=
    hfLoc.isOpenMap _ isOpen_Ioo
  have hMemImg : f tStar ∈ f '' Ioo (tStar - 1) (tStar + 1) :=
    ⟨tStar, ⟨by linarith, by linarith⟩, rfl⟩
  have hev := hf_tend.eventually (hOpenImg.mem_nhds hMemImg)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  obtain ⟨N2, hN2⟩ := exists_nat_gt (tStar + 1)
  let m := max N1 N2
  obtain ⟨w, hwIoo, hwm⟩ := hN1 m (le_max_left _ _)
  have hseq_eq : seq m = w := hfInj hwm.symm
  have hm_ge : (N2 : ℝ) ≤ seq m := by
    have : (N2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N1 N2
    exact le_trans this (le_max_right _ _)
  linarith [hwIoo.2, hN2, hseq_eq]

lemma open_image_of_strictMonoOn_U {S U : Set ℝ} (hSO : IsOpen S) (hSub : S ⊆ U)
    {φ : ℝ → ℝ} (hSmooth : ContDiffOn ℝ ∞ φ S) (hMono : StrictMonoOn φ S)
    (hDeriv : ∀ t ∈ U, 0 < deriv φ t) : IsOpen (φ '' S) := by
  have hLoc : ∀ t ∈ S, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ φ t :=
    partialDiffeomorph_of_strictMonoOn hSO hSmooth hMono (fun t ht => hDeriv t (hSub ht))
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨Φ, hsΦ, heq⟩ := hLoc s hs
  have hInt : Φ.source ∩ S ∈ 𝓝 s :=
    Filter.inter_mem (Φ.open_source.mem_nhds hsΦ) (hSO.mem_nhds hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hInt
  have hOpenB : IsOpen (Φ.toOpenPartialHomeomorph '' Metric.ball s δ) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball (fun z hz => (hball hz).1)
  have hMemB : φ s ∈ Φ.toOpenPartialHomeomorph '' Metric.ball s δ :=
    ⟨s, Metric.mem_ball_self hδ, (heq hsΦ).symm⟩
  refine Filter.mem_of_superset (hOpenB.mem_nhds hMemB) ?_
  rintro _ ⟨z, hz, rfl⟩
  change Φ z ∈ φ '' S
  rw [← heq (hball hz).1]
  exact ⟨z, (hball hz).2, rfl⟩

-- Case B: Single ray overlap U = Ioi α, φ '' Ioi α = Iio δ₁
lemma glue_ray_overlap {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgInj : Function.Injective g) (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g)
    {α δ₁ : ℝ}
    (hU_eq : f ⁻¹' range g = Ioi α)
    (hImg_eq : (fun t => Function.invFun g (f t)) '' Ioi α = Iio δ₁)
    (hDerivPos : ∀ t ∈ Ioi α, 0 < deriv (fun s => Function.invFun g (f s)) t) :
    ∃ h : ℝ → N, Function.Injective h ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ h ∧
      range h = range f ∪ range g := by
  classical
  let φ := fun t => Function.invFun g (f t)
  obtain ⟨_, _, hUprop, _, _, hLocPhi⟩ := transition_localDiffeo_and_deriv hfInj hfLoc hgInj hgLoc
  have hPhiSmooth : ContDiffOn ℝ ∞ φ (Ioi α) :=
    fun t ht => ((hLocPhi t (hU_eq.symm ▸ ht)).2.1).contDiffWithinAt
  have hPhiMono : StrictMonoOn φ (Ioi α) :=
    strictMonoOn_of_deriv_pos (convex_Ioi α) hPhiSmooth.continuousOn
      (by rw [interior_Ioi]; exact hDerivPos)
  let w : ℝ → ℝ := fun u => u * Real.smoothTransition u
  have hw_smooth : ContDiff ℝ ∞ w := contDiff_id.mul Real.smoothTransition.contDiff
  have hw_zero : ∀ u ≤ 0, w u = 0 := fun u hu => by
    dsimp [w]; rw [Real.smoothTransition.zero_of_nonpos hu, mul_zero]
  have hw_ge_one : ∀ u ≥ 1, w u = u := fun u hu => by
    dsimp [w]; rw [Real.smoothTransition.one_of_one_le hu, mul_one]
  have hw_deriv_nonneg : ∀ u : ℝ, 0 ≤ deriv w u := by
    intro u
    have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
      ((@Real.smoothTransition.contDiff 1).differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hd_w : HasDerivAt w (1 * Real.smoothTransition u + u * deriv Real.smoothTransition u) u :=
      (hasDerivAt_id u).mul hd_st
    rw [hd_w.deriv]
    rcases le_or_gt u 0 with hu | hu
    · rw [Real.smoothTransition.zero_of_nonpos hu]
      rcases lt_or_eq_of_le hu with hlt | rfl
      · have hzero_nhds : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with z hz
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
        rw [hzero_nhds.deriv_eq, deriv_const]
        norm_num
      · norm_num
    · have h1 : 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg u
      have h2 : 0 ≤ deriv Real.smoothTransition u := Real.smoothTransition.monotone.deriv_nonneg
      nlinarith
  let Φ : ℝ → ℝ := fun t => φ t + w (t - (α + 1))
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ (Ioi α) :=
    hPhiSmooth.add (hw_smooth.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hΦ_deriv_pos : ∀ t ∈ Ioi α, 0 < deriv Φ t := by
    intro t ht
    have hd_phi : HasDerivAt φ (deriv φ t) t :=
      (((hLocPhi t (hU_eq.symm ▸ ht)).2.1).differentiableAt (by simp)).hasDerivAt
    have hd_wt : HasDerivAt (fun s => w (s - (α + 1))) (deriv w (t - (α + 1)) * 1) t :=
      ((hw_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
        ((hasDerivAt_id t).sub_const (α + 1))
    have hd_Φ : HasDerivAt Φ (deriv φ t + deriv w (t - (α + 1)) * 1) t := hd_phi.add hd_wt
    rw [hd_Φ.deriv]
    linarith [hDerivPos t ht, hw_deriv_nonneg (t - (α + 1))]
  have hΦ_mono : StrictMonoOn Φ (Ioi α) :=
    strictMonoOn_of_deriv_pos (convex_Ioi α) hΦ_smooth.continuousOn
      (by rw [interior_Ioi]; exact hΦ_deriv_pos)
  have hΦ_loc : ∀ t ∈ Ioi α, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ Φ t :=
    partialDiffeomorph_of_strictMonoOn isOpen_Ioi hΦ_smooth hΦ_mono hΦ_deriv_pos
  have hΦ_eq_phi : ∀ t ≤ α + 1, Φ t = φ t := fun t ht => by
    dsimp [Φ]; rw [hw_zero _ (by linarith), add_zero]
  have hΦ_img_univ : Φ '' Ioi α = univ := by
    apply open_ordConnected_eq_univ
    · exact ((isPreconnected_Ioi).image Φ hΦ_smooth.continuousOn).ordConnected
    · rw [not_bddBelow_iff]
      intro y
      have hphi_a1 : φ (α + 1) < δ₁ := by
        have hm : φ (α + 1) ∈ φ '' Ioi α := ⟨α + 1, mem_Ioi.mpr (by linarith), rfl⟩
        rw [hImg_eq] at hm
        exact mem_Iio.mp hm
      let m := min (y - 1) (φ (α + 1) - 1)
      have hm_lt_d : m ∈ Iio δ₁ := mem_Iio.mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [← hImg_eq] at hm_lt_d
      obtain ⟨s, hsIoi, hs_eq⟩ := hm_lt_d
      change φ s = m at hs_eq
      have hs_le : s ≤ α + 1 := by
        by_contra! hgt
        have hlt_phi : φ (α + 1) < φ s := hPhiMono (mem_Ioi.mpr (by linarith)) hsIoi hgt
        have : m ≤ φ (α + 1) - 1 := min_le_right _ _
        linarith [hs_eq]
      refine ⟨Φ s, ⟨s, hsIoi, rfl⟩, ?_⟩
      rw [hΦ_eq_phi s hs_le, hs_eq]
      have : m ≤ y - 1 := min_le_left _ _
      linarith
    · rw [not_bddAbove_iff]
      intro y
      let t := max (α + 2) (α + 2 + y - φ (α + 1))
      have ht_ge2 : α + 2 ≤ t := le_max_left _ _
      have ht_mem : t ∈ Ioi α := mem_Ioi.mpr (by linarith)
      have hphi_ge : φ (α + 1) < φ t := hPhiMono (mem_Ioi.mpr (by linarith)) ht_mem (by linarith)
      have hw_t : w (t - (α + 1)) = t - (α + 1) := hw_ge_one _ (by linarith)
      refine ⟨Φ t, ⟨t, ht_mem, rfl⟩, ?_⟩
      change y < φ t + w (t - (α + 1))
      rw [hw_t]
      have : α + 2 + y - φ (α + 1) ≤ t := le_max_right _ _
      linarith
  let h : ℝ → N := fun t => if t < α + 1 then f t else g (Φ t)
  have hh_eq_f : EqOn h f (Iio (α + 1)) := fun t ht => if_pos ht
  have hh_eq_gΦ : EqOn h (g ∘ Φ) (Ioi α) := by
    intro t ht
    dsimp [h]
    split_ifs with hlt
    · rw [hΦ_eq_phi t hlt.le]
      exact ((hUprop t (hU_eq.symm ▸ ht)).1).symm
    · rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · intro t₁ t₂ hh12
    rcases lt_or_ge α t₁ with ht1_gt | ht1_le
    · rcases lt_or_ge α t₂ with ht2_gt | ht2_le
      · rw [hh_eq_gΦ ht1_gt, hh_eq_gΦ ht2_gt] at hh12
        exact hΦ_mono.injOn ht1_gt ht2_gt (hgInj hh12)
      · rw [hh_eq_gΦ ht1_gt, hh_eq_f (by linarith : t₂ < α + 1)] at hh12
        have ht2U : t₂ ∈ f ⁻¹' range g := ⟨Φ t₁, hh12⟩
        rw [hU_eq] at ht2U
        linarith [ht2_le, show α < t₂ from ht2U]
    · rcases lt_or_ge α t₂ with ht2_gt | ht2_le
      · rw [hh_eq_f (by linarith : t₁ < α + 1), hh_eq_gΦ ht2_gt] at hh12
        have ht1U : t₁ ∈ f ⁻¹' range g := ⟨Φ t₂, hh12.symm⟩
        rw [hU_eq] at ht1U
        linarith [ht1_le, show α < t₁ from ht1U]
      · rw [hh_eq_f (by linarith : t₁ < α + 1), hh_eq_f (by linarith : t₂ < α + 1)] at hh12
        exact hfInj hh12
  · intro t
    rcases lt_or_ge t (α + 1) with hlt | hge
    · refine isLocalDiffeomorphAt_congr_nhds (hfLoc t) ?_
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact hh_eq_f hz
    · have ht_gt : α < t := by linarith
      refine isLocalDiffeomorphAt_congr_nhds (localDiffeoAt_comp (hΦ_loc t ht_gt) (hgLoc (Φ t))) ?_
      filter_upwards [Ioi_mem_nhds ht_gt] with z hz
      exact hh_eq_gΦ hz
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [h]
      split_ifs
      · exact Or.inl (mem_range_self t)
      · exact Or.inr (mem_range_self (Φ t))
    · have hg_sub : range g ⊆ range h := by
        rintro _ ⟨s, rfl⟩
        have hs_univ : s ∈ Φ '' Ioi α := by rw [hΦ_img_univ]; trivial
        obtain ⟨t, htIoi, rfl⟩ := hs_univ
        exact ⟨t, hh_eq_gΦ htIoi⟩
      rintro (⟨t, rfl⟩ | hy_g)
      · rcases lt_or_ge t (α + 1) with hlt | hge
        · exact ⟨t, hh_eq_f hlt⟩
        · have htU : t ∈ f ⁻¹' range g := by rw [hU_eq]; change α < t; linarith
          exact hg_sub htU
      · exact hg_sub hy_g

-- Case C: Two-ray overlap U = Iio β₁ ∪ Ioi α₂ -> N ≃ₘ S^1
lemma glue_two_rays_circle {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgInj : Function.Injective g) (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g)
    {β₁ α₂ δ₁ γ₂ : ℝ} (hβα : β₁ ≤ α₂) (hδγ : δ₁ ≤ γ₂)
    (hU_eq : f ⁻¹' range g = Iio β₁ ∪ Ioi α₂)
    (hImg_right : (fun t => Function.invFun g (f t)) '' Ioi α₂ = Iio δ₁)
    (hImg_left : (fun t => Function.invFun g (f t)) '' Iio β₁ = Ioi γ₂)
    (hDerivPos : ∀ t ∈ Iio β₁ ∪ Ioi α₂, 0 < deriv (fun s => Function.invFun g (f s)) t) :
    Nonempty (N ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  let φ := fun t => Function.invFun g (f t)
  obtain ⟨_, _, hUprop, _, _, hLocPhi⟩ := transition_localDiffeo_and_deriv hfInj hfLoc hgInj hgLoc
  have hPhiSmoothR : ContDiffOn ℝ ∞ φ (Ioi α₂) :=
    fun t ht => ((hLocPhi t (hU_eq.symm ▸ Or.inr ht)).2.1).contDiffWithinAt
  have hPhiSmoothL : ContDiffOn ℝ ∞ φ (Iio β₁) :=
    fun t ht => ((hLocPhi t (hU_eq.symm ▸ Or.inl ht)).2.1).contDiffWithinAt
  have hPhiMonoR : StrictMonoOn φ (Ioi α₂) :=
    strictMonoOn_of_deriv_pos (convex_Ioi α₂) hPhiSmoothR.continuousOn
      (by rw [interior_Ioi]; exact fun t ht => hDerivPos t (Or.inr ht))
  have hPhiMonoL : StrictMonoOn φ (Iio β₁) :=
    strictMonoOn_of_deriv_pos (convex_Iio β₁) hPhiSmoothL.continuousOn
      (by rw [interior_Iio]; exact fun t ht => hDerivPos t (Or.inl ht))
  let L : ℝ := max 4 (α₂ - β₁ + 4)
  have hL_ge4 : 4 ≤ L := le_max_left _ _
  have hL_ge_gap : α₂ - β₁ + 4 ≤ L := le_max_right _ _
  have hL_pos : 0 < L := by linarith
  let S : Set ℝ := Ioo α₂ (β₁ + L)
  have hS_sub_R : S ⊆ Ioi α₂ := fun t ht => ht.1
  have hS_shift_L : ∀ t ∈ S, t - L ∈ Iio β₁ := fun t ht => by change t - L < β₁; linarith [ht.2]
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (t - (α₂ + 1))
  have hχ_smooth : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  let Φ : ℝ → ℝ := fun t => (1 - χ t) * φ t + χ t * φ (t - L)
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ S := by
    have h1 : ContDiffOn ℝ ∞ φ S := hPhiSmoothR.mono hS_sub_R
    have h2 : ContDiffOn ℝ ∞ (fun t => φ (t - L)) S :=
      hPhiSmoothL.comp (contDiff_id.sub contDiff_const).contDiffOn hS_shift_L
    exact ((contDiff_const.sub hχ_smooth).contDiffOn.mul h1).add (hχ_smooth.contDiffOn.mul h2)
  have hΦ_deriv_pos : ∀ t ∈ S, 0 < deriv Φ t := by
    intro t ht
    have hd_χ : HasDerivAt χ (deriv Real.smoothTransition (t - (α₂ + 1)) * 1) t :=
      (((@Real.smoothTransition.contDiff 1).differentiable one_ne_zero).differentiableAt.hasDerivAt).comp t
        ((hasDerivAt_id t).sub_const (α₂ + 1))
    have hd_φ1 : HasDerivAt φ (deriv φ t) t :=
      (((hLocPhi t (hU_eq.symm ▸ Or.inr ht.1)).2.1).differentiableAt (by simp)).hasDerivAt
    have hd_φ_at_sub : HasDerivAt φ (deriv φ (t - L)) (t - L) :=
      (((hLocPhi (t - L) (hU_eq.symm ▸ Or.inl (hS_shift_L t ht))).2.1).differentiableAt (by simp)).hasDerivAt
    have hd_subL : HasDerivAt (fun s : ℝ => s - L) 1 t := by
      simpa using (hasDerivAt_id' t).sub_const L
    have hd_φ2 : HasDerivAt (φ ∘ fun s : ℝ => s - L) (deriv φ (t - L) * 1) t :=
      HasDerivAt.comp t hd_φ_at_sub hd_subL
    have hd_Φ : HasDerivAt Φ
        ((0 - deriv Real.smoothTransition (t - (α₂ + 1)) * 1) * φ t + (1 - χ t) * deriv φ t +
          (deriv Real.smoothTransition (t - (α₂ + 1)) * 1 * φ (t - L) + χ t * (deriv φ (t - L) * 1))) t :=
      (((hasDerivAt_const t 1).sub hd_χ).mul hd_φ1).add (hd_χ.mul hd_φ2)
    rw [hd_Φ.deriv]
    have hχ0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
    have hχ1 : χ t ≤ 1 := Real.smoothTransition.le_one _
    have hdχ0 : 0 ≤ deriv Real.smoothTransition (t - (α₂ + 1)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hφ_lt : φ t < δ₁ := by
      have hm : φ t ∈ φ '' Ioi α₂ := ⟨t, ht.1, rfl⟩
      rwa [hImg_right] at hm
    have hφL_gt : γ₂ < φ (t - L) := by
      have hm : φ (t - L) ∈ φ '' Iio β₁ := ⟨t - L, hS_shift_L t ht, rfl⟩
      rwa [hImg_left] at hm
    have hdiff_pos : 0 < φ (t - L) - φ t := by linarith
    have hd1_pos : 0 < deriv φ t := hDerivPos t (Or.inr ht.1)
    have hd2_pos : 0 < deriv φ (t - L) := hDerivPos (t - L) (Or.inl (hS_shift_L t ht))
    rcases le_or_gt (χ t) (1 / 2) with hhalf | hhalf
    · have : (1 / 2) * deriv φ t ≤ (1 - χ t) * deriv φ t := by nlinarith
      nlinarith [mul_nonneg hdχ0 hdiff_pos.le, mul_nonneg hχ0 hd2_pos.le]
    · have : (1 / 2) * deriv φ (t - L) ≤ χ t * deriv φ (t - L) := by nlinarith
      nlinarith [mul_nonneg hdχ0 hdiff_pos.le, mul_nonneg (sub_nonneg.mpr hχ1) hd1_pos.le]
  have hΦ_mono : StrictMonoOn Φ S :=
    strictMonoOn_of_deriv_pos (convex_Ioo α₂ (β₁ + L)) hΦ_smooth.continuousOn
      (by rw [interior_Ioo]; exact hΦ_deriv_pos)
  have hΦ_loc : ∀ t ∈ S, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ Φ t :=
    partialDiffeomorph_of_strictMonoOn isOpen_Ioo hΦ_smooth hΦ_mono hΦ_deriv_pos
  have hΦ_left : ∀ t ≤ α₂ + 1, Φ t = φ t := by
    intro t ht
    dsimp [Φ, χ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have hΦ_right : ∀ t ≥ α₂ + 2, Φ t = φ (t - L) := by
    intro t ht
    dsimp [Φ, χ]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hΦ_img_univ : Φ '' S = univ := by
    apply open_ordConnected_eq_univ
    · exact ((isPreconnected_Ioo).image Φ hΦ_smooth.continuousOn).ordConnected
    · rw [not_bddBelow_iff]
      intro y
      have hphi_a1 : φ (α₂ + 1) < δ₁ := by
        have hm : φ (α₂ + 1) ∈ φ '' Ioi α₂ := ⟨α₂ + 1, mem_Ioi.mpr (by linarith), rfl⟩
        rw [hImg_right] at hm
        exact mem_Iio.mp hm
      let m := min (y - 1) (φ (α₂ + 1) - 1)
      have hm_in : m ∈ Iio δ₁ := mem_Iio.mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [← hImg_right] at hm_in
      obtain ⟨s, hsIoi, hs_eq⟩ := hm_in
      change φ s = m at hs_eq
      have hs_le : s ≤ α₂ + 1 := by
        by_contra! hgt
        have hlt_phi : φ (α₂ + 1) < φ s := hPhiMonoR (mem_Ioi.mpr (by linarith)) hsIoi hgt
        have : m ≤ φ (α₂ + 1) - 1 := min_le_right _ _
        linarith [hs_eq]
      have hs_S : s ∈ S := ⟨mem_Ioi.mp hsIoi, by linarith⟩
      refine ⟨Φ s, ⟨s, hs_S, rfl⟩, ?_⟩
      rw [hΦ_left s hs_le, hs_eq]
      have : m ≤ y - 1 := min_le_left _ _
      linarith
    · rw [not_bddAbove_iff]
      intro y
      have hpt_in : α₂ + 2 - L ∈ Iio β₁ := mem_Iio.mpr (by linarith)
      have hphi_b : γ₂ < φ (α₂ + 2 - L) := by
        have hm : φ (α₂ + 2 - L) ∈ φ '' Iio β₁ := ⟨α₂ + 2 - L, hpt_in, rfl⟩
        rw [hImg_left] at hm
        exact mem_Ioi.mp hm
      let M := max (y + 1) (φ (α₂ + 2 - L) + 1)
      have hM_in : M ∈ Ioi γ₂ := mem_Ioi.mpr (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      rw [← hImg_left] at hM_in
      obtain ⟨u, huIio, hu_eq⟩ := hM_in
      change φ u = M at hu_eq
      have hu_ge : α₂ + 2 - L ≤ u := by
        by_contra! hlt
        have hlt_phi : φ u < φ (α₂ + 2 - L) := hPhiMonoL huIio hpt_in hlt
        have : φ (α₂ + 2 - L) + 1 ≤ M := le_max_right _ _
        linarith [hu_eq]
      have hut_S : u + L ∈ S := ⟨by linarith, by linarith [mem_Iio.mp huIio]⟩
      refine ⟨Φ (u + L), ⟨u + L, hut_S, rfl⟩, ?_⟩
      rw [hΦ_right (u + L) (by linarith), add_sub_cancel_right, hu_eq]
      have : y + 1 ≤ M := le_max_left _ _
      linarith
  -- Periodic glued map P : ℝ → N
  let P₀ : ℝ → N := fun s => if s < α₂ + 1 then f s else g (Φ s)
  let wrap : ℝ → ℝ := fun t => β₁ - 1 + Int.fract ((t - (β₁ - 1)) / L) * L
  let P : ℝ → N := fun t => P₀ (wrap t)
  have hwrap_mem : ∀ t, wrap t ∈ Ico (β₁ - 1) (β₁ - 1 + L) := by
    intro t
    dsimp [wrap]
    constructor
    · nlinarith [Int.fract_nonneg ((t - (β₁ - 1)) / L)]
    · nlinarith [Int.fract_lt_one ((t - (β₁ - 1)) / L)]
  have hwrap_id : ∀ t ∈ Ico (β₁ - 1) (β₁ - 1 + L), wrap t = t := by
    intro t ht
    dsimp [wrap]
    have h0 : 0 ≤ (t - (β₁ - 1)) / L := div_nonneg (by linarith [ht.1]) hL_pos.le
    have h1 : (t - (β₁ - 1)) / L < 1 := (div_lt_one hL_pos).mpr (by linarith [ht.2])
    rw [Int.fract_eq_self.mpr ⟨h0, h1⟩, div_mul_cancel₀ _ hL_pos.ne']
    ring
  have hwrap_per : ∀ (t : ℝ) (k : ℤ), wrap (t + k * L) = wrap t := by
    intro t k
    dsimp [wrap]
    have hdiv : (t + k * L - (β₁ - 1)) / L = (t - (β₁ - 1)) / L + (k : ℝ) := by
      field_simp [hL_pos.ne']
      ring
    have hfr : Int.fract ((t - (β₁ - 1)) / L + (k : ℝ)) = Int.fract ((t - (β₁ - 1)) / L) := by
      rw [← Int.self_sub_floor, ← Int.self_sub_floor, Int.floor_add_intCast]
      push_cast
      ring
    rw [hdiv, hfr]
  have hP_per_add : ∀ (t : ℝ) (k : ℤ), P (t + k * L) = P t := fun t k => by
    dsimp [P]; rw [hwrap_per]
  have hwrap_shift : ∀ t, wrap t = t - (⌊(t - (β₁ - 1)) / L⌋ : ℤ) * L := by
    intro t
    dsimp [wrap]
    rw [← Int.self_sub_floor]
    field_simp [hL_pos.ne']
    ring
  have hP_eq_f : EqOn P f (Ioo (β₁ - 1) (α₂ + 1)) := by
    intro t ht
    have ht_Ico : t ∈ Ico (β₁ - 1) (β₁ - 1 + L) := ⟨ht.1.le, by linarith [ht.2]⟩
    dsimp [P]
    rw [hwrap_id t ht_Ico]
    exact if_pos ht.2
  have hP_eq_gΦ : EqOn P (g ∘ Φ) S := by
    intro t ht
    rcases lt_or_ge t (β₁ - 1 + L) with hltL | hgeL
    · have ht_Ico : t ∈ Ico (β₁ - 1) (β₁ - 1 + L) := ⟨by linarith [ht.1], hltL⟩
      dsimp [P]
      rw [hwrap_id t ht_Ico]
      dsimp [P₀]
      split_ifs with hlt_a
      · rw [hΦ_left t hlt_a.le]
        exact ((hUprop t (hU_eq.symm ▸ Or.inr ht.1)).1).symm
      · rfl
    · have hsub_Ico : t - L ∈ Ico (β₁ - 1) (β₁ - 1 + L) :=
        ⟨by linarith, by linarith [ht.2]⟩
      have hsub_lt : t - L < α₂ + 1 := by linarith [ht.2]
      have hper1 : P t = P (t - L) := by
        have ht_eq : t = (t - L) + (1 : ℤ) * L := by push_cast; ring
        conv_lhs => rw [ht_eq]
        exact hP_per_add (t - L) 1
      rw [hper1]
      dsimp [P]
      rw [hwrap_id (t - L) hsub_Ico]
      dsimp [P₀]
      rw [if_pos hsub_lt, hΦ_right t (by linarith)]
      exact ((hUprop (t - L) (hU_eq.symm ▸ Or.inl (by change t - L < β₁; linarith [ht.2]))).1).symm
  -- IsLocalDiffeomorph P everywhere
  have hP_loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ P := by
    intro t
    let k : ℤ := -⌊(t - (β₁ - 1)) / L⌋
    let s := wrap t
    have hs_mem : s ∈ Ico (β₁ - 1) (β₁ - 1 + L) := hwrap_mem t
    have hs_eq : s = t + k * L := by
      dsimp [s, k]; rw [hwrap_shift]; push_cast; ring
    have hP_at_s : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ P s := by
      rcases lt_or_ge α₂ s with hs_gt | hs_le
      · have hsS : s ∈ S := ⟨hs_gt, by linarith [hs_mem.2]⟩
        refine isLocalDiffeomorphAt_congr_nhds (localDiffeoAt_comp (hΦ_loc s hsS) (hgLoc (Φ s))) ?_
        filter_upwards [isOpen_Ioo.mem_nhds hsS] with z hz
        exact hP_eq_gΦ hz
      · rcases eq_or_lt_of_le hs_mem.1 with hs_left | hs_gt_left
        · -- s = β₁ - 1: shift by + L into S!
          have hsL_S : s + L ∈ S := ⟨by linarith [hs_left.symm], by linarith [hs_left.symm]⟩
          have hAtSL : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ P (s + L) := by
            refine isLocalDiffeomorphAt_congr_nhds
              (localDiffeoAt_comp (hΦ_loc (s + L) hsL_S) (hgLoc (Φ (s + L)))) ?_
            filter_upwards [isOpen_Ioo.mem_nhds hsL_S] with z hz
            exact hP_eq_gΦ hz
          let addL : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
            { toFun := fun z => z + L
              invFun := fun z => z - L
              left_inv := fun z => by ring
              right_inv := fun z => by ring
              contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
              contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
          refine isLocalDiffeomorphAt_congr_nhds (localDiffeoAt_comp (addL.isLocalDiffeomorph s) hAtSL) ?_
          filter_upwards with z
          have hz1 := (hP_per_add z 1).symm
          push_cast at hz1
          rw [one_mul] at hz1
          exact hz1
        · have hs_Ioo : s ∈ Ioo (β₁ - 1) (α₂ + 1) := ⟨hs_gt_left, by linarith⟩
          refine isLocalDiffeomorphAt_congr_nhds (hfLoc s) ?_
          filter_upwards [isOpen_Ioo.mem_nhds hs_Ioo] with z hz
          exact hP_eq_f hz
    let shiftK : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { toFun := fun z => z + k * L
        invFun := fun z => z - k * L
        left_inv := fun z => by ring
        right_inv := fun z => by ring
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
    have hsk : shiftK t = s := hs_eq.symm
    have hCompK : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ)) (𝓡 1) ∞ (P ∘ shiftK) t := by
      refine localDiffeoAt_comp (shiftK.isLocalDiffeomorph t) ?_
      rw [hsk]; exact hP_at_s
    refine isLocalDiffeomorphAt_congr_nhds hCompK ?_
    filter_upwards with z
    exact (hP_per_add z k).symm
  -- Injectivity of P on fundamental interval Ico (β₁ - 1) (β₁ - 1 + L)
  have hP_inj_Ico : InjOn P (Ico (β₁ - 1) (β₁ - 1 + L)) := by
    have hval : ∀ u ∈ Ico (β₁ - 1) (β₁ - 1 + L),
        (u < β₁ ∧ P u = g (φ u) ∧ φ (β₁ - 1) ≤ φ u) ∨
        (β₁ ≤ u ∧ u ≤ α₂ ∧ P u = f u ∧ P u ∉ range g) ∨
        (α₂ < u ∧ P u = g (Φ u) ∧ Φ u < φ (β₁ - 1)) := by
      intro u hu
      rcases lt_or_ge u β₁ with hu_lt_b | hu_ge_b
      · refine Or.inl ⟨hu_lt_b, ?_, ?_⟩
        · dsimp [P]; rw [hwrap_id u hu]; dsimp [P₀]
          rw [if_pos (by linarith : u < α₂ + 1)]
          exact ((hUprop u (hU_eq.symm ▸ Or.inl hu_lt_b)).1).symm
        · rcases eq_or_lt_of_le hu.1 with heq | hgt
          · rw [← heq]
          · exact (hPhiMonoL (by change β₁ - 1 < β₁; linarith) hu_lt_b hgt).le
      · rcases le_or_gt u α₂ with hu_le_a | hu_gt_a
        · refine Or.inr (Or.inl ⟨hu_ge_b, hu_le_a, ?_, ?_⟩)
          · dsimp [P]; rw [hwrap_id u hu]; dsimp [P₀]
            exact if_pos (by linarith)
          · have hPu : P u = f u := by
              dsimp [P]; rw [hwrap_id u hu]; exact if_pos (by linarith)
            rw [hPu]
            intro hmem
            have huU : u ∈ f ⁻¹' range g := hmem
            rw [hU_eq] at huU
            rcases huU with h1 | h2
            · linarith [show u < β₁ from h1]
            · linarith [show α₂ < u from h2]
        · refine Or.inr (Or.inr ⟨hu_gt_a, ?_, ?_⟩)
          · exact hP_eq_gΦ ⟨hu_gt_a, by linarith [hu.2]⟩
          · have hbL_S : β₁ - 1 + L ∈ S := ⟨by linarith, by linarith⟩
            have hu_S : u ∈ S := ⟨hu_gt_a, by linarith [hu.2]⟩
            have hlt : Φ u < Φ (β₁ - 1 + L) := hΦ_mono hu_S hbL_S hu.2
            have hEqR : Φ (β₁ - 1 + L) = φ (β₁ - 1) := by
              rw [hΦ_right (β₁ - 1 + L) (by linarith)]
              congr 1; ring
            rwa [hEqR] at hlt
    intro u₁ hu₁ u₂ hu₂ hP12
    rcases hval u₁ hu₁ with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c, h1d⟩ | ⟨h1a, h1b, h1c⟩ <;>
    rcases hval u₂ hu₂ with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c, h2d⟩ | ⟨h2a, h2b, h2c⟩
    · rw [h1b, h2b] at hP12
      exact hPhiMonoL.injOn h1a h2a (hgInj hP12)
    · exfalso; apply h2d; rw [← hP12, h1b]; exact mem_range_self _
    · exfalso; rw [h1b, h2b] at hP12; have := hgInj hP12; linarith
    · exfalso; apply h1d; rw [hP12, h2b]; exact mem_range_self _
    · rw [h1c, h2c] at hP12; exact hfInj hP12
    · exfalso; apply h1d; rw [hP12, h2b]; exact mem_range_self _
    · exfalso; rw [h1b, h2b] at hP12; have := hgInj hP12; linarith
    · exfalso; apply h2d; rw [← hP12, h1b]; exact mem_range_self _
    · rw [h1b, h2b] at hP12
      exact hΦ_mono.injOn ⟨h1a, by linarith [hu₁.2]⟩ ⟨h2a, by linarith [hu₂.2]⟩ (hgInj hP12)
  have hP_per_iff : ∀ t₁ t₂ : ℝ, P t₁ = P t₂ ↔ ∃ k : ℤ, t₁ = t₂ + k * L := by
    intro t₁ t₂
    constructor
    · intro hEq
      have hPw1 : P (wrap t₁) = P t₁ := by
        dsimp [P]; rw [hwrap_id (wrap t₁) (hwrap_mem t₁)]
      have hPw2 : P (wrap t₂) = P t₂ := by
        dsimp [P]; rw [hwrap_id (wrap t₂) (hwrap_mem t₂)]
      have hwEq : wrap t₁ = wrap t₂ :=
        hP_inj_Ico (hwrap_mem t₁) (hwrap_mem t₂) (by rw [hPw1, hPw2, hEq])
      rw [hwrap_shift t₁, hwrap_shift t₂] at hwEq
      refine ⟨⌊(t₁ - (β₁ - 1)) / L⌋ - ⌊(t₂ - (β₁ - 1)) / L⌋, ?_⟩
      push_cast
      linarith
    · rintro ⟨k, rfl⟩
      exact hP_per_add t₂ k
  -- Surjectivity of P onto N via clopenness of range P = range f ∪ range g = P '' Icc (β₁ - 1) (β₁ - 1 + L)
  have hRange_union : range P = range f ∪ range g := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [P, P₀]
      split_ifs
      · exact Or.inl (mem_range_self _)
      · exact Or.inr (mem_range_self _)
    · have hg_sub : range g ⊆ range P := by
        rintro _ ⟨s, rfl⟩
        have hs_in : s ∈ Φ '' S := by rw [hΦ_img_univ]; trivial
        obtain ⟨t, htS, rfl⟩ := hs_in
        exact ⟨t, hP_eq_gΦ htS⟩
      rintro (⟨t, rfl⟩ | hy_g)
      · by_cases htU : t ∈ f ⁻¹' range g
        · exact hg_sub htU
        · rw [hU_eq, mem_union, mem_Iio, mem_Ioi] at htU
          push_neg at htU
          have ht_Ioo : t ∈ Ioo (β₁ - 1) (α₂ + 1) := ⟨by linarith [htU.1], by linarith [htU.2]⟩
          exact ⟨t, hP_eq_f ht_Ioo⟩
      · exact hg_sub hy_g
  have hRange_compact : IsCompact (range P) := by
    have hEqIcc : range P = P '' Icc (β₁ - 1) (β₁ - 1 + L) := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨wrap t, Ico_subset_Icc_self (hwrap_mem t), ?_⟩
        dsimp [P]
        rw [hwrap_id (wrap t) (hwrap_mem t)]
      · rintro ⟨t, _, rfl⟩
        exact mem_range_self t
    rw [hEqIcc]
    exact isCompact_Icc.image hP_loc.contMDiff.continuous
  have hClopen : IsClopen (range P) :=
    ⟨hRange_compact.isClosed, hRange_union ▸ (hfLoc.isOpen_range.union hgLoc.isOpen_range)⟩
  have hRange_univ : range P = univ := hClopen.eq_univ ⟨P 0, mem_range_self 0⟩
  have hP_surj : Function.Surjective P := range_eq_univ.mp hRange_univ
  exact diffeomorph_sphere1_of_periodic hL_pos hP_surj hP_loc hP_per_iff

-- Helper to classify U = f ⁻¹' range g once K₁ = Ioi α with deriv φ > 0 on Ioi α
lemma gale_two_charts_oriented_right {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgInj : Function.Injective g) (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g)
    {t0 α : ℝ} (ht0 : t0 ∈ f ⁻¹' range g)
    (hK1_eq : connectedComponentIn (f ⁻¹' range g) t0 = Ioi α)
    (hα_not : α ∉ f ⁻¹' range g)
    (hDeriv1 : ∀ t ∈ Ioi α, 0 < deriv (fun s => Function.invFun g (f s)) t) :
    (∃ h : ℝ → N, Function.Injective h ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ h ∧
      range h = range f ∪ range g) ∨
    Nonempty (N ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let U := f ⁻¹' range g
  let V := g ⁻¹' range f
  let φ := fun t => Function.invFun g (f t)
  obtain ⟨hU, _, hUprop, _, hInjPhi, hLocPhi⟩ := transition_localDiffeo_and_deriv hfInj hfLoc hgInj hgLoc
  have hIoi_sub : Ioi α ⊆ U := by rw [← hK1_eq]; exact connectedComponentIn_subset U t0
  have hPhiSmooth1 : ContDiffOn ℝ ∞ φ (Ioi α) :=
    fun t ht => ((hLocPhi t (hIoi_sub ht)).2.1).contDiffWithinAt
  have hPhiMono1 : StrictMonoOn φ (Ioi α) :=
    strictMonoOn_of_deriv_pos (convex_Ioi α) hPhiSmooth1.continuousOn
      (by rw [interior_Ioi]; exact hDeriv1)
  have hBddK1 : BddBelow (connectedComponentIn U t0) := by rw [hK1_eq]; exact bddBelow_Ioi
  have hMonoK1 : StrictMonoOn φ (connectedComponentIn U t0) := by rwa [hK1_eq]
  have hNotBddBelow_L1 : ¬ BddBelow (φ '' Ioi α) := by
    rw [← hK1_eq]
    exact ((strictMono_boundary_unbounded hfInj hfLoc hgInj hgLoc ht0 hMonoK1).2 hBddK1).2
  have hL1_open : IsOpen (φ '' Ioi α) :=
    open_image_of_strictMonoOn_U isOpen_Ioi (Set.Subset.refl _) hPhiSmooth1 hPhiMono1 hDeriv1
  have hL1_ord : (φ '' Ioi α).OrdConnected :=
    (isPreconnected_Ioi.image φ hPhiSmooth1.continuousOn).ordConnected
  by_cases hBddAbove_L1 : BddAbove (φ '' Ioi α)
  · let δ₁ := sSup (φ '' Ioi α)
    have hL1_eq : φ '' Ioi α = Iio δ₁ :=
      open_ordConnected_eq_Iio (Nonempty.image φ ⟨α + 1, mem_Ioi.mpr (by linarith)⟩)
        hL1_open hL1_ord hNotBddBelow_L1 hBddAbove_L1
    have hδ1_notV : δ₁ ∉ V := ray_image_csSup_not_in_V hfInj hfLoc hgLoc hIoi_sub hPhiMono1 hBddAbove_L1
    -- Any t ∈ U \ Ioi α must satisfy t < α and φ t > δ₁!
    have hOutside : ∀ t ∈ U, t ≤ α → t < α ∧ δ₁ < φ t := by
      intro t htU htle
      have htlt : t < α := lt_of_le_of_ne htle (fun h => hα_not (h ▸ htU))
      refine ⟨htlt, ?_⟩
      by_contra! hle_d
      rcases lt_or_eq_of_le hle_d with hlt_d | heq_d
      · have hmemL1 : φ t ∈ φ '' Ioi α := by rw [hL1_eq]; exact hlt_d
        obtain ⟨s, hsIoi, hs_eq⟩ := hmemL1
        have hts : t = s := hInjPhi htU (hIoi_sub hsIoi) hs_eq.symm
        linarith [show α < s from hsIoi]
      · exact hδ1_notV (heq_d ▸ (hUprop t htU).2.1)
    by_cases hLeftNE : (U ∩ Iio α).Nonempty
    · obtain ⟨t₂, ht2U, ht2_lt⟩ := hLeftNE
      let K₂ := connectedComponentIn U t₂
      have ht2K2 : t₂ ∈ K₂ := mem_connectedComponentIn ht2U
      have hK2_open : IsOpen K₂ := hU.connectedComponentIn
      have hK2_ord : K₂.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
      have hK2_lt_α : ∀ t ∈ K₂, t < α := by
        intro t htK
        by_contra! hge
        have hgt : α < t := lt_of_le_of_ne hge (fun h => hα_not (h ▸ connectedComponentIn_subset U t₂ htK))
        have hα_in : α ∈ K₂ := hK2_ord.out ht2K2 htK ⟨le_of_lt ht2_lt, le_of_lt hgt⟩
        exact hα_not (connectedComponentIn_subset U t₂ hα_in)
      have hK2_above : BddAbove K₂ := ⟨α, fun t ht => (hK2_lt_α t ht).le⟩
      have hL2_bddBelow : BddBelow (φ '' K₂) := by
        refine ⟨δ₁, ?_⟩
        rintro _ ⟨t, htK, rfl⟩
        exact (hOutside t (connectedComponentIn_subset U t₂ htK) (hK2_lt_α t htK).le).2.le
      have hK2_smooth : ContDiffOn ℝ ∞ φ K₂ :=
        fun t ht => ((hLocPhi t (connectedComponentIn_subset U t₂ ht)).2.1).contDiffWithinAt
      have hK2_deriv_ne : ∀ t ∈ K₂, deriv φ t ≠ 0 :=
        fun t ht => (hLocPhi t (connectedComponentIn_subset U t₂ ht)).2.2
      -- Rule out deriv φ < 0 on K₂ using reversed g!
      have hDeriv2 : ∀ t ∈ K₂, 0 < deriv φ t := by
        rcases deriv_sign_on_ordConnected_open hK2_open isPreconnected_connectedComponentIn hK2_smooth hK2_deriv_ne
          with hpos | hneg
        · exact hpos
        · exfalso
          let rev : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
            { toFun := fun s => -s, invFun := fun s => -s,
              left_inv := neg_neg, right_inv := neg_neg,
              contMDiff_toFun := contDiff_neg.contMDiff, contMDiff_invFun := contDiff_neg.contMDiff }
          let g' := g ∘ rev
          have hg'Inj : Function.Injective g' := hgInj.comp neg_injective
          have hg'Loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g' :=
            fun s => localDiffeoAt_comp (rev.isLocalDiffeomorph s) (hgLoc (-s))
          have hRange_g' : range g' = range g := by
            ext y; exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by change g (- (-s)) = y; rwa [neg_neg]⟩⟩
          have ht2U' : t₂ ∈ f ⁻¹' range g' := by rwa [hRange_g']
          have hPhi'_eq : ∀ t ∈ f ⁻¹' range g', Function.invFun g' (f t) = - φ t := by
            intro t ht'
            rw [hRange_g'] at ht'
            apply hg'Inj
            rw [Function.invFun_eq (by rwa [hRange_g'] : f t ∈ range g')]
            change f t = g (- (- φ t))
            rw [neg_neg, (hUprop t ht').1]
          have hK2'_eq : connectedComponentIn (f ⁻¹' range g') t₂ = K₂ := by simp [K₂, U, hRange_g']
          have hMono' : StrictMonoOn (fun t => Function.invFun g' (f t)) (connectedComponentIn (f ⁻¹' range g') t₂) := by
            rw [hK2'_eq]
            intro a ha b hb hab
            dsimp only
            rw [hPhi'_eq a (by rw [hRange_g']; exact connectedComponentIn_subset U t₂ ha),
                hPhi'_eq b (by rw [hRange_g']; exact connectedComponentIn_subset U t₂ hb)]
            have hanti : StrictAntiOn φ K₂ :=
              strictAntiOn_of_deriv_neg (ordConnected_convex hK2_ord) hK2_smooth.continuousOn
                (by rwa [hK2_open.interior_eq])
            exact neg_lt_neg (hanti ha hb hab)
          have hUnb := ((strictMono_boundary_unbounded hfInj hfLoc hg'Inj hg'Loc ht2U' hMono').1
            (by rwa [hK2'_eq])).2
          apply hUnb
          refine ⟨-δ₁, ?_⟩
          rintro _ ⟨t, ht', rfl⟩
          dsimp only
          rw [hPhi'_eq t (connectedComponentIn_subset _ t₂ ht')]
          rw [hK2'_eq] at ht'
          have hgt := (hOutside t (connectedComponentIn_subset U t₂ ht') (hK2_lt_α t ht').le).2
          linarith
      have hMono2 : StrictMonoOn φ K₂ :=
        strictMonoOn_of_deriv_pos (ordConnected_convex hK2_ord) hK2_smooth.continuousOn
          (by rwa [hK2_open.interior_eq])
      have hBnd2 := strictMono_boundary_unbounded hfInj hfLoc hgInj hgLoc ht2U hMono2
      have hNotBelow2 : ¬ BddBelow K₂ := fun hb => (hBnd2.2 hb).2 hL2_bddBelow
      have hNotAbove_L2 : ¬ BddAbove (φ '' K₂) := (hBnd2.1 hK2_above).2
      let β₁ := sSup K₂
      have hβ1_notU : β₁ ∉ U := (hBnd2.1 hK2_above).1
      have hβ1_le_α : β₁ ≤ α := csSup_le ⟨t₂, ht2K2⟩ (fun t ht => (hK2_lt_α t ht).le)
      have hK2_eq : K₂ = Iio β₁ := open_ordConnected_eq_Iio ⟨t₂, ht2K2⟩ hK2_open hK2_ord hNotBelow2 hK2_above
      let γ₂ := sInf (φ '' K₂)
      have hδ1_le_γ2 : δ₁ ≤ γ₂ := le_csInf ⟨φ t₂, t₂, ht2K2, rfl⟩
        (by rintro _ ⟨t, htK, rfl⟩; exact (hOutside t (connectedComponentIn_subset U t₂ htK) (hK2_lt_α t htK).le).2.le)
      have hL2_open : IsOpen (φ '' K₂) :=
        open_image_of_strictMonoOn_U hK2_open (Set.Subset.refl _) hK2_smooth hMono2 hDeriv2
      have hL2_ord : (φ '' K₂).OrdConnected :=
        (isPreconnected_connectedComponentIn.image φ hK2_smooth.continuousOn).ordConnected
      have hL2_eq : φ '' Iio β₁ = Ioi γ₂ := by
        rw [← hK2_eq]
        exact open_ordConnected_eq_Ioi ⟨φ t₂, t₂, ht2K2, rfl⟩ hL2_open hL2_ord hL2_bddBelow hNotAbove_L2
      -- Verify U = Iio β₁ ∪ Ioi α (no component in Icc β₁ α!)
      have hU_full : U = Iio β₁ ∪ Ioi α := by
        ext t
        constructor
        · intro htU
          rcases lt_or_ge α t with hgt | hle
          · exact Or.inr hgt
          · rcases lt_or_ge t β₁ with hlt | hge
            · exact Or.inl hlt
            · exfalso
              have ht_gt_β : β₁ < t := lt_of_le_of_ne hge (fun h => hβ1_notU (h ▸ htU))
              have ht_lt_α : t < α := (hOutside t htU hle).1
              let K₃ := connectedComponentIn U t
              have htK3 : t ∈ K₃ := mem_connectedComponentIn htU
              have hK3_ord : K₃.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
              have hK3_open : IsOpen K₃ := hU.connectedComponentIn
              have hK3_sub : K₃ ⊆ Ioo β₁ α := by
                intro z hz
                constructor
                · by_contra! hle_b
                  have hlt_b : z < β₁ := lt_of_le_of_ne hle_b (fun h => hβ1_notU (h ▸ connectedComponentIn_subset U t hz))
                  exact hβ1_notU (connectedComponentIn_subset U t (hK3_ord.out hz htK3 ⟨hlt_b.le, ht_gt_β.le⟩))
                · by_contra! hge_a
                  have hgt_a : α < z := lt_of_le_of_ne hge_a (fun h => hα_not (h ▸ connectedComponentIn_subset U t hz))
                  exact hα_not (connectedComponentIn_subset U t (hK3_ord.out htK3 hz ⟨ht_lt_α.le, hgt_a.le⟩))
              have hK3_below : BddBelow K₃ := ⟨β₁, fun z hz => (hK3_sub hz).1.le⟩
              have hK3_above : BddAbove K₃ := ⟨α, fun z hz => (hK3_sub hz).2.le⟩
              have hL3_below : BddBelow (φ '' K₃) := by
                refine ⟨δ₁, ?_⟩
                rintro _ ⟨z, hz, rfl⟩
                exact (hOutside z (connectedComponentIn_subset U t hz) (hK3_sub hz).2.le).2.le
              have hK3_smooth : ContDiffOn ℝ ∞ φ K₃ :=
                fun z hz => ((hLocPhi z (connectedComponentIn_subset U t hz)).2.1).contDiffWithinAt
              have hK3_dne : ∀ z ∈ K₃, deriv φ z ≠ 0 :=
                fun z hz => (hLocPhi z (connectedComponentIn_subset U t hz)).2.2
              rcases deriv_sign_on_ordConnected_open hK3_open isPreconnected_connectedComponentIn hK3_smooth hK3_dne
                with hpos3 | hneg3
              · have hm3 : StrictMonoOn φ K₃ :=
                  strictMonoOn_of_deriv_pos (ordConnected_convex hK3_ord) hK3_smooth.continuousOn
                    (by rwa [hK3_open.interior_eq])
                exact ((strictMono_boundary_unbounded hfInj hfLoc hgInj hgLoc htU hm3).2 hK3_below).2 hL3_below
              · let rev : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
                  { toFun := fun s => -s, invFun := fun s => -s,
                    left_inv := neg_neg, right_inv := neg_neg,
                    contMDiff_toFun := contDiff_neg.contMDiff, contMDiff_invFun := contDiff_neg.contMDiff }
                let g' := g ∘ rev
                have hg'Inj : Function.Injective g' := hgInj.comp neg_injective
                have hg'Loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g' :=
                  fun s => localDiffeoAt_comp (rev.isLocalDiffeomorph s) (hgLoc (-s))
                have hRange_g' : range g' = range g := by
                  ext y; exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by change g (- (-s)) = y; rwa [neg_neg]⟩⟩
                have htU' : t ∈ f ⁻¹' range g' := by rwa [hRange_g']
                have hPhi'_eq : ∀ z ∈ f ⁻¹' range g', Function.invFun g' (f z) = - φ z := by
                  intro z hz'
                  rw [hRange_g'] at hz'
                  apply hg'Inj
                  rw [Function.invFun_eq (by rwa [hRange_g'] : f z ∈ range g')]
                  change f z = g (- (- φ z))
                  rw [neg_neg, (hUprop z hz').1]
                have hK3'_eq : connectedComponentIn (f ⁻¹' range g') t = K₃ := by simp [K₃, U, hRange_g']
                have hm3' : StrictMonoOn (fun z => Function.invFun g' (f z)) (connectedComponentIn (f ⁻¹' range g') t) := by
                  rw [hK3'_eq]
                  intro a ha b hb hab
                  dsimp only
                  rw [hPhi'_eq a (by rw [hRange_g']; exact connectedComponentIn_subset U t ha),
                      hPhi'_eq b (by rw [hRange_g']; exact connectedComponentIn_subset U t hb)]
                  have hanti : StrictAntiOn φ K₃ :=
                    strictAntiOn_of_deriv_neg (ordConnected_convex hK3_ord) hK3_smooth.continuousOn
                      (by rwa [hK3_open.interior_eq])
                  exact neg_lt_neg (hanti ha hb hab)
                have hUnb := ((strictMono_boundary_unbounded hfInj hfLoc hg'Inj hg'Loc htU' hm3').1
                  (by rwa [hK3'_eq])).2
                apply hUnb
                refine ⟨-δ₁, ?_⟩
                rintro _ ⟨z, hz', rfl⟩
                dsimp only
                rw [hPhi'_eq z (connectedComponentIn_subset _ t hz')]
                rw [hK3'_eq] at hz'
                have hgt_z := (hOutside z (connectedComponentIn_subset U t hz') (hK3_sub hz').2.le).2
                linarith
        · rintro (hlt | hgt)
          · rw [← hK2_eq] at hlt
            exact connectedComponentIn_subset U t₂ hlt
          · exact hIoi_sub hgt
      have hDeriv_both : ∀ t ∈ Iio β₁ ∪ Ioi α, 0 < deriv φ t := by
        rintro t (hlt | hgt)
        · rw [← hK2_eq] at hlt
          exact hDeriv2 t hlt
        · exact hDeriv1 t hgt
      exact Or.inr (glue_two_rays_circle hfInj hfLoc hgInj hgLoc hβ1_le_α hδ1_le_γ2 hU_full hL1_eq hL2_eq hDeriv_both)
    · -- U ∩ Iio α = ∅, so U = Ioi α!
      rw [not_nonempty_iff_eq_empty] at hLeftNE
      have hU_only_right : U = Ioi α := by
        ext t
        constructor
        · intro htU
          rcases lt_or_ge α t with hgt | hle
          · exact hgt
          · have htlt := (hOutside t htU hle).1
            have : t ∈ U ∩ Iio α := ⟨htU, htlt⟩
            rw [hLeftNE] at this
            exact False.elim this
        · exact fun ht => hIoi_sub ht
      exact Or.inl (glue_ray_overlap hfInj hfLoc hgInj hgLoc hU_only_right hL1_eq hDeriv1)
  · -- ¬ BddAbove (φ '' Ioi α) -> φ '' Ioi α = univ -> range g ⊆ range f!
    have hL1_univ : φ '' Ioi α = univ := open_ordConnected_eq_univ hL1_ord hNotBddBelow_L1 hBddAbove_L1
    refine Or.inl ⟨f, hfInj, hfLoc, ?_⟩
    ext y
    simp only [mem_union, iff_self_or]
    rintro ⟨s, rfl⟩
    have hs_in : s ∈ φ '' Ioi α := by rw [hL1_univ]; trivial
    obtain ⟨t, htIoi, rfl⟩ := hs_in
    exact ⟨t, ((hUprop t (hIoi_sub htIoi)).1).symm⟩

-- Helper when deriv φ > 0 on K₁ (either BddBelow/BddAbove -> return f, Ioi -> oriented_right, Iio -> flip both f and g!)
lemma gale_two_charts_pos_deriv {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgInj : Function.Injective g) (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g)
    {t0 : ℝ} (ht0 : t0 ∈ f ⁻¹' range g) (hUne : f ⁻¹' range g ≠ univ)
    (hDeriv1 : ∀ t ∈ connectedComponentIn (f ⁻¹' range g) t0,
      0 < deriv (fun s => Function.invFun g (f s)) t) :
    (∃ h : ℝ → N, Function.Injective h ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ h ∧
      range h = range f ∪ range g) ∨
    Nonempty (N ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let U := f ⁻¹' range g
  let K₁ := connectedComponentIn U t0
  let φ := fun t => Function.invFun g (f t)
  obtain ⟨hU, _, hUprop, _, _, hLocPhi⟩ := transition_localDiffeo_and_deriv hfInj hfLoc hgInj hgLoc
  have ht0K1 : t0 ∈ K₁ := mem_connectedComponentIn ht0
  have hK1_open : IsOpen K₁ := hU.connectedComponentIn
  have hK1_ord : K₁.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hK1_smooth : ContDiffOn ℝ ∞ φ K₁ :=
    fun t ht => ((hLocPhi t (connectedComponentIn_subset U t0 ht)).2.1).contDiffWithinAt
  have hMono1 : StrictMonoOn φ K₁ :=
    strictMonoOn_of_deriv_pos (ordConnected_convex hK1_ord) hK1_smooth.continuousOn
      (by rwa [hK1_open.interior_eq])
  have hBnd1 := strictMono_boundary_unbounded hfInj hfLoc hgInj hgLoc ht0 hMono1
  by_cases hBelow : BddBelow K₁
  · by_cases hAbove : BddAbove K₁
    · -- Both bounded -> φ '' K₁ = univ -> range g ⊆ range f!
      have hL1_ord : (φ '' K₁).OrdConnected :=
        (isPreconnected_connectedComponentIn.image φ hK1_smooth.continuousOn).ordConnected
      have hL1_univ : φ '' K₁ = univ :=
        open_ordConnected_eq_univ hL1_ord (hBnd1.2 hBelow).2 (hBnd1.1 hAbove).2
      refine Or.inl ⟨f, hfInj, hfLoc, ?_⟩
      ext y
      simp only [mem_union, iff_self_or]
      rintro ⟨s, rfl⟩
      have hs_in : s ∈ φ '' K₁ := by rw [hL1_univ]; trivial
      obtain ⟨t, htK, rfl⟩ := hs_in
      exact ⟨t, ((hUprop t (connectedComponentIn_subset U t0 htK)).1).symm⟩
    · -- BddBelow ∧ ¬ BddAbove -> K₁ = Ioi (sInf K₁)!
      have hK1_eq : K₁ = Ioi (sInf K₁) :=
        open_ordConnected_eq_Ioi ⟨t0, ht0K1⟩ hK1_open hK1_ord hBelow hAbove
      exact gale_two_charts_oriented_right hfInj hfLoc hgInj hgLoc ht0 hK1_eq
        (hBnd1.2 hBelow).1 (by rwa [← hK1_eq])
  · by_cases hAbove : BddAbove K₁
    · -- ¬ BddBelow ∧ BddAbove -> K₁ = Iio β; flip BOTH f and g via s ↦ -s!
      have hK1_eq : K₁ = Iio (sSup K₁) :=
        open_ordConnected_eq_Iio ⟨t0, ht0K1⟩ hK1_open hK1_ord hBelow hAbove
      let rev : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
        { toFun := fun s => -s, invFun := fun s => -s,
          left_inv := neg_neg, right_inv := neg_neg,
          contMDiff_toFun := contDiff_neg.contMDiff, contMDiff_invFun := contDiff_neg.contMDiff }
      let f' := f ∘ rev
      let g' := g ∘ rev
      have hf'Inj : Function.Injective f' := hfInj.comp neg_injective
      have hg'Inj : Function.Injective g' := hgInj.comp neg_injective
      have hf'Loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f' :=
        fun s => localDiffeoAt_comp (rev.isLocalDiffeomorph s) (hfLoc (-s))
      have hg'Loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g' :=
        fun s => localDiffeoAt_comp (rev.isLocalDiffeomorph s) (hgLoc (-s))
      have hRange_f' : range f' = range f := by
        ext y; exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by change f (- (-s)) = y; rwa [neg_neg]⟩⟩
      have hRange_g' : range g' = range g := by
        ext y; exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by change g (- (-s)) = y; rwa [neg_neg]⟩⟩
      have ht0' : -t0 ∈ f' ⁻¹' range g' := by
        change f (-(-t0)) ∈ range g'
        rw [neg_neg, hRange_g']
        exact ht0
      let α' := - sSup K₁
      have hα'_not : α' ∉ f' ⁻¹' range g' := by
        change f (- (- sSup K₁)) ∉ range g'
        rw [neg_neg, hRange_g']
        exact (hBnd1.1 hAbove).1
      have hK1'_eq : connectedComponentIn (f' ⁻¹' range g') (-t0) = Ioi α' := by
        have hIoi_conn : IsPreconnected (Ioi α') := isPreconnected_Ioi
        have hIoi_sub' : Ioi α' ⊆ f' ⁻¹' range g' := by
          intro z hz
          change f (-z) ∈ range g'
          rw [hRange_g']
          have hz_gt : - sSup K₁ < z := mem_Ioi.mp hz
          have hnz : -z ∈ K₁ := by rw [hK1_eq]; exact mem_Iio.mpr (by linarith)
          exact connectedComponentIn_subset U t0 hnz
        have hmt0 : -t0 ∈ Ioi α' := by
          change - sSup K₁ < -t0
          have : t0 < sSup K₁ := by rwa [← mem_Iio, ← hK1_eq]
          linarith
        apply Subset.antisymm
        · intro z hz
          by_contra hnot_mem
          have hle : z ≤ α' := not_lt.mp hnot_mem
          have hlt : z < α' := lt_of_le_of_ne hle
            (fun h => hα'_not (h ▸ connectedComponentIn_subset _ (-t0) hz))
          have hord' := (isPreconnected_connectedComponentIn (F := f' ⁻¹' range g') (x := -t0)).ordConnected
          exact hα'_not (connectedComponentIn_subset _ (-t0) (hord'.out hz (mem_connectedComponentIn ht0') ⟨hlt.le, hmt0.le⟩))
        · exact hIoi_conn.subset_connectedComponentIn hmt0 hIoi_sub'
      have hPhi'_eq : ∀ z ∈ Ioi α', Function.invFun g' (f' z) = - φ (-z) := by
        intro z hz
        have hz_gt : - sSup K₁ < z := mem_Ioi.mp hz
        have hnz : -z ∈ K₁ := by rw [hK1_eq]; exact mem_Iio.mpr (by linarith)
        have hnzU : -z ∈ U := connectedComponentIn_subset U t0 hnz
        apply hg'Inj
        have hmem' : f' z ∈ range g' := by rw [hRange_g']; exact hnzU
        rw [Function.invFun_eq hmem']
        change f (-z) = g (- (- φ (-z)))
        rw [neg_neg, (hUprop (-z) hnzU).1]
      have hDeriv1' : ∀ z ∈ Ioi α', 0 < deriv (fun s => Function.invFun g' (f' s)) z := by
        intro z hz
        have hev : (fun s => Function.invFun g' (f' s)) =ᶠ[𝓝 z] (fun s => - φ (-s)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw
          exact hPhi'_eq w hw
        rw [hev.deriv_eq]
        have hz_gt : - sSup K₁ < z := mem_Ioi.mp hz
        have hnz : -z ∈ K₁ := by rw [hK1_eq]; exact mem_Iio.mpr (by linarith)
        have hd_phi : HasDerivAt φ (deriv φ (-z)) (-z) :=
          (((hLocPhi (-z) (connectedComponentIn_subset U t0 hnz)).2.1).differentiableAt (by simp)).hasDerivAt
        have hd_comp : HasDerivAt (fun s => - φ (-s)) (-(deriv φ (-z) * -1)) z :=
          (hd_phi.comp z (hasDerivAt_id z).neg).neg
        rw [hd_comp.deriv]
        linarith [hDeriv1 (-z) hnz]
      rcases gale_two_charts_oriented_right hf'Inj hf'Loc hg'Inj hg'Loc ht0' hK1'_eq hα'_not hDeriv1'
        with ⟨h, hhInj, hhLoc, hhRange⟩ | hS1
      · rw [hRange_f', hRange_g'] at hhRange
        exact Or.inl ⟨h, hhInj, hhLoc, hhRange⟩
      · exact Or.inr hS1
    · exfalso
      have hK1_univ : K₁ = univ := open_ordConnected_eq_univ hK1_ord hBelow hAbove
      apply hUne
      exact eq_univ_of_subset (by rw [← hK1_univ]; exact connectedComponentIn_subset U t0) rfl

-- Full Gale 2-chart overlap theorem (flipping g if deriv φ < 0 on K₁)
lemma gale_two_charts {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {f g : ℝ → N}
    (hfInj : Function.Injective f) (hfLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f)
    (hgInj : Function.Injective g) (hgLoc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g)
    (hInter : (range f ∩ range g).Nonempty) :
    (∃ h : ℝ → N, Function.Injective h ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ h ∧
      range h = range f ∪ range g) ∨
    Nonempty (N ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  by_cases hUuniv : f ⁻¹' range g = univ
  · refine Or.inl ⟨g, hgInj, hgLoc, ?_⟩
    ext y
    constructor
    · intro hy
      exact Or.inr hy
    · rintro (⟨t, rfl⟩ | hy)
      · have ht : t ∈ f ⁻¹' range g := by rw [hUuniv]; trivial
        exact ht
      · exact hy
  obtain ⟨_, ⟨t0, rfl⟩, ht0g⟩ := hInter
  have ht0 : t0 ∈ f ⁻¹' range g := ht0g
  obtain ⟨hU, _, hUprop, _, _, hLocPhi⟩ := transition_localDiffeo_and_deriv hfInj hfLoc hgInj hgLoc
  let K₁ := connectedComponentIn (f ⁻¹' range g) t0
  have hK1_open : IsOpen K₁ := hU.connectedComponentIn
  have hK1_smooth : ContDiffOn ℝ ∞ (fun t => Function.invFun g (f t)) K₁ :=
    fun t ht => ((hLocPhi t (connectedComponentIn_subset _ t0 ht)).2.1).contDiffWithinAt
  have hK1_dne : ∀ t ∈ K₁, deriv (fun s => Function.invFun g (f s)) t ≠ 0 :=
    fun t ht => (hLocPhi t (connectedComponentIn_subset _ t0 ht)).2.2
  rcases deriv_sign_on_ordConnected_open hK1_open isPreconnected_connectedComponentIn hK1_smooth hK1_dne
    with hpos | hneg
  · exact gale_two_charts_pos_deriv hfInj hfLoc hgInj hgLoc ht0 hUuniv hpos
  · -- Flip g to g ∘ rev so deriv becomes > 0!
    let rev : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { toFun := fun s => -s, invFun := fun s => -s,
        left_inv := neg_neg, right_inv := neg_neg,
        contMDiff_toFun := contDiff_neg.contMDiff, contMDiff_invFun := contDiff_neg.contMDiff }
    let g' := g ∘ rev
    have hg'Inj : Function.Injective g' := hgInj.comp neg_injective
    have hg'Loc : IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ g' :=
      fun s => localDiffeoAt_comp (rev.isLocalDiffeomorph s) (hgLoc (-s))
    have hRange_g' : range g' = range g := by
      ext y; exact ⟨fun ⟨s, hs⟩ => ⟨-s, hs⟩, fun ⟨s, hs⟩ => ⟨-s, by change g (- (-s)) = y; rwa [neg_neg]⟩⟩
    have ht0' : t0 ∈ f ⁻¹' range g' := by rwa [hRange_g']
    have hUne' : f ⁻¹' range g' ≠ univ := by rwa [hRange_g']
    have hK1'_eq : connectedComponentIn (f ⁻¹' range g') t0 = K₁ := by simp [K₁, hRange_g']
    have hPhi'_eq : ∀ z ∈ f ⁻¹' range g, Function.invFun g' (f z) = - Function.invFun g (f z) := by
      intro z hz
      apply hg'Inj
      rw [Function.invFun_eq (by rwa [hRange_g'] : f z ∈ range g')]
      change f z = g (- (- Function.invFun g (f z)))
      rw [neg_neg, (hUprop z hz).1]
    have hpos' : ∀ z ∈ connectedComponentIn (f ⁻¹' range g') t0,
        0 < deriv (fun s => Function.invFun g' (f s)) z := by
      rw [hK1'_eq]
      intro z hz
      have hzU : z ∈ f ⁻¹' range g := connectedComponentIn_subset _ t0 hz
      have hev : (fun s => Function.invFun g' (f s)) =ᶠ[𝓝 z] (fun s => - Function.invFun g (f s)) := by
        filter_upwards [hU.mem_nhds hzU] with w hw
        exact hPhi'_eq w hw
      rw [hev.deriv_eq]
      have hd_phi : HasDerivAt (fun s => Function.invFun g (f s))
          (deriv (fun s => Function.invFun g (f s)) z) z :=
        (((hLocPhi z hzU).2.1).differentiableAt (by simp)).hasDerivAt
      have hd_neg : HasDerivAt (fun s => - Function.invFun g (f s))
          (- deriv (fun s => Function.invFun g (f s)) z) z := hd_phi.neg
      rw [hd_neg.deriv]
      linarith [hneg z hz]
    rcases gale_two_charts_pos_deriv hfInj hfLoc hg'Inj hg'Loc ht0' hUne' hpos'
      with ⟨h, hhInj, hhLoc, hhRange⟩ | hS1
    · rw [hRange_g'] at hhRange
      exact Or.inl ⟨h, hhInj, hhLoc, hhRange⟩
    · exact Or.inr hS1

-- Finite connected chain induction over a Finset of line charts covering preconnected K₀
lemma finite_line_chart_chain {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {K₀ : Set N} (hK₀_conn : IsPreconnected K₀)
    (charts : Finset N) (f_of : N → ℝ → N)
    (hfInj : ∀ x ∈ charts, Function.Injective (f_of x))
    (hfLoc : ∀ x ∈ charts, IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ (f_of x))
    (_hCover : K₀ ⊆ ⋃ x ∈ charts, range (f_of x)) :
    ∀ (m : ℕ) (rem : Finset N) (f_acc : ℝ → N),
      rem ⊆ charts →
      rem.card ≤ m →
      Function.Injective f_acc →
      IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ f_acc →
      (K₀ ∩ range f_acc).Nonempty →
      K₀ ⊆ range f_acc ∪ ⋃ x ∈ rem, range (f_of x) →
      (∃ h : ℝ → N, Function.Injective h ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ h ∧ K₀ ⊆ range h) ∨
      Nonempty (N ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  intro m
  induction m with
  | zero =>
    intro rem f_acc _ hcard hf_acc_inj hf_acc_loc _ hSub
    have hrem0 : rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [hrem0] at hSub
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hSub
    exact Or.inl ⟨f_acc, hf_acc_inj, hf_acc_loc, hSub⟩
  | succ m ih =>
    intro rem f_acc hrem_sub hcard hf_acc_inj hf_acc_loc hMeet hSub
    by_cases hDone : K₀ ⊆ range f_acc
    · exact Or.inl ⟨f_acc, hf_acc_inj, hf_acc_loc, hDone⟩
    · -- Since K₀ is preconnected, K₀ ∩ range f_acc ≠ ∅, and K₀ \ range f_acc ≠ ∅,
      -- range f_acc MUST intersect ⋃ x ∈ rem, range (f_of x)!
      have hDiffNE : (K₀ ∩ ⋃ x ∈ rem, range (f_of x)).Nonempty := by
        obtain ⟨y, hyK, hyNot⟩ := not_subset.mp hDone
        rcases hSub hyK with hy1 | hy2
        · exact False.elim (hyNot hy1)
        · exact ⟨y, hyK, hy2⟩
      have hOpenRem : IsOpen (⋃ x ∈ rem, range (f_of x)) :=
        isOpen_biUnion fun x hx => (hfLoc x (hrem_sub hx)).isOpen_range
      have hInterAll : (K₀ ∩ (range f_acc ∩ ⋃ x ∈ rem, range (f_of x))).Nonempty :=
        hK₀_conn (range f_acc) (⋃ x ∈ rem, range (f_of x))
          hf_acc_loc.isOpen_range hOpenRem hSub hMeet hDiffNE
      obtain ⟨z, _, hz_acc, hz_rem⟩ := hInterAll
      obtain ⟨x₁, hx₁_rem, hz_x₁⟩ := mem_iUnion₂.mp hz_rem
      have hInterPair : (range f_acc ∩ range (f_of x₁)).Nonempty := ⟨z, hz_acc, hz_x₁⟩
      rcases gale_two_charts hf_acc_inj hf_acc_loc
          (hfInj x₁ (hrem_sub hx₁_rem)) (hfLoc x₁ (hrem_sub hx₁_rem)) hInterPair
        with ⟨h_new, hh_inj, hh_loc, hh_range⟩ | hS1
      · let rem' := rem.erase x₁
        have hrem'_sub : rem' ⊆ charts := (Finset.erase_subset x₁ rem).trans hrem_sub
        have hcard' : rem'.card ≤ m := by
          have hc : rem'.card = rem.card - 1 := Finset.card_erase_of_mem hx₁_rem
          have hpos : 0 < rem.card := Finset.card_pos.mpr ⟨x₁, hx₁_rem⟩
          omega
        have hMeet' : (K₀ ∩ range h_new).Nonempty := by
          obtain ⟨w, hwK, hwA⟩ := hMeet
          exact ⟨w, hwK, hh_range.symm ▸ Or.inl hwA⟩
        have hSub' : K₀ ⊆ range h_new ∪ ⋃ x ∈ rem', range (f_of x) := by
          intro y hyK
          rcases hSub hyK with hyA | hyR
          · exact Or.inl (hh_range.symm ▸ Or.inl hyA)
          · obtain ⟨x, hx_rem, hyx⟩ := mem_iUnion₂.mp hyR
            by_cases hxx1 : x = x₁
            · subst hxx1
              exact Or.inl (hh_range.symm ▸ Or.inr hyx)
            · exact Or.inr (mem_iUnion₂.mpr ⟨x, Finset.mem_erase.mpr ⟨hxx1, hx_rem⟩, hyx⟩)
        exact ih rem' h_new hrem'_sub hcard' hh_inj hh_loc hMeet' hSub'
      · exact Or.inr hS1

-- Smooth 1-dimensional Poincaré conjecture on Type 0 (and then Type u via small model!)
lemma smooth_conjecture_for_one_small : SmoothConjectureFor.{0} 1 := by
  classical
  intro N _ _ _ _ e
  let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hfin : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have : PathConnectedSpace S1 :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hfin) 0 zero_le_one)
  have : PathConnectedSpace N := by
    obtain ⟨F⟩ := e.left_inv
    refine ⟨(inferInstance : Nonempty S1).map e.symm, fun x y => ?_⟩
    have hx : Joined (e.symm (e x)) x := ⟨F.evalAt x⟩
    have hy : Joined (e.symm (e y)) y := ⟨F.evalAt y⟩
    exact hx.symm.trans (((PathConnectedSpace.joined (e x) (e y)).map e.symm.continuous).trans hy)
  let K₀ : Set N := range e.symm
  have hK₀_compact : IsCompact K₀ := isCompact_range e.symm.continuous
  have hK₀_conn : IsPreconnected K₀ := by
    dsimp [K₀]
    rw [← image_univ]
    exact isPreconnected_univ.image e.symm e.symm.continuous.continuousOn
  choose f_of hf_inj hf_loc hf_mem using fun x : N => exists_line_chart_through x
  have hOpenCover : ∀ x : N, IsOpen (range (f_of x)) := fun x => (hf_loc x).isOpen_range
  have hSubCover : K₀ ⊆ ⋃ x : N, range (f_of x) := fun x _ => mem_iUnion.mpr ⟨x, hf_mem x⟩
  obtain ⟨charts, hChartsCover⟩ := hK₀_compact.elim_finite_subcover (fun x => range (f_of x)) hOpenCover hSubCover
  obtain ⟨s0⟩ := (inferInstance : Nonempty S1)
  have hs0_in : e.symm s0 ∈ ⋃ x ∈ charts, range (f_of x) := hChartsCover (mem_range_self s0)
  obtain ⟨x0, hx0_charts, hx0_mem⟩ := mem_iUnion₂.mp hs0_in
  have hMeet0 : (K₀ ∩ range (f_of x0)).Nonempty := ⟨e.symm s0, mem_range_self s0, hx0_mem⟩
  have hSub0 : K₀ ⊆ range (f_of x0) ∪ ⋃ x ∈ charts.erase x0, range (f_of x) := by
    intro y hyK
    obtain ⟨x, hx_c, hyx⟩ := mem_iUnion₂.mp (hChartsCover hyK)
    by_cases hxx0 : x = x0
    · subst hxx0; exact Or.inl hyx
    · exact Or.inr (mem_iUnion₂.mpr ⟨x, Finset.mem_erase.mpr ⟨hxx0, hx_c⟩, hyx⟩)
  rcases finite_line_chart_chain hK₀_conn charts f_of
      (fun x _ => hf_inj x) (fun x _ => hf_loc x) hChartsCover
      charts.card (charts.erase x0) (f_of x0) (Finset.erase_subset x0 charts)
      (Finset.card_erase_le) (hf_inj x0) (hf_loc x0) hMeet0 hSub0
    with ⟨h, hhInj, hhLoc, hK₀_sub_h⟩ | hS1
  · -- Contradict not_retract_sphere1_through_real!
    exfalso
    let V := range h
    have hV_real : Nonempty (ℝ ≃ₜ V) := line_chart_homeomorph_range hhInj hhLoc
    let g : C(S1, V) := ⟨fun y => ⟨e.symm y, hK₀_sub_h (mem_range_self y)⟩,
      e.symm.continuous.subtype_mk _⟩
    let r : C(V, S1) := e.toFun.restrict V
    exact not_retract_sphere1_through_real hV_real g r e.right_inv
  · exact hS1

end OpenOrdConnectedAndTransitions

section SphereSimplyConnectedGeTwo

lemma sphere_simplyConnected_ge_two {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E) 1
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let radial : E → E := fun y => ‖y‖⁻¹ • y
  have radial_mem : ∀ (y : E), y ≠ 0 → radial y ∈ sphere (0 : E) 1 := by
    intro y hy
    have hn0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    change dist (radial y) 0 = 1
    rw [dist_zero_right, show radial y = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ hn0.ne']
  have radial_fixed : ∀ (x : S), radial (x : E) = x := by
    intro x
    change ‖(x : E)‖⁻¹ • (x : E) = (x : E)
    rw [norm_eq_of_mem_sphere x, inv_one, one_smul]
  have radial_continuous : ContinuousOn radial ({0}ᶜ : Set E) :=
    (continuous_norm.continuousOn.inv₀
      (fun _ hy => norm_ne_zero_iff.2 (by simpa using hy))).smul continuous_id.continuousOn
  have radial_ratio : ∀ (u : E), u ≠ 0 → radial u i2 / radial u i1 = u i2 / u i1 := by
    intro u hu
    change ((‖u‖ : ℝ)⁻¹ * u i2) / ((‖u‖ : ℝ)⁻¹ * u i1) = _
    exact mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hu))
  have bernstein_coord : ∀ (k : ℕ) (f : C(I, E)),
      ∃ P : ℝ[X], ∀ t : I, P.eval (t : ℝ) = bernsteinApproximation k f t i0 := by
    intro k f
    let l : E →L[ℝ] ℝ := EuclideanSpace.proj i0
    refine ⟨∑ j : Fin (k + 1), C (l (f (bernstein.z j))) * bernsteinPolynomial ℝ k j, fun t => ?_⟩
    change _ = l (bernsteinApproximation k f t)
    rw [bernsteinApproximation.apply, map_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    simp [bernstein, Polynomial.toContinuousMapOn, Polynomial.toContinuousMap, mul_comm]
  have omits_point : ∀ (g : C(I, E)), (∀ t, g t ≠ 0) → ∀ (P : ℝ[X]),
      (∀ t : I, P.eval (t : ℝ) = g t i0) → ∃ y : S, ∀ t : I, radial (g t) ≠ (y : E) := by
    intro g hg_ne P hP
    by_cases h : P = 0
    · let w : E := WithLp.toLp 2 (fun i => if i = i0 then 1 else 0)
      have hw0 : w i0 = 1 := by simp [w]
      have hw : w ≠ 0 := by
        intro he
        have h0 := congrArg (fun x : E => x i0) he
        simp only [hw0] at h0
        norm_num at h0
      refine ⟨⟨radial w, radial_mem w hw⟩, fun t he => ?_⟩
      have h0 : g t i0 = 0 := by simp [← hP t, h]
      have he0 := congrArg (fun x : E => x i0) he
      change ‖g t‖⁻¹ * g t i0 = ‖w‖⁻¹ * w i0 at he0
      have hp : 0 < (‖w‖ : ℝ)⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
      rw [h0, mul_zero, hw0, mul_one] at he0
      exact hp.ne' he0.symm
    · have ht : Set.Finite {t : I | P.eval (t : ℝ) = 0} :=
        (Polynomial.finite_setOfPred_isRoot h).preimage Subtype.val_injective.injOn
      let ratio (t : I) := g t i2 / g t i1
      obtain ⟨r, hr⟩ := (ht.image ratio).exists_notMem
      let w : E := WithLp.toLp 2 (fun i => if i = i1 then 1 else if i = i2 then r else 0)
      have hw0 : w i0 = 0 := by simp [w, h01, h02]
      have hw1 : w i1 = 1 := by simp [w]
      have hw2 : w i2 = r := by simp [w, h12.symm]
      have hw : w ≠ 0 := by
        intro he
        have h1 := congrArg (fun x : E => x i1) he
        simp only [hw1] at h1
        norm_num at h1
      refine ⟨⟨radial w, radial_mem w hw⟩, fun t he => ?_⟩
      have he0 := congrArg (fun x : E => x i0) he
      change ‖g t‖⁻¹ * g t i0 = ‖w‖⁻¹ * w i0 at he0
      have ht0 : P.eval (t : ℝ) = 0 := by
        rw [hP]
        rw [hw0, mul_zero] at he0
        exact (mul_eq_zero.1 he0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hg_ne t)))
      have heR := congrArg (fun x : E => x i2 / x i1) he
      simp only at heR
      rw [radial_ratio _ (hg_ne t), radial_ratio w hw, hw1, hw2] at heR
      change ratio t = r / 1 at heR
      exact hr ⟨t, ht0, by simpa using heR⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_cast; omega) (0 : E) zero_le_one), ?_⟩
  intro x p
  let f : C(I, E) := ⟨fun t => (p t : E), continuous_subtype_val.comp p.continuous⟩
  have hnear : ∀ᶠ k in atTop, dist (bernsteinApproximation k f) f < 1 :=
    (Metric.tendsto_nhds.1 (bernsteinApproximation_uniform f)) 1 zero_lt_one
  obtain ⟨m', hm⟩ := eventually_atTop.1 hnear
  let k := m' + 1
  let g := bernsteinApproximation k f
  have hclose (t : I) : dist (g t) (f t) < 1 :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (hm k (Nat.le_succ m'))
  have g_zero : g 0 = (x : E) := by simp [g, f, p.source]
  have g_one : g 1 = (x : E) := by
    rw [show g 1 = f 1 from bernsteinApproximation.apply_one (by simp [k]) f]
    exact congrArg Subtype.val p.target
  let B (u : I × I) : E := f u.2 + (u.1 : ℝ) • (g u.2 - f u.2)
  have B_cont : Continuous B := by unfold B; fun_prop
  have B_ne (u : I × I) : B u ≠ 0 := by
    intro h
    have hneg : (u.1 : ℝ) • (g u.2 - f u.2) = -(f u.2) := eq_neg_of_add_eq_zero_right h
    have hnorm : ‖(u.1 : ℝ) • (g u.2 - f u.2)‖ = 1 := by
      rw [hneg, norm_neg]; exact norm_eq_of_mem_sphere (p u.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u.1.2.1, ← dist_eq_norm] at hnorm
    nlinarith [u.1.2.2, dist_nonneg (x := g u.2) (y := f u.2), hclose u.2]
  have g_ne (t : I) : g t ≠ 0 := by simpa [B] using B_ne (1, t)
  have g_radial_cont : Continuous (fun t => radial (g t)) :=
    radial_continuous.comp_continuous g.continuous (fun t => by simpa using g_ne t)
  let q : Path x x :=
    { toFun := fun t => ⟨radial (g t), radial_mem _ (g_ne t)⟩
      continuous_toFun := g_radial_cont.subtype_mk _
      source' := Subtype.ext (by simpa [g_zero] using radial_fixed x)
      target' := Subtype.ext (by simpa [g_one] using radial_fixed x) }
  have B_radial_cont : Continuous (fun u => radial (B u)) :=
    radial_continuous.comp_continuous B_cont (fun u => by simpa using B_ne u)
  have hpq : p.Homotopic q := ⟨{
    toFun := fun u => ⟨radial (B u), radial_mem _ (B_ne u)⟩
    continuous_toFun := B_radial_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simpa [B, f] using radial_fixed (p t))
    map_one_left := fun t => Subtype.ext (by simp [B, q])
    prop' := fun t u hu => by
      rcases (show u = 0 ∨ u = 1 by simpa using hu) with rfl | rfl
      · apply Subtype.ext; simp [B, f, g_zero, p.source, radial_fixed x]
      · apply Subtype.ext; simp [B, f, g_one, p.target, radial_fixed x] }⟩
  obtain ⟨P, hP⟩ := bernstein_coord k f
  obtain ⟨y, hy⟩ := omits_point g g_ne P hP
  have hy_sub : ∀ t : I, q t ≠ y := fun t he => hy t (congrArg Subtype.val he)
  -- Punctured sphere is homeomorphic to (ℝ ∙ y)ᗮ via stereographic, hence contractible -> simply connected!
  have hPunctSC : SimplyConnectedSpace ↥(({y} : Set S)ᶜ) := by
    let est := stereographic (norm_eq_of_mem_sphere y)
    have hs : est.source = ({y} : Set S)ᶜ := stereographic_source (norm_eq_of_mem_sphere y)
    have ht : est.target = Set.univ := stereographic_target (norm_eq_of_mem_sphere y)
    let h := (Homeomorph.setCongr hs.symm).trans
      (est.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
    have : SimplyConnectedSpace ↥((ℝ ∙ (y : E))ᗮ) := SimplyConnectedSpace.ofContractible _
    exact h.toHomotopyEquiv.simplyConnectedSpace
  let x' : ↥(({y} : Set S)ᶜ) := ⟨x, by simpa [q.source] using hy_sub 0⟩
  have hmem (t : I) : q t ∈ ({y} : Set S)ᶜ := by simpa using hy_sub t
  let q' : Path x' x' :=
    { toFun := fun t => ⟨q t, hmem t⟩
      continuous_toFun := q.continuous.subtype_mk hmem
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q' (Path.refl x')
  let incl : C(↥(({y} : Set S)ᶜ), S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : q'.map incl.continuous = q := by ext t; rfl
  have hr : (Path.refl x').map incl.continuous = Path.refl x := by ext t; rfl
  refine hpq.trans ⟨?_⟩
  simpa only [hq, hr] using H.map incl

end SphereSimplyConnectedGeTwo

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive homogeneity forces the derivative at the vertex to determine the entire map. -/
theorem derivative_of_positive_homogeneous {f : E → F} {L : E →L[ℝ] F}
    (hf : HasFDerivAt f L 0) (h : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x) (x : E) :
    L x = f x := by
  have line (v : E) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have post : HasDerivAt (fun t : ℝ => t • f x) (f x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (f x)
  have comp := hf.comp_hasDerivAt_of_eq 0 (line x) (by simp)
  have other : HasDerivWithinAt (fun t : ℝ => f (t • x)) (f x) (Ici 0) 0 :=
    post.hasDerivWithinAt.congr_of_mem (fun t ht => h t ht x) (by simp)
  exact (comp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (other.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem differentiableAt_zero_iff_linear {f : E → F}
    (h : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x) :
    DifferentiableAt ℝ f 0 ↔ ∃ L : E →L[ℝ] F, ∀ x, f x = L x := by
  constructor
  · intro hf
    exact ⟨_, fun x => (derivative_of_positive_homogeneous hf.hasFDerivAt h x).symm⟩
  · rintro ⟨L, hL⟩
    have he : f = L := funext hL
    rw [he]
    exact L.differentiableAt

theorem cone_is_orthogonal {f : E → E}
    (h : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x)
    (hnorm : ∀ x, ‖f x‖ = ‖x‖) (hsurj : Function.Surjective f) :
    DifferentiableAt ℝ f 0 ↔ ∃ A : E ≃ₗᵢ[ℝ] E, ∀ x, f x = A x := by
  constructor
  · intro hf
    obtain ⟨L, hL⟩ := (differentiableAt_zero_iff_linear h).mp hf
    let a : E →ₗᵢ[ℝ] E := ⟨L.toLinearMap, fun x => (congrArg norm (hL x).symm).trans (hnorm x)⟩
    have ha : Function.Surjective a := by simpa only [show (⇑a : E → E) = f from (funext hL).symm] using hsurj
    exact ⟨LinearIsometryEquiv.ofSurjective a ha, hL⟩
  · rintro ⟨A, hA⟩
    exact (differentiableAt_zero_iff_linear h).mpr ⟨A.toContinuousLinearEquiv.toContinuousLinearMap, hA⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_linear_homogeneous (q : E ≃L[ℝ] E) (r : ℝ) (hr : 0 ≤ r) (x : E) :
    (‖r • x‖ / ‖q (r • x)‖) • q (r • x) = r • ((‖x‖ / ‖q x‖) • q x) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  by_cases hx : x = 0
  · simp [hx]
  have hq : q x ≠ 0 := by simpa using hx
  simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, smul_smul]
  congr 1
  field_simp [hr0, norm_ne_zero_iff.mpr hq]

/-- The homogeneous extension of a normalized linear change is differentiable
at the origin exactly when the linear map is a similarity. -/
theorem normalized_cone_differentiable_iff_similarity (B : E ≃L[ℝ] E) :
    DifferentiableAt ℝ (fun x => (‖x‖ / ‖B x‖) • B x) 0 ↔
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖B x‖ = c * ‖x‖ := by
  let f := fun x => (‖x‖ / ‖B x‖) • B x
  have hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x := normalized_linear_homogeneous B
  constructor
  · intro hd
    obtain ⟨L, hL⟩ := (differentiableAt_zero_iff_linear hom).mp hd
    let K := B.symm.toLinearEquiv.toLinearMap.comp L.toLinearMap
    have hkx (x : E) : K x = (‖x‖ / ‖B x‖) • x := by
      change B.symm (L x) = _
      rw [← hL]
      change B.symm ((‖x‖ / ‖B x‖) • B x) = _
      rw [map_smul, B.symm_apply_apply]
    obtain ⟨k, hk⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := K) fun x => by
      by_cases hx : x = 0
      · simp [hx, linearIndependent_fin2]
      · intro hi
        exact (LinearIndependent.pair_iff' hx).mp hi _ (hkx x).symm
    have hval (x : E) (hx : x ≠ 0) : k = ‖x‖ / ‖B x‖ := by
      apply smul_left_injective ℝ hx
      have he := hkx x
      rw [hk] at he
      exact he
    by_cases triv : ∀ x : E, x = 0
    · exact ⟨1, zero_lt_one, fun x => by simp [triv x]⟩
    · push Not at triv
      obtain ⟨z,hz⟩ := triv
      have hp : 0 < k := by rw [hval z hz]; exact div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr (by simpa using hz))
      refine ⟨k⁻¹, inv_pos.mpr hp, fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · have hn : ‖B x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx)
        rw [hval x hx]
        field_simp [norm_ne_zero_iff.mpr hx, hn]
  · rintro ⟨c,hc,hB⟩
    apply (differentiableAt_zero_iff_linear hom).mpr
    refine ⟨c⁻¹ • B.toContinuousLinearMap, fun x => ?_⟩
    change (‖x‖ / ‖B x‖) • B x = c⁻¹ • B x
    by_cases hx : x = 0
    · simp [hx]
    · rw [hB]
      congr 1
      field_simp [hc.ne', norm_ne_zero_iff.mpr hx]

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_direction {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  simp [norm_smul, norm_ne_zero_iff.mpr hx]

theorem positive_homogeneous_reconstruct (v : E → E)
    (hv : ∀ (r : ℝ), 0 ≤ r → ∀ x, v (r • x) = r • v x) (x : E) :
    v x = ‖x‖ • v (‖x‖⁻¹ • x) := by
  by_cases hx : x = 0
  · have hz := hv 0 (le_refl _) (0 : E)
    simpa [hx] using hz
  · rw [← hv _ (norm_nonneg _), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem on_sphere_determines_cone {v w : E → E}
    (hv : ∀ (r : ℝ), 0 ≤ r → ∀ x, v (r • x) = r • v x)
    (hw : ∀ (r : ℝ), 0 ≤ r → ∀ x, w (r • x) = r • w x)
    (h : ∀ u, ‖u‖ = 1 → v u = w u) (x : E) : v x = w x := by
  rw [positive_homogeneous_reconstruct v hv x, positive_homogeneous_reconstruct w hw x]
  by_cases hx : x = 0
  · simp [hx]
  · rw [h _ (unit_direction hx)]

theorem inverse_positive_homogeneous (v : E ≃ E)
    (hv : ∀ (r : ℝ), 0 ≤ r → ∀ x, v (r • x) = r • v x) (r : ℝ) (hr : 0 ≤ r) (x : E) :
    v.symm (r • x) = r • v.symm x := by
  apply v.injective
  rw [v.apply_symm_apply, hv r hr, v.apply_symm_apply]

theorem jointly_smooth_of_unit_directions (v : ℝ → E → E)
    (hv : ∀ s (r : ℝ), 0 ≤ r → ∀ x, v s (r • x) = r • v s x)
    (s : ℝ) (hs : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (s,u))
    {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (s,x) := by
  let direction (z : ℝ × E) := ‖z.2‖⁻¹ • z.2
  have hn : ContDiffAt ℝ ∞ (fun z : ℝ × E => ‖z.2‖) (s,x) := contDiffAt_snd.norm ℝ hx
  have hd : ContDiffAt ℝ ∞ direction (s,x) := (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_snd
  have he := (hs _ (unit_direction hx)).comp (f := fun z : ℝ × E => (z.1, direction z)) (s,x)
    (contDiffAt_fst.prodMk hd)
  apply (hn.smul he).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun z => positive_homogeneous_reconstruct (v z.1) (hv z.1) z.2

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smooth_radial_interpolation (t : E ≃ₜ E)
    (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E)
    (hzero : ∀ x, A 0 x = a x) (hone : ∀ x, A 1 x = t x)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, ‖A s x‖ = ‖x‖)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, ∀ x : E, x ≠ 0 →
      ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,x) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s,x)) :
    ∃ D : E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E,
      (∀ x, ‖D x‖ = ‖x‖) ∧
      (∀ x, ‖x‖ ≤ 1/4 → D x = a x) ∧ (∀ x, 1/2 ≤ ‖x‖ → D x = t x) := by
  let w (x : E) := Real.smoothTransition (8 * ‖x‖^2 - 1)
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  have hrange (x : E) : w x ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have inner (x : E) (hx : ‖x‖ ≤ 1/4) : w x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (show 0 ≤ (1/4:ℝ)-‖x‖ by linarith)]
  have outer (x : E) (hx : 1/2 ≤ ‖x‖) : w x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hx]
  let F (x : E) := A (w x) x
  let G (x : E) := (A (w x)).symm x
  have fnorm (x : E) : ‖F x‖ = ‖x‖ := hr _ (hrange x) x
  have gnorm (x : E) : ‖G x‖ = ‖x‖ := by
    simpa [G] using (hr _ (hrange x) (G x)).symm
  have wi {x y : E} (h : ‖x‖ = ‖y‖) : w x = w y := by simp only [w, h]
  have linv (x : E) : G (F x) = x := by
    change (A (w (F x))).symm (A (w x) x) = x
    rw [wi (fnorm x), Equiv.symm_apply_apply]
  have rinv (x : E) : F (G x) = x := by
    change A (w (G x)) ((A (w x)).symm x) = x
    rw [wi (gnorm x), Equiv.apply_symm_apply]
  have gz (x : E) : (A 0).symm x = a.symm x := by
    apply (A 0).injective
    rw [Equiv.apply_symm_apply, hzero, a.apply_symm_apply]
  have small : ∀ᶠ y : E in 𝓝 0, ‖y‖ < 1/4 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have getSmooth (v : ℝ → E → E) (b : E ≃ₗᵢ[ℝ] E) (h0 : ∀ x, v 0 x = b x)
      (hv : ∀ s ∈ Icc (0:ℝ) 1, ∀ x : E, x ≠ 0 →
        ContDiffAt ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (s,x)) :
      ContDiff ℝ ∞ (fun x => v (w x) x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply b.toContinuousLinearEquiv.contDiff.contDiffAt.congr_of_eventuallyEq
      filter_upwards [small] with y hy
      change v (w y) y = b y
      rw [inner y hy.le, h0]
    · exact (hv _ (hrange x) x hx).comp (f := fun y => (w y, y)) x
        (hw.contDiffAt.prodMk contDiffAt_id)
  have hF : ContDiff ℝ ∞ F := getSmooth (fun s x => A s x) a hzero (fun s st x hx => (hs s st x hx).1)
  have hG : ContDiff ℝ ∞ G := getSmooth (fun s x => (A s).symm x) a.symm gz (fun s st x hx => (hs s st x hx).2)
  let D : E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E :=
    { toEquiv := ⟨F, G, linv, rinv⟩
      contMDiff_toFun := hF.contMDiff
      contMDiff_invFun := hG.contMDiff }
  exact ⟨D, fnorm, fun x hx => (congrArg (fun s => A s x) (inner x hx)).trans (hzero x),
    fun x hx => (congrArg (fun s => A s x) (outer x hx)).trans (hone x)⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Choose a linear isometry in the same component of the general linear
group by normalizing the images of a right singular vector basis. The entire
straight segment to the original linear map is nonsingular. -/
theorem regular_segment_from_isometry (B : E ≃L[ℝ] E) :
    ∃ a : E ≃ₗᵢ[ℝ] E, ∀ s ∈ Icc (0:ℝ) 1,
      Function.Bijective (((1-s) • a.toContinuousLinearEquiv.toContinuousLinearMap +
        s • B.toContinuousLinearMap) : E →L[ℝ] E) := by
  classical
  let L := B.toLinearEquiv.toLinearMap
  let T := (LinearMap.adjoint L).comp L
  have hs : T.IsSymmetric := (LinearMap.isPositive_adjoint_comp_self L).isSymmetric
  let b := hs.eigenvectorBasis rfl
  let v := fun i => B (b i)
  have hn (i) : v i ≠ 0 := by
    simpa [v] using b.toBasis.ne_zero i
  have horth : Pairwise fun i j => inner ℝ (v i) (v j) = 0 := by
    intro i j hij
    have he : T (b j) = (hs.eigenvalues rfl j) • b j := hs.apply_eigenvectorBasis rfl j
    calc
      inner ℝ (v i) (v j) = inner ℝ (b i) (T (b j)) :=
        (LinearMap.adjoint_inner_right L (b i) (L (b j))).symm
      _ = 0 := by rw [he, real_inner_smul_right, b.orthonormal.2 hij, mul_zero]
  have card : Module.finrank ℝ E = Fintype.card (Fin (Module.finrank ℝ E)) := by simp
  let c := gramSchmidtOrthonormalBasis (𝕜 := ℝ) card v
  have hc (i) : c i = ‖v i‖⁻¹ • v i := gramSchmidtOrthonormalBasis_apply_of_orthogonal card horth (hn i)
  have hv (i) : v i = ‖v i‖ • c i := by rw [hc, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn i)), one_smul]
  let a := b.equiv c (Equiv.refl _)
  refine ⟨a, fun s st => ?_⟩
  let S : E →L[ℝ] E := (1-s) • a.toContinuousLinearEquiv.toContinuousLinearMap + s • B.toContinuousLinearMap
  let w := fun i => 1-s+s*‖v i‖
  have hp (i) : 0 < w i := by
    by_cases h : s = 0
    · simp [w,h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr st.2)
        (mul_pos (lt_of_le_of_ne st.1 (Ne.symm h)) (norm_pos_iff.mpr (hn i)))
  have hd (i) : S (b i) = w i • c i := by
    change (1-s) • a (b i) + s • v i = (1-s+s*‖v i‖) • c i
    rw [show a (b i) = c i from b.equiv_apply_basis c (Equiv.refl _) i, add_smul, mul_smul, ← hv i]
  have surj : Function.Surjective S := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← c.toBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨(w i)⁻¹ • b i, by change S ((w i)⁻¹ • b i) = c i; rw [map_smul, hd, smul_smul, inv_mul_cancel₀ (hp i).ne', one_smul]⟩
  exact ⟨S.toLinearMap.injective_iff_surjective.mpr surj, surj⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every normalized invertible linear change of directions extends over a
disk, including changes for which its homogeneous cone is singular at zero. -/
theorem fill_normalized_linear_twist (t : E ≃ₜ E)
    (ht : ∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x)
    (B : E ≃L[ℝ] E) (hB : ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) :
    ∃ (a : E ≃ₗᵢ[ℝ] E) (D : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E),
      (∀ x, ‖D x‖ = ‖x‖) ∧ (∀ x, ‖x‖ ≤ 1/4 → D x = a x) ∧
      (∀ x, 1/2 ≤ ‖x‖ → D x = t x) := by
  classical
  obtain ⟨a, step⟩ := regular_segment_from_isometry B
  let C (s : ℝ) : E →L[ℝ] E :=
    (1 - Real.smoothTransition s) • a.toContinuousLinearEquiv.toContinuousLinearMap +
    Real.smoothTransition s • B.toContinuousLinearMap
  have hC (s : ℝ) : Function.Bijective (C s) :=
    step _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let L (s : ℝ) := ContinuousLinearEquiv.ofBijective (C s)
    (LinearMap.ker_eq_bot.mpr (hC s).1) (LinearMap.range_eq_top.mpr (hC s).2)
  have lin (s : ℝ) (x : E) : L s x = C s x := rfl
  have l0 (x : E) : L 0 x = a x := by rw [lin]; simp [C]
  have l1 (x : E) : L 1 x = B x := by rw [lin]; simp [C]
  have smoothL : ContDiff ℝ ∞ (fun s => (L s).toContinuousLinearMap) := by
    change ContDiff ℝ ∞ C
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  have smoothInv : ContDiff ℝ ∞ (fun s => (L s).symm.toContinuousLinearMap) := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hh := (contDiffAt_map_inverse (n := ∞) (L s)).comp
      (f := fun q => (L q).toContinuousLinearMap) s smoothL.contDiffAt
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using hh
  let R (q : E ≃L[ℝ] E) (x : E) := (‖x‖ / ‖q x‖) • q x
  have rn (q : E ≃L[ℝ] E) (x : E) : ‖R q x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [R,hx]
    · have hq : q x ≠ 0 := by simpa using hx
      simp [R, norm_smul, norm_ne_zero_iff.mpr hq]
  have rh (q : E ≃L[ℝ] E) (r : ℝ) (hr : 0 ≤ r) (x : E) : R q (r • x) = r • R q x :=
    normalized_linear_homogeneous q r hr x
  have ri (q : E ≃L[ℝ] E) (x : E) : R q.symm (R q x) = x := by
    by_cases hx : x = 0
    · simp [R,hx]
    have hq : q x ≠ 0 := by simpa using hx
    change R q.symm ((‖x‖ / ‖q x‖) • q x) = x
    rw [rh q.symm _ (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp only [R, q.symm_apply_apply, smul_smul]
    convert! (one_smul ℝ x) using 2
    field_simp [norm_ne_zero_iff.mpr hq, norm_ne_zero_iff.mpr hx]
  let A (s : ℝ) : E ≃ E := ⟨R (L s), R (L s).symm, ri (L s), ri (L s).symm⟩
  have sm (q : ℝ → E ≃L[ℝ] E) (hq : ContDiff ℝ ∞ (fun s => (q s).toContinuousLinearMap))
      (s : ℝ) (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℝ × E => R (q z.1) z.2) (s,x) := by
    have hval : ContDiffAt ℝ ∞ (fun z : ℝ × E => q z.1 z.2) (s,x) :=
      (hq.comp contDiff_fst).contDiffAt.clm_apply contDiffAt_snd
    have hn : q s x ≠ 0 := by simpa using hx
    exact ((contDiffAt_snd.norm ℝ hx).div (hval.norm ℝ hn) (norm_ne_zero_iff.mpr hn)).smul hval
  have ha (x) : A 0 x = a x := by
    change (‖x‖ / ‖L 0 x‖) • L 0 x = a x
    by_cases hx : x = 0
    · simp [hx,l0]
    · rw [l0, a.norm_map, div_self (norm_ne_zero_iff.mpr hx), one_smul]
  have ht1 (x) : A 1 x = t x := by
    apply on_sphere_determines_cone (rh (L 1)) ht
    intro u hu
    change (‖u‖ / ‖L 1 u‖) • L 1 u = t u
    rw [hu, one_div, l1, hB u hu]
  exact ⟨a, smooth_radial_interpolation t a A ha ht1 (fun s _ x => rn (L s) x)
    (fun s _ x hx => ⟨sm L smoothL s x hx, sm (fun v => (L v).symm) smoothInv s x hx⟩)⟩

end

section

variable {n : ℕ} {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]

/-- Test smoothness after a parametrization by a local diffeomorphism. -/
theorem smooth_from_chart (j : P → X) (f : X → Y) (p : P)
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j p)
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (f ∘ j) p) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (j p) := by
  have hi := hj.localInverse_left_inv hj.localInverse_mem_target
  apply (hf.comp_of_eq hj.localInverse_contMDiffAt hi).congr_of_eventuallyEq
  filter_upwards [hj.localInverse_eventuallyEq_right] with y hy
  exact congrArg f hy.symm

theorem smooth_pair_from_charts (f : X ≃ₜ Y) (j : P → X) (g : P → Y) (p : P)
    (hj : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j p)
    (hg : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g p)
    (h : ∀ x, f (j x) = g x) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (j p) ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f (j p)) := by
  constructor
  · apply smooth_from_chart j f p hj
    simpa only [show (⇑f ∘ j) = g from funext h] using hg.contMDiffAt
  · rw [h p]
    apply smooth_from_chart g f.symm p hg
    have hinv : (⇑f.symm ∘ g) = j := funext fun z => by
      change f.symm (g z) = j z
      rw [← h, f.symm_apply_apply]
    simpa only [hinv] using hj.contMDiffAt

/-- A correction supported in a compact coordinate ball gives a diffeomorphism
between the two manifolds once their parametrizations agree smoothly on that ball. -/
theorem glue_compact_chart [T2Space X]
    (h : OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ X) (f : X ≃ₜ Y)
    (t : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n,𝓡 n⟯ EuclideanSpace ℝ (Fin n))
    (hn : ∀ x, ‖D x‖ = ‖x‖) (hc : ∀ x, 1/2 ≤ ‖x‖ → D x = t x) :
    let j := fun x : EuclideanSpace ℝ (Fin n) => h (x : OnePoint _)
    (∀ x, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) →
    (∀ x, ‖x‖ < 1 → IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z => f (j (t.symm z))) x) →
    (∀ y, y ∉ j '' closedBall 0 (1/2) →
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f y)) →
    Nonempty (X ≃ₘ⟮𝓡 n,𝓡 n⟯ Y) := by
  intro j hj hlocal hout
  let k := D.toHomeomorph.trans t.symm
  let d := ((h.symm.trans k.onePointCongr).trans h).trans f
  let g := fun x => f (j (t.symm x))
  have hfinite (x : EuclideanSpace ℝ (Fin n)) : d (j x) = g (D x) := by
    change f (h (k.onePointCongr (h.symm (h (x : OnePoint _))))) = _
    rw [h.symm_apply_apply]
    rfl
  let core := j '' closedBall 0 (1/2)
  have closed : IsClosed core :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1/2)).image
      (h.continuous.comp OnePoint.continuous_coe)).isClosed
  have agrees (y : X) (hy : y ∉ core) : d y = f y := by
    obtain ⟨q, rfl⟩ := h.surjective y
    induction q using OnePoint.rec with
    | infty =>
      change f (h (k.onePointCongr (h.symm (h _)))) = _
      rw [h.symm_apply_apply]
      rfl
    | coe x =>
      have hx : 1/2 ≤ ‖x‖ := by
        by_contra! hl
        exact hy ⟨x, mem_closedBall_zero_iff.mpr hl.le, rfl⟩
      change d (j x) = f (j x)
      rw [hfinite, hc x hx]
      exact congrArg (fun u => f (j u)) (t.symm_apply_apply x)
  have both (y : X) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ d y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ d.symm (d y) := by
    by_cases hy : y ∈ core
    · obtain ⟨x, hx, rfl⟩ := hy
      have hx' : ‖x‖ ≤ 1/2 := mem_closedBall_zero_iff.mp hx
      have hg := hlocal (D x) (by rw [hn]; linarith)
      exact smooth_pair_from_charts d j (g ∘ D) x (hj x) (IsLocalDiffeomorphAt.comp (K := 𝓡 n) (P := Y) (D.isLocalDiffeomorph x) hg) hfinite
    · have nh : coreᶜ ∈ 𝓝 y := closed.isOpen_compl.mem_nhds hy
      obtain ⟨hfor, hinv⟩ := hout y hy
      constructor
      · exact hfor.congr_of_eventuallyEq (eventuallyEq_of_mem nh agrees)
      · rw [← agrees y hy] at hinv
        apply hinv.congr_of_eventuallyEq
        have hm : coreᶜ ∈ 𝓝 (d.symm (d y)) := by simpa using nh
        filter_upwards [d.symm.continuous.continuousAt hm] with z hz
        apply f.injective
        rw [← agrees (d.symm z) hz, d.apply_symm_apply, f.apply_symm_apply]
  exact ⟨{ toEquiv := d.toEquiv
           contMDiff_toFun := fun x => (both x).1
           contMDiff_invFun := fun x => by simpa using (both (d.symm x)).2 }⟩

end

section

theorem smooth_stereographic_compactification (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    ∃ h : OnePoint E ≃ₜ S,
      ∀ x : E, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z : E => h (z : OnePoint E)) x := by
  intro E S
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let pole : S := ⟨EuclideanSpace.single 0 1, by change _ ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1; simp⟩
  let e := stereographic' n pole
  have tgt : e.target = univ := stereographic'_target pole
  have emb := e.symm.isOpenEmbedding (by exact tgt)
  have ran : range e.symm = {pole}ᶜ := by
    calc
      range e.symm = e.symm '' e.target := by rw [tgt, image_univ]
      _ = e.source := e.symm_image_target_eq_source
      _ = {pole}ᶜ := stereographic'_source pole
  let h := OnePoint.equivOfIsEmbeddingOfRangeEq pole e.symm emb.toIsEmbedding ran
  have hatlas : e ∈ atlas E S := ⟨pole, rfl⟩
  have hm : e ∈ maximalAtlas (𝓡 n) ∞ S := IsManifold.subset_maximalAtlas hatlas
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) S E ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hm
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hm }
  refine ⟨h, fun x => ?_⟩
  exact d.symm.isLocalDiffeomorphAt _ _ _ (show x ∈ e.target by rw [tgt]; exact mem_univ _)

end

open scoped unitInterval in
/-- Encode the inverse homotopy path of each point by its starting coordinate in K
and the coordinates of each point on the path in every chart centered on the path.
Paths with identical codes agree on a closed and open subset of the unit interval. -/
lemma small_of_small_homotopy_model (E K : Type) [TopologicalSpace E] [TopologicalSpace K]
    (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (h : M ≃ₕ K) : Small.{0} M := by
  classical
  obtain ⟨H⟩ := h.left_inv
  let path (x : M) (t : I) := H (t, x)
  have cont (x : M) : Continuous (path x) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  let code (x : M) : K × (I → I → E) :=
    (h x, fun s t => chartAt E (path x s) (path x t))
  refine small_of_injective (f := code) ?_
  intro x y hxy
  have hstart : h x = h y := congrArg Prod.fst hxy
  have coords (s t : I) :
      chartAt E (path x s) (path x t) = chartAt E (path y s) (path y t) :=
    congrFun (congrFun (congrArg Prod.snd hxy) s) t
  let S : Set I := {t | path x t = path y t}
  have hclosed : IsClosed S := isClosed_eq (cont x) (cont y)
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s hs
    change path x s = path y s at hs
    let e := chartAt E (path x s)
    have hx : e.source ∈ 𝓝 (path x s) := e.open_source.mem_nhds (mem_chart_source _ _)
    have hy : e.source ∈ 𝓝 (path y s) := hs ▸ hx
    filter_upwards [(cont x).continuousAt hx, (cont y).continuousAt hy] with t ht hu
    apply e.injOn ht hu
    simpa only [← hs] using coords s t
  have hzero : (0 : I) ∈ S := by
    change H (0, x) = H (0, y)
    simpa using congrArg h.invFun hstart
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hzero⟩
  have hone : (1 : I) ∈ S := hall.symm ▸ Set.mem_univ _
  change H (1, x) = H (1, y) at hone
  simpa using hone

lemma transport_smooth_atlas {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (h : N ≃ₜ M) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N),
      Nonempty (N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T (a : OpenPartialHomeomorph M E) := h.transOpenPartialHomeomorph a
  have hchange (a b : OpenPartialHomeomorph M E) : (T a).symm.trans (T b) = a.symm.trans b := by
    apply OpenPartialHomeomorph.ext
    · intro z
      change b (h (h.symm (a.symm z))) = b (a.symm z)
      rw [h.apply_symm_apply]
    · intro z
      change a (h (h.symm (b.symm z))) = a (b.symm z)
      rw [h.apply_symm_apply]
    · ext z
      change (z ∈ a.target ∧ h (h.symm (a.symm z)) ∈ b.source) ↔
        (z ∈ a.target ∧ a.symm z ∈ b.source)
      rw [h.apply_symm_apply]
  let charts : ChartedSpace E N :=
    { atlas := T '' atlas E M
      chartAt := fun x => T (chartAt E (h x))
      mem_chart_source := fun x => mem_chart_source E (h x)
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas E (h x), rfl⟩ }
  have group : HasGroupoid N (contDiffGroupoid ∞ (𝓡 n)) := by
    constructor
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [hchange]
    exact (contDiffGroupoid ∞ (𝓡 n)).compatible ha hb
  have smooth : IsManifold (𝓡 n) ∞ N := IsManifold.mk' _ _ _
  refine ⟨charts, smooth, ⟨{ toEquiv := h.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h x)) (h (h.symm ((chartAt E (h x)).symm z)))) _
      ((chartAt E (h x)) (h x))
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id («I» := 𝓡 n) (n := ∞) (x := h x))).2
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h (h.symm x))) (h (h.symm ((chartAt E x).symm z)))) _
      ((chartAt E x) x)
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id («I» := 𝓡 n) (n := ∞) (x := x))).2

/-- **Hypothesis H1 (`n = 2` — Smooth Surface Uniformization / Classification)**:
Every simply-connected Hausdorff `C^∞` surface `M : Type` homotopy-equivalent to `𝕊²` is
`C^∞`-diffeomorphic to `𝕊²` (Radó 1925; Kerekjártó 1923; Gauss--Bonnet / uniformization). -/
def H1 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [SimplyConnectedSpace M],
    M ≃ₕ S → Nonempty (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)

/-- **Hypothesis H2 (`n = 3` — Perelman's Smooth 3-Dimensional Poincaré Theorem)**:
Every simply-connected Hausdorff `C^∞` `3`-manifold `M : Type` homotopy-equivalent to `𝕊³` is
`C^∞`-diffeomorphic to `𝕊³` (Perelman 2002--2003, Ricci flow with surgery). -/
def H2 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    M ≃ₕ S → Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)

/-- **Hypothesis H3 (`n = 5` — 5-Dimensional Smooth Poincaré Theorem, Smale + `Θ_5 = 0`)**:
Every simply-connected Hausdorff `C^∞` `5`-manifold `M : Type` homotopy-equivalent to `𝕊⁵` is
`C^∞`-diffeomorphic to `𝕊⁵` (Smale *Annals of Math.* 74 (1961); Kervaire--Milnor *Annals of Math.*
77 (1963), `Θ_5 = 0`). -/
def H3 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 6)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 5)) M] [IsManifold (𝓡 5) ∞ M]
    [SimplyConnectedSpace M],
    M ≃ₕ S → Nonempty (M ≃ₘ⟮𝓡 5, 𝓡 5⟯ S)

/-- **Hypothesis H4 (`n ∈ {6, 12, 56, 61}` — High-Dimensional `h`-Cobordism Twisted-Sphere
Presentation & Exotic-Sphere Triviality `Θ_n = 0`)**:
For `n ∈ {6, 12, 56, 61}` and every simply-connected Hausdorff `C^∞` `n`-manifold `M : Type`
homotopy-equivalent to `𝕊ⁿ`, `M` admits a stereographic two-disk presentation `(f, t)` whose
unit-norm positively homogeneous transition `t : ℝⁿ ≃ₜ ℝⁿ`, whenever not already induced by an
invertible continuous linear map `B : ℝⁿ ≃L[ℝ] ℝⁿ`, is smoothly isotopic on the unit sphere to an
orthogonal map `a : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ` (Smale `h`-cobordism for `n ≥ 6` + `Θ_6 = Θ_{12} = Θ_{56} =
Θ_{61} = 0` by Kervaire--Milnor 1963, Adams 1966, Behrens--Hill--Hopkins--Mahowald 2017, and
Wang--Xu *Annals of Math.* 186 (2017), Cor. 1.15). -/
def H4 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M], M ≃ₕ S →
    ∀ h : OnePoint E ≃ₜ S, let j := fun z : E => h (z : OnePoint E)
    (∀ x, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x) →
    ∃ (f : S ≃ₜ M) (t : E ≃ₜ E),
      (∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x) = r • t x) ∧ (∀ x, ‖t x‖ = ‖x‖) ∧
      (∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u ∧ ContDiffAt ℝ ∞ t.symm u) ∧
      (∀ x, ‖x‖ < 1 → IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun z => f (j (t.symm z))) x) ∧
      (∀ y, y ∉ j '' closedBall 0 (1 / 2) →
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f y)) ∧
      ((¬∃ B : E ≃L[ℝ] E, ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u) →
        ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
          (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
          (∀ u, ‖u‖ = 1 → A 0 u = a u ∧ A 1 u = t u) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 →
            ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s, u) ∧
            ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s, u)))

lemma assemble_known_small (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n : ℕ) (hn : n ∈ SmoothTrueValues) : SmoothConjectureFor.{0} n := by
  by_cases hn1 : n = 1
  · subst hn1
    exact smooth_conjecture_for_one_small
  have hn_ge2 : 2 ≤ n := by
    simp only [SmoothTrueValues, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hn1 rfl)
    all_goals omega
  intro M top haus chart manifold e
  have hSC_sphere : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    sphere_simplyConnected_ge_two hn_ge2
  have hSC_M : SimplyConnectedSpace M := e.simplyConnectedSpace
  by_cases hn2 : n = 2
  · subst hn2; exact h1 M e
  by_cases hn3 : n = 3
  · subst hn3; exact h2 M e
  by_cases hn5 : n = 5
  · subst hn5; exact h3 M e
  have hh : n ∈ ({6, 12, 56, 61} : Set ℕ) := by
    simp only [SmoothTrueValues, Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
    tauto
  obtain ⟨h, hj⟩ := smooth_stereographic_compactification n
  obtain ⟨f, t, hpos, hnrm, hsm, hg, hout, hisot⟩ := h4 n hh M e h hj
  have hfill : ∃ (a : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (D : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)),
      (∀ x, ‖D x‖ = ‖x‖) ∧ (∀ x, ‖x‖ ≤ 1 / 4 → D x = a x) ∧
      (∀ x, 1 / 2 ≤ ‖x‖ → D x = t x) := by
    by_cases linear : ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ u, ‖u‖ = 1 → t u = ‖B u‖⁻¹ • B u
    · obtain ⟨B, hB⟩ := linear
      exact fill_normalized_linear_twist t hpos B hB
    · obtain ⟨a, A, hA, hu, hend, hjA⟩ := hisot linear
      have hnA (s : ℝ) (st : s ∈ Icc (0 : ℝ) 1) (x) : ‖A s x‖ = ‖x‖ := by
        rw [positive_homogeneous_reconstruct (A s) (hA s) x, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg x)]
        by_cases hx : x = 0
        · simp [hx]
        · rw [hu s st _ (unit_direction hx), mul_one]
      have h0 (x) : A 0 x = a x := on_sphere_determines_cone (hA 0)
        (fun r _ x => a.map_smul r x) (fun u hu1 => (hend u hu1).1) x
      have h1_t (x) : A 1 x = t x := on_sphere_determines_cone (hA 1) hpos
        (fun u hu1 => (hend u hu1).2) x
      refine ⟨a, smooth_radial_interpolation t a A h0 h1_t hnA ?_⟩
      intro s st x hx
      exact ⟨jointly_smooth_of_unit_directions (fun q z => A q z) hA s (fun u hu1 => (hjA s st u hu1).1) hx,
        jointly_smooth_of_unit_directions (fun q z => (A q).symm z)
          (fun q => inverse_positive_homogeneous (A q) (hA q)) s (fun u hu1 => (hjA s st u hu1).2) hx⟩
  obtain ⟨_, D, hD, _, hext⟩ := hfill
  obtain ⟨d⟩ := glue_compact_chart h f t D hD hext hj hg hout
  exact ⟨d.symm⟩

theorem main :
    H1 → H2 → H3 → H4 → type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_known_cases := by
  intro h1 h2 h3 h4 n hn M top haus charts manifold h
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let _ : Small.{0} M := small_of_small_homotopy_model E _ M h
  let N := Shrink.{0} M
  let q : N ≃ M := (equivShrink M).symm
  let _ : TopologicalSpace N := TopologicalSpace.induced q inferInstance
  let e : N ≃ₜ M :=
    { toEquiv := q
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by simpa using (continuous_id : Continuous (id : M → M))) }
  let _ : T2Space N := e.isEmbedding.t2Space
  obtain ⟨chartN, smoothN, ⟨d⟩⟩ := transport_smooth_atlas (n := n) e
  obtain ⟨s⟩ := assemble_known_small h1 h2 h3 h4 n hn N (d.toHomeomorph.toHomotopyEquiv.trans h)
  exact ⟨d.symm.trans s⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4

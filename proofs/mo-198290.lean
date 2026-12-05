import OMAStatements.S_mo_198290

/-!
# Compactness of Weyl pseudodifferential operators with integrable symbols

Proves `OMA.S_mo_198290.main` in four steps:
1. Using the measure-preserving shear `(x, x') ↦ ((x + x') / 2, x - x')`, show `weylOp d s u ∈ L²`
   with `‖(weylOp d s u).toLp 2‖ ≤ π ^ (-d) * ‖s‖_{L¹} * ‖u.toLp 2‖`, extending continuously from
   Schwartz space to `weylCLM d s : L²(ℝ^d) →L[ℂ] L²(ℝ^d)`.
2. Prove a unified Stone-Weierstrass + `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` lemma
   approximating any `f ∈ Lᵖ(ℝ^d × ℝ^d)` (`p ∈ {1, 2}`) by finite sums `∑ a_i(x) b_i(y)`.
3. For elementary Schwartz symbols `φ(y) * ψ(ξ)`, express `weylCLM d (φ ⊗ ψ)` as a Hilbert-Schmidt
   operator with `L²` kernel `K(x, x') = (2π)^{-d} φ((x+x')/2) (𝓕⁻ ψ)((2π)⁻¹ (x - x'))`, and
   approximate `K` in `L²` by finite-rank operators (`isCompactOperator_of_tendsto`).
4. Approximate general `s ∈ L¹(ℝ^d × ℝ^d)` by finite sums of Schwartz products in `L¹` and pass to
   the operator-norm limit via `‖weylCLM d s₁ - weylCLM d s₂‖ ≤ π ^ (-d) * ‖s₁ - s₂‖_{L¹}`.
-/

namespace OMA.P198290

open MeasureTheory Filter Topology ComplexInnerProductSpace FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace Classical

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable abbrev L2 (d : ℕ) := Lp (α := E d) ℂ 2 MeasureTheory.volume

private lemma norm_exp_I_inner {d : ℕ} (w ξ : E d) :
    ‖Complex.exp (Complex.I * (@inner ℝ (E d) _ w ξ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma schwartz_bound {d : ℕ} (u : SchwartzMap (E d) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E d, ‖u x‖ ≤ C := by
  rcases u.decay 0 0 with ⟨C, hC, hu⟩
  refine ⟨C, hC, fun x => ?_⟩
  simpa [norm_iteratedFDeriv_zero] using hu x

private lemma finrank_E (d : ℕ) : Module.finrank ℝ (E d) = d :=
  finrank_euclideanSpace_fin

/-! ### Part 1: Measure-preserving shear and `L²` boundedness of `weylOp` -/

private noncomputable def smulHomeo (d : ℕ) {r : ℝ} (hr : r ≠ 0) : E d ≃ₜ E d where
  toFun x := r • x
  invFun y := r⁻¹ • y
  left_inv x := by simp [smul_smul, hr]
  right_inv y := by simp [smul_smul, hr]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma map_smul_volume (d : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun x : E d => r • x) volume = ENNReal.ofReal |(r ^ d)⁻¹| • volume := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply (by fun_prop) hS, Measure.smul_apply, smul_eq_mul,
    Set.preimage_smul₀ hr, Measure.addHaar_smul volume r⁻¹ S, finrank_E, inv_pow]

private lemma measurePreserving_smul (d : ℕ) {r : ℝ} (hr : r ≠ 0) :
    MeasurePreserving (fun x : E d => r • x) volume (ENNReal.ofReal |(r ^ d)⁻¹| • volume) :=
  ⟨by fun_prop, map_smul_volume d hr⟩

private lemma measurePreserving_subLeft (d : ℕ) (y : E d) :
    MeasurePreserving (fun x : E d => y - x) volume volume := by
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF (by fun_prop)]
  simp_rw [sub_eq_add_neg]
  rw [lintegral_neg_eq_self (fun z => F (y + z))]
  exact lintegral_add_left_eq_self F y

private noncomputable def shearEquiv (d : ℕ) : (E d × E d) ≃L[ℝ] (E d × E d) where
  toFun p := ((2 : ℝ)⁻¹ • (p.1 + p.2), p.1 - p.2)
  invFun q := (q.1 + (2 : ℝ)⁻¹ • q.2, q.1 - (2 : ℝ)⁻¹ • q.2)
  map_add' p q := Prod.ext (by dsimp; module) (by dsimp; module)
  map_smul' c p := Prod.ext (by dsimp; module) (by dsimp; module)
  left_inv p := Prod.ext (by dsimp; module) (by dsimp; module)
  right_inv q := Prod.ext (by dsimp; module) (by dsimp; module)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_shearEquiv (d : ℕ) :
    MeasurePreserving (shearEquiv d) volume volume := by
  refine ⟨(shearEquiv d).continuous.measurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (shearEquiv d).continuous.measurable, Measure.volume_eq_prod]
  have hm_sh : Measurable (fun p : E d × E d => ((2 : ℝ)⁻¹ • (p.1 + p.2), p.1 - p.2)) := by
    fun_prop
  change (∫⁻ p : E d × E d, F ((2 : ℝ)⁻¹ • (p.1 + p.2), p.1 - p.2) ∂(volume.prod volume)) =
    ∫⁻ p : E d × E d, F p ∂(volume.prod volume)
  rw [lintegral_prod_symm (fun p : E d × E d => F ((2 : ℝ)⁻¹ • (p.1 + p.2), p.1 - p.2))
    (hF.comp hm_sh).aemeasurable]
  have h1 : ∀ x' : E d,
      (∫⁻ x : E d, F ((2 : ℝ)⁻¹ • (x + x'), x - x')) =
        ∫⁻ w : E d, F (x' + (2 : ℝ)⁻¹ • w, w) := by
    intro x'
    rw [← lintegral_add_right_eq_self (fun x => F ((2 : ℝ)⁻¹ • (x + x'), x - x')) x']
    congr 1 with w
    congr 1
    exact Prod.ext (by module) (by module)
  simp_rw [h1]
  have hm : Measurable (fun q : E d × E d => (q.1 + (2 : ℝ)⁻¹ • q.2, q.2)) := by fun_prop
  have hm_u : AEMeasurable (Function.uncurry fun x' w : E d => F (x' + (2 : ℝ)⁻¹ • w, w))
      (volume.prod volume) := (hF.comp hm).aemeasurable
  rw [lintegral_lintegral_swap hm_u]
  have h2 : ∀ w : E d,
      (∫⁻ x' : E d, F (x' + (2 : ℝ)⁻¹ • w, w)) = ∫⁻ y : E d, F (y, w) := by
    intro w
    exact lintegral_add_right_eq_self (fun y => F (y, w)) ((2 : ℝ)⁻¹ • w)
  simp_rw [h2]
  rw [lintegral_prod_symm F hF.aemeasurable]

private noncomputable def scaleHalfEquiv (d : ℕ) : (E d × E d) ≃L[ℝ] (E d × E d) where
  toFun p := ((2 : ℝ)⁻¹ • p.1, p.2)
  invFun q := ((2 : ℝ) • q.1, q.2)
  map_add' p q := Prod.ext (by dsimp; module) rfl
  map_smul' c p := Prod.ext (by dsimp; module) rfl
  left_inv p := Prod.ext (by dsimp; module) rfl
  right_inv q := Prod.ext (by dsimp; module) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma map_half_smul_volume (d : ℕ) :
    Measure.map (fun x : E d => (2 : ℝ)⁻¹ • x) volume = ENNReal.ofReal ((2 : ℝ) ^ d) • volume := by
  rw [map_smul_volume d (by norm_num)]
  congr 2
  rw [inv_pow, inv_inv, abs_of_nonneg (by positivity)]

private lemma measurePreserving_scaleHalfEquiv (d : ℕ) :
    MeasurePreserving (scaleHalfEquiv d) volume (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) := by
  refine ⟨(scaleHalfEquiv d).continuous.measurable, ?_⟩
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map (fun x : E d => (2 : ℝ)⁻¹ • x) id) (volume.prod volume) =
    ENNReal.ofReal ((2 : ℝ) ^ d) • (volume.prod volume)
  rw [← Measure.map_prod_map volume volume (by fun_prop) measurable_id, map_half_smul_volume,
    Measure.map_id, Measure.prod_smul_left]

private noncomputable def weylSliceEquiv (d : ℕ) (x : E d) : (E d × E d) ≃ₜ (E d × E d) where
  toFun p := ((2 : ℝ)⁻¹ • (x + p.1), p.2)
  invFun q := ((2 : ℝ) • q.1 - x, q.2)
  left_inv p := Prod.ext (by dsimp; module) rfl
  right_inv q := Prod.ext (by dsimp; module) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_weylSliceEquiv (d : ℕ) (x : E d) :
    MeasurePreserving (weylSliceEquiv d x) volume (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) := by
  let shift : (E d × E d) → (E d × E d) := fun p => (x + p.1, p.2)
  have hadd_x : Measure.map (x + ·) (volume : Measure (E d)) = volume :=
    Measure.ext_of_lintegral _ fun F hF => by
      rw [lintegral_map hF (by fun_prop)]
      exact lintegral_add_left_eq_self F x
  have hshift : MeasurePreserving shift volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.volume_eq_prod]
    change Measure.map (Prod.map (x + ·) id) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map volume volume (by fun_prop) measurable_id, Measure.map_id, hadd_x]
  have hcomp : (weylSliceEquiv d x : E d × E d → E d × E d) =
      (scaleHalfEquiv d : E d × E d → E d × E d) ∘ shift := by
    ext p <;> rfl
  rw [hcomp]
  exact (measurePreserving_scaleHalfEquiv d).comp hshift

private lemma integrable_weylSlice_s {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (x : E d) :
    Integrable (fun p : E d × E d => s ((2 : ℝ)⁻¹ • (x + p.1), p.2)) := by
  have hs_smul : Integrable s (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) :=
    hs.smul_measure ENNReal.ofReal_ne_top
  exact ((measurePreserving_weylSliceEquiv d x).integrable_comp_emb
    (weylSliceEquiv d x).measurableEmbedding).mpr hs_smul

private lemma integral_weylSlice_norm {d : ℕ}
    {s : (E d × E d) → ℂ} (_hs : Integrable s) (x : E d) :
    (∫ p : E d × E d, ‖s ((2 : ℝ)⁻¹ • (x + p.1), p.2)‖) =
      (2 : ℝ) ^ d * ∫ q : E d × E d, ‖s q‖ := by
  have hcomp := (measurePreserving_weylSliceEquiv d x).integral_comp
    (weylSliceEquiv d x).measurableEmbedding (fun q : E d × E d => ‖s q‖)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at hcomp
  exact hcomp

private lemma integrable_weylSlice_integrand {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ) (x : E d) :
    Integrable (fun p : E d × E d =>
      s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2) := by
  rcases schwartz_bound u with ⟨Cu, _, hCu⟩
  have hsw : Integrable (fun p : E d × E d => s ((2 : ℝ)⁻¹ • (x + p.2), p.1)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr (integrable_weylSlice_s hs x)
  have hcont : Continuous (fun p : E d × E d =>
      Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2) := by
    refine Continuous.mul (Complex.continuous_exp.comp ?_) (u.continuous.comp continuous_snd)
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_snd).inner continuous_fst))
  refine (hsw.bdd_mul (c := Cu) hcont.aestronglyMeasurable ?_).congr ?_
  · refine ae_of_all _ fun p => ?_
    rw [norm_mul, norm_exp_I_inner, one_mul]
    exact hCu p.2
  · exact ae_of_all _ fun p => by ring

private noncomputable def tripleShear (d : ℕ) :
    (E d × E d × E d) ≃L[ℝ] ((E d × E d) × E d) where
  toFun t := (((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1), t.1 - t.2.2)
  invFun q := (q.1.1 + (2 : ℝ)⁻¹ • q.2, q.1.2, q.1.1 - (2 : ℝ)⁻¹ • q.2)
  map_add' t₁ t₂ := Prod.ext (Prod.ext (by dsimp; module) rfl) (by dsimp; module)
  map_smul' c t := Prod.ext (Prod.ext (by dsimp; module) rfl) (by dsimp; module)
  left_inv t := Prod.ext (by dsimp; module) (Prod.ext rfl (by dsimp; module))
  right_inv q := Prod.ext (Prod.ext (by dsimp; module) rfl) (by dsimp; module)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma measurePreserving_tripleShear (d : ℕ) :
    MeasurePreserving (tripleShear d) volume volume := by
  refine ⟨(tripleShear d).continuous.measurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (tripleShear d).continuous.measurable]
  change (∫⁻ t : E d × E d × E d,
      F (((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1), t.1 - t.2.2)) =
    ∫⁻ q : (E d × E d) × E d, F q
  have hm0 : Measurable (fun t : E d × E d × E d =>
      F (((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1), t.1 - t.2.2)) :=
    hF.comp (by fun_prop)
  have h_assoc1 : (∫⁻ t : E d × E d × E d,
      F (((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1), t.1 - t.2.2)) =
      ∫⁻ x : E d, ∫⁻ ξ : E d, ∫⁻ x' : E d,
        F (((2 : ℝ)⁻¹ • (x + x'), ξ), x - x') := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hm0.aemeasurable]
    congr 1 with x
    have hm0x : Measurable (fun y : E d × E d =>
        F (((2 : ℝ)⁻¹ • (x + y.2), y.1), x - y.2)) := hF.comp (by fun_prop)
    rw [Measure.volume_eq_prod, lintegral_prod _ hm0x.aemeasurable]
  rw [h_assoc1]
  have h_swap_xξ : (∫⁻ x : E d, ∫⁻ ξ : E d, ∫⁻ x' : E d,
        F (((2 : ℝ)⁻¹ • (x + x'), ξ), x - x')) =
      ∫⁻ ξ : E d, ∫⁻ x : E d, ∫⁻ x' : E d,
        F (((2 : ℝ)⁻¹ • (x + x'), ξ), x - x') := by
    refine lintegral_lintegral_swap ?_
    have hm_in : Measurable (fun p : (E d × E d) × E d =>
        F (((2 : ℝ)⁻¹ • (p.1.1 + p.2), p.1.2), p.1.1 - p.2)) := hF.comp (by fun_prop)
    exact (Measurable.lintegral_prod_right' hm_in).aemeasurable
  rw [h_swap_xξ]
  have h_sh : ∀ ξ : E d,
      (∫⁻ x : E d, ∫⁻ x' : E d, F (((2 : ℝ)⁻¹ • (x + x'), ξ), x - x')) =
        ∫⁻ y : E d, ∫⁻ w : E d, F ((y, ξ), w) := by
    intro ξ
    have hFξ : Measurable (fun p : E d × E d => F ((p.1, ξ), p.2)) := hF.comp (by fun_prop)
    have hmξ : Measurable (fun p : E d × E d =>
        F (((2 : ℝ)⁻¹ • (p.1 + p.2), ξ), p.1 - p.2)) := hF.comp (by fun_prop)
    have hmp := (measurePreserving_shearEquiv d).lintegral_comp_emb
      (shearEquiv d).toHomeomorph.measurableEmbedding (fun p => F ((p.1, ξ), p.2))
    rw [Measure.volume_eq_prod] at hmp
    rw [← lintegral_prod _ hFξ.aemeasurable, ← hmp]
    exact (lintegral_prod (fun p : E d × E d =>
      F (((2 : ℝ)⁻¹ • (p.1 + p.2), ξ), p.1 - p.2)) hmξ.aemeasurable).symm
  simp_rw [h_sh]
  have h_swap_ξy : (∫⁻ ξ : E d, ∫⁻ y : E d, ∫⁻ w : E d, F ((y, ξ), w)) =
      ∫⁻ y : E d, ∫⁻ ξ : E d, ∫⁻ w : E d, F ((y, ξ), w) := by
    have hm_sw : Measurable (fun p : (E d × E d) × E d => F ((p.1.2, p.1.1), p.2)) :=
      hF.comp (by fun_prop)
    exact lintegral_lintegral_swap (Measurable.lintegral_prod_right' (ν := volume) hm_sw).aemeasurable
  rw [h_swap_ξy]
  have h_prod2 : (∫⁻ y : E d, ∫⁻ ξ : E d, ∫⁻ w : E d, F ((y, ξ), w)) =
      ∫⁻ p : E d × E d, ∫⁻ w : E d, F (p, w) := by
    have hm_pw : Measurable (fun p : E d × E d => ∫⁻ w : E d, F (p, w)) :=
      Measurable.lintegral_prod_right' (ν := volume) hF
    rw [Measure.volume_eq_prod]
    exact (lintegral_prod (fun p : E d × E d => ∫⁻ w : E d, F (p, w)) hm_pw.aemeasurable).symm
  rw [h_prod2, Measure.volume_eq_prod, ← lintegral_prod F hF.aemeasurable]
  rfl

private lemma integrable_weyl_triple {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ) :
    Integrable (fun t : E d × E d × E d =>
      s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2) := by
  have hu_int : Integrable (fun w : E d => ‖u ((2 : ℝ)⁻¹ • w)‖) := by
    have hu1 : Integrable (fun z : E d => ‖u z‖) := u.integrable.norm
    have hmp : MeasurePreserving (fun w : E d => (2 : ℝ)⁻¹ • w) volume
        (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) :=
      ⟨by fun_prop, map_half_smul_volume d⟩
    exact (hmp.integrable_comp_emb (smulHomeo d (by norm_num)).measurableEmbedding).mpr
      (hu1.smul_measure ENNReal.ofReal_ne_top)
  have hu_base : Integrable (fun q : (E d × E d) × E d =>
      s q.1 * u (q.1.1 - (2 : ℝ)⁻¹ • q.2)) := by
    have h1 : Integrable (fun p : (E d × E d) × E d => s p.1 * u ((2 : ℝ)⁻¹ • p.2)) := by
      have hmeas : AEStronglyMeasurable
          (fun p : (E d × E d) × E d => s p.1 * u ((2 : ℝ)⁻¹ • p.2)) volume :=
        (hs.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          (u.continuous.comp (continuous_const_smul _ |>.comp continuous_snd)).aestronglyMeasurable
      have hnorm : Integrable (fun p : (E d × E d) × E d => ‖s p.1‖ * ‖u ((2 : ℝ)⁻¹ • p.2)‖) :=
        hs.norm.mul_prod hu_int
      exact hnorm.mono' hmeas (ae_of_all _ fun p => by rw [norm_mul])
    let shEquiv : ((E d × E d) × E d) ≃ₜ ((E d × E d) × E d) :=
      { toFun := fun q => (q.1, q.2 - (2 : ℝ) • q.1.1)
        invFun := fun q => (q.1, q.2 + (2 : ℝ) • q.1.1)
        left_inv := fun q => Prod.ext rfl (by dsimp; module)
        right_inv := fun q => Prod.ext rfl (by dsimp; module)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hmp : MeasurePreserving shEquiv volume volume := by
      refine ⟨shEquiv.continuous.measurable, Measure.ext_of_lintegral _ fun F hF => ?_⟩
      have hm_sh : Measurable (fun q : (E d × E d) × E d => F (q.1, q.2 - (2 : ℝ) • q.1.1)) :=
        hF.comp (by fun_prop)
      rw [lintegral_map hF shEquiv.continuous.measurable, Measure.volume_eq_prod]
      change (∫⁻ q : (E d × E d) × E d, F (q.1, q.2 - (2 : ℝ) • q.1.1) ∂(volume.prod volume)) =
        ∫⁻ q : (E d × E d) × E d, F q ∂(volume.prod volume)
      rw [lintegral_prod _ hm_sh.aemeasurable]
      have hsh : ∀ a : E d × E d,
          (∫⁻ b : E d, F (a, b - (2 : ℝ) • a.1)) = ∫⁻ b : E d, F (a, b) := fun a =>
        lintegral_sub_right_eq_self (fun b => F (a, b)) ((2 : ℝ) • a.1)
      simp_rw [hsh]
      exact (lintegral_prod F hF.aemeasurable).symm
    have hneg : MeasurePreserving (fun p : (E d × E d) × E d => (p.1, -p.2)) volume volume := by
      refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
      have hm_neg : Measurable (fun p : (E d × E d) × E d => F (p.1, -p.2)) :=
        hF.comp (by fun_prop)
      rw [lintegral_map hF (by fun_prop), Measure.volume_eq_prod,
        lintegral_prod _ hm_neg.aemeasurable]
      have hinv : ∀ a : E d × E d, (∫⁻ b : E d, F (a, -b)) = ∫⁻ b : E d, F (a, b) := fun a =>
        lintegral_neg_eq_self (fun b => F (a, b))
      simp_rw [hinv]
      exact (lintegral_prod F hF.aemeasurable).symm
    have h1_neg : Integrable (fun p : (E d × E d) × E d => s p.1 * u (-((2 : ℝ)⁻¹ • p.2))) := by
      have hcomp := (hneg.integrable_comp_emb
        ((Homeomorph.refl (E d × E d)).prodCongr (Homeomorph.neg (E d))).measurableEmbedding).mpr h1
      exact hcomp.congr (ae_of_all _ fun p => by simp [smul_neg])
    have h2 : (fun q : (E d × E d) × E d => s q.1 * u (q.1.1 - (2 : ℝ)⁻¹ • q.2)) =
        (fun p : (E d × E d) × E d => s p.1 * u (-((2 : ℝ)⁻¹ • p.2))) ∘ shEquiv := by
      ext q
      dsimp [shEquiv]
      congr 2
      module
    rw [h2]
    exact (hmp.integrable_comp_emb shEquiv.measurableEmbedding).mpr h1_neg
  have hcomp := ((measurePreserving_tripleShear d).integrable_comp_emb
    (tripleShear d).toHomeomorph.measurableEmbedding).mpr hu_base
  have hcont : Continuous (fun t : E d × E d × E d =>
      Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_fst.sub (continuous_snd.comp continuous_snd)).inner
        (continuous_fst.comp continuous_snd))))
  refine (hcomp.bdd_mul (c := 1) hcont.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [norm_exp_I_inner])).congr (ae_of_all _ fun t => ?_)
  dsimp [tripleShear]
  have hu_arg : (2 : ℝ)⁻¹ • (t.1 + t.2.2) - (2 : ℝ)⁻¹ • (t.1 - t.2.2) = t.2.2 := by module
  rw [hu_arg]
  ring

private lemma weylOp_integrable_and_bound {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ) :
    Integrable (OMA.S_mo_198290.weylOp d s u) ∧
      ∃ M : ℝ, ∀ x : E d, ‖OMA.S_mo_198290.weylOp d s u x‖ ≤ M := by
  have htrip := integrable_weyl_triple hs u
  have hint_prod : Integrable (fun x : E d => ∫ p : E d × E d,
      s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2) := by
    rw [Measure.volume_eq_prod] at htrip
    exact htrip.integral_prod_left
  have hint_eq : OMA.S_mo_198290.weylOp d s u = fun x : E d =>
      (2 * Real.pi) ^ (-(d : ℝ)) • ∫ p : E d × E d,
        s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2 := by
    ext x
    unfold OMA.S_mo_198290.weylOp
    congr 1
    have hslice_p : Integrable (fun p : E d × E d =>
        s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact integrable_weylSlice_integrand hs u x
    exact (integral_prod _ hslice_p).symm
  refine ⟨?_, ?_⟩
  · rw [hint_eq]
    exact hint_prod.smul ((2 * Real.pi) ^ (-(d : ℝ)))
  · rcases schwartz_bound u with ⟨Cu, _, hCu⟩
    refine ⟨(2 * Real.pi) ^ (-(d : ℝ)) * ((2 : ℝ) ^ d * (∫ q : E d × E d, ‖s q‖) * Cu), fun x => ?_⟩
    rw [hint_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsw : Integrable (fun p : E d × E d => s ((2 : ℝ)⁻¹ • (x + p.2), p.1)) := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr (integrable_weylSlice_s hs x)
    calc ‖∫ p : E d × E d, s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2‖
        ≤ ∫ p : E d × E d, ‖s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
            Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : E d × E d, ‖s ((2 : ℝ)⁻¹ • (x + p.2), p.1)‖ * Cu := by
          refine integral_mono (integrable_weylSlice_integrand hs u x).norm (hsw.norm.mul_const Cu)
            fun p => ?_
          rw [norm_mul, norm_mul, norm_exp_I_inner, mul_one]
          exact mul_le_mul_of_nonneg_left (hCu p.2) (norm_nonneg _)
      _ = (2 : ℝ) ^ d * (∫ q : E d × E d, ‖s q‖) * Cu := by
          rw [integral_mul_const]
          congr 1
          have hcomp : (∫ a : E d × E d, ‖s ((2 : ℝ)⁻¹ • (x + a.2), a.1)‖) =
              ∫ p : E d × E d, ‖s ((2 : ℝ)⁻¹ • (x + p.1), p.2)‖ := by
            rw [Measure.volume_eq_prod]
            exact Measure.measurePreserving_swap.integral_comp
              MeasurableEquiv.prodComm.measurableEmbedding
              (fun p : E d × E d => ‖s ((2 : ℝ)⁻¹ • (x + p.1), p.2)‖)
          rw [hcomp]
          exact integral_weylSlice_norm hs x

private lemma weylOp_memLp {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ) :
    MemLp (OMA.S_mo_198290.weylOp d s u) 2 volume := by
  rcases weylOp_integrable_and_bound hs u with ⟨hint, M, hM⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hsq : Integrable (fun x : E d => ‖OMA.S_mo_198290.weylOp d s u x‖ ^ 2) := by
    refine Integrable.mono' (hint.norm.const_mul M)
      ((hint.aestronglyMeasurable.norm).pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr hsq

private lemma norm_sq_rpow_half {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = (∫ x : α, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

private lemma measurePreserving_add_halfSmul (d : ℕ) (y : E d) :
    MeasurePreserving (fun w : E d => y + (2 : ℝ)⁻¹ • w) volume
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) := by
  have hadd_y : Measure.map (y + ·) (volume : Measure (E d)) = volume :=
    Measure.ext_of_lintegral _ fun F hF => by
      rw [lintegral_map hF (by fun_prop)]
      exact lintegral_add_left_eq_self F y
  have h1 : MeasurePreserving (fun w : E d => (2 : ℝ)⁻¹ • w) volume
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) := ⟨by fun_prop, map_half_smul_volume d⟩
  have h2 : MeasurePreserving (fun z : E d => y + z)
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume)
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) :=
    ⟨by fun_prop, by rw [Measure.map_smul, hadd_y]⟩
  exact h2.comp h1

private lemma measurePreserving_sub_halfSmul (d : ℕ) (y : E d) :
    MeasurePreserving (fun w : E d => y - (2 : ℝ)⁻¹ • w) volume
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) := by
  have h1 : MeasurePreserving (fun w : E d => (2 : ℝ)⁻¹ • w) volume
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) := ⟨by fun_prop, map_half_smul_volume d⟩
  have h2 : MeasurePreserving (fun z : E d => y - z)
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume)
      (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) :=
    ⟨by fun_prop, by rw [Measure.map_smul, (measurePreserving_subLeft d y).map_eq]⟩
  exact h2.comp h1

private lemma schwartz_norm_toLp2 {d : ℕ} (u : SchwartzMap (E d) ℂ) :
    ‖u.toLp 2‖ = (∫ z : E d, ‖u z‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hu2 : MemLp (u : E d → ℂ) 2 volume := u.memLp 2
  rw [SchwartzMap.norm_toLp, hu2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

private lemma memLp_comp_add_halfSmul {d : ℕ} {v : E d → ℂ}
    (hv_mem : MemLp v 2 volume) (y : E d) :
    MemLp (fun w : E d => v (y + (2 : ℝ)⁻¹ • w)) (ENNReal.ofReal 2) volume := by
  rw [ENNReal.ofReal_ofNat]
  change MemLp (v ∘ fun w : E d => y + (2 : ℝ)⁻¹ • w) 2 volume
  exact (hv_mem.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    (measurePreserving_add_halfSmul d y)

private lemma memLp_comp_sub_halfSmul {d : ℕ} {v : E d → ℂ}
    (hv_mem : MemLp v 2 volume) (y : E d) :
    MemLp (fun w : E d => v (y - (2 : ℝ)⁻¹ • w)) (ENNReal.ofReal 2) volume := by
  rw [ENNReal.ofReal_ofNat]
  change MemLp (v ∘ fun w : E d => y - (2 : ℝ)⁻¹ • w) 2 volume
  exact (hv_mem.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    (measurePreserving_sub_halfSmul d y)

private lemma integral_norm_sq_add_halfSmul {d : ℕ} (v : E d → ℂ) (y : E d) :
    (∫ w : E d, ‖v (y + (2 : ℝ)⁻¹ • w)‖ ^ (2 : ℝ)) =
      (2 : ℝ) ^ d * ∫ z : E d, ‖v z‖ ^ (2 : ℝ) := by
  have hc := (measurePreserving_add_halfSmul d y).integral_comp
    ((smulHomeo d (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).trans
      (Homeomorph.addLeft y)).measurableEmbedding
    (fun z : E d => ‖v z‖ ^ (2 : ℝ))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at hc
  exact hc

private lemma integral_norm_sq_sub_halfSmul {d : ℕ} (v : E d → ℂ) (y : E d) :
    (∫ w : E d, ‖v (y - (2 : ℝ)⁻¹ • w)‖ ^ (2 : ℝ)) =
      (2 : ℝ) ^ d * ∫ z : E d, ‖v z‖ ^ (2 : ℝ) := by
  have hc := (measurePreserving_sub_halfSmul d y).integral_comp
    ((smulHomeo d (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).trans
      (Homeomorph.subLeft y)).measurableEmbedding
    (fun z : E d => ‖v z‖ ^ (2 : ℝ))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at hc
  exact hc

private lemma weylOp_cs_v_factor {d : ℕ} {v : E d → ℂ}
    (hv_mem : MemLp v 2 volume) (y : E d) :
    (∫ w : E d, ‖v (y + (2 : ℝ)⁻¹ • w)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ‖hv_mem.toLp v‖ := by
  have hint : 0 ≤ ∫ z : E d, ‖v z‖ ^ (2 : ℝ) :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  rw [integral_norm_sq_add_halfSmul v y, Real.mul_rpow (by positivity) hint,
    ← norm_sq_rpow_half hv_mem]

private lemma weylOp_cs_u_factor {d : ℕ} (u : SchwartzMap (E d) ℂ) (y : E d) :
    (∫ w : E d, ‖u (y - (2 : ℝ)⁻¹ • w)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ‖u.toLp 2‖ := by
  have hint : 0 ≤ ∫ z : E d, ‖u z‖ ^ (2 : ℝ) :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  rw [integral_norm_sq_sub_halfSmul (u : E d → ℂ) y, Real.mul_rpow (by positivity) hint,
    ← schwartz_norm_toLp2 u]

private lemma weylOp_cs_holder {d : ℕ}
    (u : SchwartzMap (E d) ℂ) {v : E d → ℂ} (hv_mem : MemLp v 2 volume) (y : E d) :
    (∫ w : E d, ‖v (y + (2 : ℝ)⁻¹ • w)‖ * ‖u (y - (2 : ℝ)⁻¹ • w)‖) ≤
      (∫ w : E d, ‖v (y + (2 : ℝ)⁻¹ • w)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫ w : E d, ‖u (y - (2 : ℝ)⁻¹ • w)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_comp_add_halfSmul hv_mem y) (memLp_comp_sub_halfSmul (u.memLp 2) y)

private lemma weylOp_pairing_cs {d : ℕ}
    (u : SchwartzMap (E d) ℂ) {v : E d → ℂ} (hv_mem : MemLp v 2 volume) (y : E d) :
    (∫ w : E d, ‖v (y + (2 : ℝ)⁻¹ • w)‖ * ‖u (y - (2 : ℝ)⁻¹ • w)‖) ≤
      (2 : ℝ) ^ d * ‖u.toLp 2‖ * ‖hv_mem.toLp v‖ := by
  have h0 := weylOp_cs_holder u hv_mem y
  rw [weylOp_cs_v_factor hv_mem y, weylOp_cs_u_factor u y] at h0
  have h2d : ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ d := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  refine h0.trans_eq ?_
  have hmul :
      (((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ‖hv_mem.toLp v‖) *
        (((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ‖u.toLp 2‖) =
      (((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ)) *
        ‖u.toLp 2‖ * ‖hv_mem.toLp v‖ := by ring
  rw [hmul, h2d]

private lemma weylOp_pairing_rewrite {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ)
    {v : E d → ℂ}
    (hF_int : Integrable (fun t : E d × E d × E d =>
      star (v t.1) * (s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2))) :
    (∫ x : E d, star (v x) * OMA.S_mo_198290.weylOp d s u x) =
      (2 * Real.pi) ^ (-(d : ℝ)) • ∫ t : E d × E d × E d,
        star (v t.1) * (s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2) := by
  have hF_p : Integrable (fun t : E d × E d × E d =>
      star (v t.1) * (s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2))
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, integral_prod _ hF_p, ← integral_smul]
  congr 1 with x
  unfold OMA.S_mo_198290.weylOp
  have hslice_p : Integrable (fun p : E d × E d =>
      s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_weylSlice_integrand hs u x
  rw [← integral_prod _ hslice_p, mul_smul_comm]
  congr 1
  rw [← integral_const_mul]
  congr 1 with p

private lemma weylOp_pairing_shear_int {d : ℕ}
    {s : (E d × E d) → ℂ} (u : SchwartzMap (E d) ℂ) {v : E d → ℂ}
    (hnorm_int : Integrable (fun t : E d × E d × E d =>
      ‖v t.1‖ * ‖u t.2.2‖ * ‖s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1)‖)) :
    Integrable (fun q : (E d × E d) × E d =>
      ‖s q.1‖ * (‖v (q.1.1 + (2 : ℝ)⁻¹ • q.2)‖ * ‖u (q.1.1 - (2 : ℝ)⁻¹ • q.2)‖)) := by
  have hnorm_sh : Integrable ((fun q : (E d × E d) × E d =>
      ‖s q.1‖ * (‖v (q.1.1 + (2 : ℝ)⁻¹ • q.2)‖ * ‖u (q.1.1 - (2 : ℝ)⁻¹ • q.2)‖)) ∘
      tripleShear d) volume := by
    refine hnorm_int.congr (ae_of_all _ fun t => ?_)
    dsimp [tripleShear]
    have h1 : (2 : ℝ)⁻¹ • (t.1 + t.2.2) + (2 : ℝ)⁻¹ • (t.1 - t.2.2) = t.1 := by module
    have h2 : (2 : ℝ)⁻¹ • (t.1 + t.2.2) - (2 : ℝ)⁻¹ • (t.1 - t.2.2) = t.2.2 := by module
    rw [h1, h2]
    ring
  exact ((measurePreserving_tripleShear d).integrable_comp_emb
    (tripleShear d).toHomeomorph.measurableEmbedding
    (g := fun q : (E d × E d) × E d =>
      ‖s q.1‖ * (‖v (q.1.1 + (2 : ℝ)⁻¹ • q.2)‖ * ‖u (q.1.1 - (2 : ℝ)⁻¹ • q.2)‖))).mp
    hnorm_sh

private lemma weylOp_triple_shear_integral_eq {d : ℕ}
    (s : (E d × E d) → ℂ) (u : SchwartzMap (E d) ℂ) (v : E d → ℂ) :
    (∫ t : E d × E d × E d,
        ‖v t.1‖ * ‖u t.2.2‖ * ‖s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1)‖) =
      ∫ q : (E d × E d) × E d,
        ‖s q.1‖ * (‖v (q.1.1 + (2 : ℝ)⁻¹ • q.2)‖ * ‖u (q.1.1 - (2 : ℝ)⁻¹ • q.2)‖) := by
  have hcomp := (measurePreserving_tripleShear d).integral_comp
    (tripleShear d).toHomeomorph.measurableEmbedding
    (fun q : (E d × E d) × E d =>
      ‖s q.1‖ * (‖v (q.1.1 + (2 : ℝ)⁻¹ • q.2)‖ * ‖u (q.1.1 - (2 : ℝ)⁻¹ • q.2)‖))
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp [tripleShear]
  have h1 : (2 : ℝ)⁻¹ • (t.1 + t.2.2) + (2 : ℝ)⁻¹ • (t.1 - t.2.2) = t.1 := by module
  have h2 : (2 : ℝ)⁻¹ • (t.1 + t.2.2) - (2 : ℝ)⁻¹ • (t.1 - t.2.2) = t.2.2 := by module
  rw [h1, h2, mul_comm ‖s _‖, mul_assoc]

private lemma weylOp_triple_shear_norm_le {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ)
    {v : E d → ℂ} (hv_mem : MemLp v 2 volume)
    (hq_int : Integrable (fun q : (E d × E d) × E d =>
      ‖s q.1‖ * (‖v (q.1.1 + (2 : ℝ)⁻¹ • q.2)‖ * ‖u (q.1.1 - (2 : ℝ)⁻¹ • q.2)‖))) :
    (∫ q : (E d × E d) × E d,
        ‖s q.1‖ * (‖v (q.1.1 + (2 : ℝ)⁻¹ • q.2)‖ * ‖u (q.1.1 - (2 : ℝ)⁻¹ • q.2)‖)) ≤
      (2 : ℝ) ^ d * (∫ p : E d × E d, ‖s p‖) * ‖u.toLp 2‖ * ‖hv_mem.toLp v‖ := by
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hq_int)]
  dsimp only
  have hint_lhs : Integrable (fun p : E d × E d =>
      ‖s p‖ * ∫ w : E d, ‖v (p.1 + (2 : ℝ)⁻¹ • w)‖ * ‖u (p.1 - (2 : ℝ)⁻¹ • w)‖) := by
    have hmul : (fun p : E d × E d => ‖s p‖ *
          ∫ w : E d, ‖v (p.1 + (2 : ℝ)⁻¹ • w)‖ * ‖u (p.1 - (2 : ℝ)⁻¹ • w)‖) =
        fun p => ∫ w : E d,
          ‖s p‖ * (‖v (p.1 + (2 : ℝ)⁻¹ • w)‖ * ‖u (p.1 - (2 : ℝ)⁻¹ • w)‖) := by
      ext p; exact (integral_const_mul _ _).symm
    rw [hmul]
    rw [Measure.volume_eq_prod] at hq_int
    exact hq_int.integral_prod_left
  have hfactor : (∫ p : E d × E d, ∫ w : E d,
        ‖s p‖ * (‖v (p.1 + (2 : ℝ)⁻¹ • w)‖ * ‖u (p.1 - (2 : ℝ)⁻¹ • w)‖)) =
      ∫ p : E d × E d, ‖s p‖ *
        ∫ w : E d, ‖v (p.1 + (2 : ℝ)⁻¹ • w)‖ * ‖u (p.1 - (2 : ℝ)⁻¹ • w)‖ :=
    integral_congr_ae (ae_of_all _ fun p => integral_const_mul _ _)
  have hmono : (∫ p : E d × E d, ‖s p‖ *
        ∫ w : E d, ‖v (p.1 + (2 : ℝ)⁻¹ • w)‖ * ‖u (p.1 - (2 : ℝ)⁻¹ • w)‖) ≤
      ∫ p : E d × E d, ‖s p‖ * ((2 : ℝ) ^ d * ‖u.toLp 2‖ * ‖hv_mem.toLp v‖) :=
    integral_mono hint_lhs (hs.norm.mul_const _) fun p =>
      mul_le_mul_of_nonneg_left (weylOp_pairing_cs u hv_mem p.1) (norm_nonneg _)
  rw [hfactor]
  refine hmono.trans_eq ?_
  rw [integral_mul_const]
  ring

private lemma weylOp_pairing_triple_norm_le {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ)
    {v : E d → ℂ} (hv_mem : MemLp v 2 volume)
    (hF_int : Integrable (fun t : E d × E d × E d =>
      star (v t.1) * (s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2))) :
    ‖∫ t : E d × E d × E d,
      star (v t.1) * (s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2)‖ ≤
      (2 : ℝ) ^ d * (∫ p : E d × E d, ‖s p‖) * ‖u.toLp 2‖ * ‖hv_mem.toLp v‖ := by
  have hnorm_eq_pt : ∀ t : E d × E d × E d,
      ‖star (v t.1) * (s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2)‖ =
        ‖v t.1‖ * ‖u t.2.2‖ * ‖s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1)‖ := fun t => by
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_exp_I_inner, mul_one]
    ring
  have hnorm_int : Integrable (fun t : E d × E d × E d =>
      ‖v t.1‖ * ‖u t.2.2‖ * ‖s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1)‖) :=
    hF_int.norm.congr (ae_of_all _ hnorm_eq_pt)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_congr_ae (ae_of_all _ hnorm_eq_pt), weylOp_triple_shear_integral_eq]
  exact weylOp_triple_shear_norm_le hs u hv_mem (weylOp_pairing_shear_int u hnorm_int)

private lemma weylOp_pairing_F_int {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ)
    {v : E d → ℂ} (hv_int : Integrable v) {Mv : ℝ} (hMv : ∀ x : E d, ‖v x‖ ≤ Mv) :
    Integrable (fun t : E d × E d × E d =>
      star (v t.1) * (s ((2 : ℝ)⁻¹ • (t.1 + t.2.2), t.2.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (t.1 - t.2.2) t.2.1 : ℂ)) * u t.2.2)) := by
  refine (integrable_weyl_triple hs u).bdd_mul (c := Mv)
    (hv_int.aestronglyMeasurable.star.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst) (ae_of_all _ fun t => ?_)
  rw [norm_star]
  exact hMv t.1

private lemma weylOp_pairing_bound {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ)
    {v : E d → ℂ} (hv_int : Integrable v) (hv_mem : MemLp v 2 volume)
    {Mv : ℝ} (hMv : ∀ x : E d, ‖v x‖ ≤ Mv) :
    ‖∫ x : E d, star (v x) * OMA.S_mo_198290.weylOp d s u x‖ ≤
      Real.pi ^ (-(d : ℝ)) * (∫ p : E d × E d, ‖s p‖) *
        ‖u.toLp 2‖ * ‖hv_mem.toLp v‖ := by
  have hF_int := weylOp_pairing_F_int hs u hv_int hMv
  rw [weylOp_pairing_rewrite hs u hF_int, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_le := weylOp_pairing_triple_norm_le hs u hv_mem hF_int
  have hpi : (2 * Real.pi) ^ (-(d : ℝ)) * (2 : ℝ) ^ d = Real.pi ^ (-(d : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (Real.pi_pos.le), Real.rpow_neg (by norm_num),
      Real.rpow_natCast, mul_assoc, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
  refine (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hpi]

private lemma weylOp_L2_bound {d : ℕ}
    {s : (E d × E d) → ℂ} (hs : Integrable s) (u : SchwartzMap (E d) ℂ) :
    ‖(weylOp_memLp hs u).toLp (OMA.S_mo_198290.weylOp d s u)‖ ≤
      Real.pi ^ (-(d : ℝ)) * (∫ p : E d × E d, ‖s p‖) * ‖u.toLp 2‖ := by
  set f := OMA.S_mo_198290.weylOp d s u
  rcases weylOp_integrable_and_bound hs u with ⟨hf_int, Mf, hMf⟩
  set hf_mem := weylOp_memLp hs u
  have hpair := weylOp_pairing_bound hs u hf_int hf_mem hMf
  have hlhs : ‖∫ x : E d, star (f x) * f x‖ = ‖hf_mem.toLp f‖ ^ 2 := by
    have hre : (∫ x : E d, star (f x) * f x) = ((∫ x : E d, ‖f x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
      calc (∫ x : E d, star (f x) * f x)
          = ∫ x : E d, (((‖f x‖ ^ (2 : ℝ) : ℝ) : ℂ)) := by
            congr 1 with x
            change (starRingEnd ℂ) (f x) * f x = _
            rw [Real.rpow_two, Complex.conj_mul', Complex.ofReal_pow]
        _ = ((∫ x : E d, ‖f x‖ ^ (2 : ℝ) : ℝ) : ℂ) := integral_ofReal
    rw [hre, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity),
      norm_sq_rpow_half hf_mem, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) = 1 := by norm_num
    rw [hhalf, Real.rpow_one]
  rw [hlhs] at hpair
  by_cases h0 : ‖hf_mem.toLp f‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖hf_mem.toLp f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [sq] at hpair
    exact le_of_mul_le_mul_right hpair hpos

private noncomputable def weylSchwartzLM {d : ℕ}
    (s : (E d × E d) → ℂ) (hs : Integrable s) : SchwartzMap (E d) ℂ →ₗ[ℂ] L2 d where
  toFun u := (weylOp_memLp hs u).toLp (OMA.S_mo_198290.weylOp d s u)
  map_add' u₁ u₂ := by
    apply Lp.ext
    have h1 := (weylOp_memLp hs (u₁ + u₂)).coeFn_toLp
    have h2 := Lp.coeFn_add ((weylOp_memLp hs u₁).toLp _) ((weylOp_memLp hs u₂).toLp _)
    have h3 := (weylOp_memLp hs u₁).coeFn_toLp
    have h4 := (weylOp_memLp hs u₂).coeFn_toLp
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]
    unfold OMA.S_mo_198290.weylOp
    rw [← smul_add]
    congr 1
    have hm12 : Integrable (fun p : E d × E d =>
        s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * (u₁ + u₂) p.2)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs (u₁ + u₂) x
    have hm1 : Integrable (fun p : E d × E d =>
        s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u₁ p.2)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs u₁ x
    have hm2 : Integrable (fun p : E d × E d =>
        s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u₂ p.2)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs u₂ x
    rw [← integral_prod _ hm12, ← integral_prod _ hm1, ← integral_prod _ hm2,
      ← integral_add hm1 hm2]
    congr 1 with p
    simp only [add_apply]
    ring
  map_smul' c u := by
    apply Lp.ext
    have h1 := (weylOp_memLp hs (c • u)).coeFn_toLp
    have h2 := Lp.coeFn_smul c ((weylOp_memLp hs u).toLp _)
    have h3 := (weylOp_memLp hs u).coeFn_toLp
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [RingHom.id_apply]
    rw [hx1, hx2, Pi.smul_apply, hx3]
    unfold OMA.S_mo_198290.weylOp
    rw [smul_comm]
    congr 1
    have hmc : Integrable (fun p : E d × E d =>
        s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * (c • u) p.2)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs (c • u) x
    have hm : Integrable (fun p : E d × E d =>
        s ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
          Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs u x
    rw [← integral_prod _ hmc, ← integral_prod _ hm, ← integral_smul]
    congr 1 with p
    simp only [smul_apply, smul_eq_mul]
    ring

private noncomputable def weylCLM {d : ℕ}
    (s : (E d × E d) → ℂ) (hs : Integrable s) : L2 d →L[ℂ] L2 d :=
  (weylSchwartzLM s hs).extendOfNorm (SchwartzMap.toLpCLM ℂ (E := E d) ℂ 2 volume).toLinearMap

private lemma schwartz_toLp_dense (d : ℕ) :
    DenseRange (SchwartzMap.toLpCLM ℂ (E := E d) ℂ 2 volume).toLinearMap :=
  SchwartzMap.denseRange_toLpCLM (E := E d) (F := ℂ) ENNReal.ofNat_ne_top

private lemma weylCLM_schwartz {d : ℕ}
    (s : (E d × E d) → ℂ) (hs : Integrable s) (u : SchwartzMap (E d) ℂ) :
    weylCLM s hs (u.toLp 2) = (weylOp_memLp hs u).toLp (OMA.S_mo_198290.weylOp d s u) := by
  refine LinearMap.extendOfNorm_eq (schwartz_toLp_dense d) ?_ u
  refine ⟨Real.pi ^ (-(d : ℝ)) * ∫ p : E d × E d, ‖s p‖, fun v => ?_⟩
  exact weylOp_L2_bound hs v

private lemma opNorm_weylCLM_le {d : ℕ}
    (s : (E d × E d) → ℂ) (hs : Integrable s) :
    ‖weylCLM s hs‖ ≤ Real.pi ^ (-(d : ℝ)) * ∫ p : E d × E d, ‖s p‖ := by
  refine LinearMap.opNorm_extendOfNorm_le (schwartz_toLp_dense d) ?_ ?_
  · refine mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  · intro v
    exact weylOp_L2_bound hs v

private lemma weylCLM_congr_fun {d : ℕ}
    (s₁ : (E d × E d) → ℂ) (hs₁ : Integrable s₁)
    (T : L2 d →L[ℂ] L2 d)
    (hT : ∀ u : SchwartzMap (E d) ℂ, weylCLM s₁ hs₁ (u.toLp 2) = T (u.toLp 2)) :
    weylCLM s₁ hs₁ = T := by
  ext1 x
  exact (schwartz_toLp_dense d).induction
    (fun y hy => by rcases hy with ⟨u, rfl⟩; exact hT u)
    (isClosed_eq (weylCLM s₁ hs₁).continuous T.continuous) x

private lemma weylCLM_add {d : ℕ}
    (s₁ s₂ : (E d × E d) → ℂ) (hs₁ : Integrable s₁) (hs₂ : Integrable s₂) :
    weylCLM (s₁ + s₂) (hs₁.add hs₂) = weylCLM s₁ hs₁ + weylCLM s₂ hs₂ := by
  refine weylCLM_congr_fun (s₁ + s₂) (hs₁.add hs₂) _ fun u => ?_
  rw [add_apply, weylCLM_schwartz, weylCLM_schwartz, weylCLM_schwartz]
  apply Lp.ext
  have h0 := (weylOp_memLp (hs₁.add hs₂) u).coeFn_toLp
  have ha := Lp.coeFn_add ((weylOp_memLp hs₁ u).toLp _) ((weylOp_memLp hs₂ u).toLp _)
  have h1 := (weylOp_memLp hs₁ u).coeFn_toLp
  have h2 := (weylOp_memLp hs₂ u).coeFn_toLp
  filter_upwards [h0, ha, h1, h2] with x hx0 hxa hx1 hx2
  rw [hx0, hxa, Pi.add_apply, hx1, hx2]
  unfold OMA.S_mo_198290.weylOp
  rw [← smul_add]
  congr 1
  have hm0 : Integrable (fun p : E d × E d =>
      (s₁ + s₂) ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand (hs₁.add hs₂) u x
  have hm1 : Integrable (fun p : E d × E d =>
      s₁ ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs₁ u x
  have hm2 : Integrable (fun p : E d × E d =>
      s₂ ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs₂ u x
  rw [← integral_prod _ hm0, ← integral_prod _ hm1, ← integral_prod _ hm2,
    ← integral_add hm1 hm2]
  congr 1 with p
  simp only [Pi.add_apply]
  ring

private lemma weylCLM_sub {d : ℕ}
    (s₁ s₂ : (E d × E d) → ℂ) (hs₁ : Integrable s₁) (hs₂ : Integrable s₂) :
    weylCLM (s₁ - s₂) (hs₁.sub hs₂) = weylCLM s₁ hs₁ - weylCLM s₂ hs₂ := by
  refine weylCLM_congr_fun (s₁ - s₂) (hs₁.sub hs₂) _ fun u => ?_
  rw [sub_apply, weylCLM_schwartz, weylCLM_schwartz, weylCLM_schwartz]
  apply Lp.ext
  have h0 := (weylOp_memLp (hs₁.sub hs₂) u).coeFn_toLp
  have hs := Lp.coeFn_sub ((weylOp_memLp hs₁ u).toLp _) ((weylOp_memLp hs₂ u).toLp _)
  have h1 := (weylOp_memLp hs₁ u).coeFn_toLp
  have h2 := (weylOp_memLp hs₂ u).coeFn_toLp
  filter_upwards [h0, hs, h1, h2] with x hx0 hxs hx1 hx2
  rw [hx0, hxs, Pi.sub_apply, hx1, hx2]
  unfold OMA.S_mo_198290.weylOp
  rw [← smul_sub]
  congr 1
  have hm0 : Integrable (fun p : E d × E d =>
      (s₁ - s₂) ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand (hs₁.sub hs₂) u x
  have hm1 : Integrable (fun p : E d × E d =>
      s₁ ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs₁ u x
  have hm2 : Integrable (fun p : E d × E d =>
      s₂ ((2 : ℝ)⁻¹ • (x + p.2), p.1) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - p.2) p.1 : ℂ)) * u p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_weylSlice_integrand hs₂ u x
  rw [← integral_prod _ hm0, ← integral_prod _ hm1, ← integral_prod _ hm2,
    ← integral_sub hm1 hm2]
  congr 1 with p
  simp only [Pi.sub_apply]
  ring

/-! ### Part 2: Tensor-product approximation in `Lᵖ(E d × E d)` (`p ∈ {1, 2}`) -/

private lemma measurable_extendOnClosed {d : ℕ} {B : Set (E d)} (hB : IsClosed B)
    (a : C(↥B, ℂ)) : Measurable (fun x : E d => if hx : x ∈ B then a ⟨x, hx⟩ else 0) := by
  refine measurable_of_isOpen fun U hU => ?_
  let f : E d → ℂ := fun x => if hx : x ∈ B then a ⟨x, hx⟩ else 0
  have hemb := hB.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hpre : f ⁻¹' U = (if (0 : ℂ) ∈ U then Bᶜ else ∅) ∪ (Subtype.val '' (a ⁻¹' U)) := by
    ext x
    by_cases hx : x ∈ B
    · have hnotin : x ∉ (if (0 : ℂ) ∈ U then Bᶜ else ∅) := by
        split_ifs <;> simp [hx]
      simp only [f, Set.mem_preimage, dif_pos hx, Set.mem_union, hnotin, false_or,
        Set.mem_image, Subtype.exists]
      exact ⟨fun h => ⟨x, hx, h, rfl⟩, fun ⟨y, hy, hya, hyx⟩ => by subst hyx; exact hya⟩
    · simp only [f, Set.mem_preimage, dif_neg hx, Set.mem_union, Set.mem_image, Subtype.exists]
      constructor
      · intro h0
        left
        simp [h0, hx]
      · rintro (hleft | ⟨y, hy, _, rfl⟩)
        · by_cases h0 : (0 : ℂ) ∈ U
          · exact h0
          · simp [h0] at hleft
        · exact False.elim (hx hy)
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hB.measurableSet.compl
    · exact MeasurableSet.empty
  · exact hemb.measurableSet_image.mpr ((hU.preimage a.continuous).measurableSet)

private lemma memLp_prod_approx_sum_mul {d : ℕ}
    (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (f : E d × E d → ℂ) (hf : MemLp f p volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a b : Fin n → E d → ℂ),
      (∀ i, MemLp (a i) p volume ∧ MemLp (b i) p volume) ∧
      eLpNorm (fun z => f z - ∑ i, a i z.1 * b i z.2) p volume ≤ ENNReal.ofReal ε := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hε2 : (ENNReal.ofReal (ε / 2)) ≠ 0 := by
    simp [half_pos hε]
  rcases hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hε2 with
    ⟨g, hg_supp, hg_err, hg_cont, hg_mem⟩
  have htsupp_bdd : Bornology.IsBounded (tsupport g) := hg_supp.isCompact.isBounded
  rcases htsupp_bdd.subset_closedBall (0 : E d × E d) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : Set (E d) := Metric.closedBall (0 : E d) R
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have hB_comp : IsCompact B := isCompact_closedBall 0 R
  have : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB_comp
  have hsupp_sub : ∀ z : E d × E d, z ∉ B ×ˢ B → g z = 0 := by
    intro z hz
    by_contra hgz
    have hmem : z ∈ tsupport g := subset_tsupport g hgz
    have hball := hR₀ hmem
    have hballR : z ∈ Metric.closedBall (0 : E d × E d) R :=
      Metric.closedBall_subset_closedBall (le_max_left _ _) hball
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hballR
    exact hz ⟨by simpa [B, Metric.mem_closedBall, dist_zero_right] using hballR.1,
      by simpa [B, Metric.mem_closedBall, dist_zero_right] using hballR.2⟩
  let sepAlg : StarSubalgebra ℂ C(↥B × ↥B, ℂ) :=
    { carrier := {F : C(↥B × ↥B, ℂ) |
        ∃ (n : ℕ) (a b : Fin n → C(↥B, ℂ)), ∀ q, F q = ∑ i, a i q.1 * b i q.2}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun _ => by simp⟩
      add_mem' := by
        rintro _ _ ⟨n₁, a₁, b₁, h₁⟩ ⟨n₂, a₂, b₂, h₂⟩
        refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, fun q => ?_⟩
        simp only [ContinuousMap.add_apply, h₁, h₂, Fin.sum_univ_add, Fin.addCases_left,
          Fin.addCases_right]
      algebraMap_mem' := fun c =>
        ⟨1, fun _ => ContinuousMap.const _ c, fun _ => 1, fun q => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n₁, a₁, b₁, h₁⟩ ⟨n₂, a₂, b₂, h₂⟩
        refine ⟨n₁ * n₂,
          fun k => a₁ (finProdFinEquiv.symm k).1 * a₂ (finProdFinEquiv.symm k).2,
          fun k => b₁ (finProdFinEquiv.symm k).1 * b₂ (finProdFinEquiv.symm k).2, fun q => ?_⟩
        rw [ContinuousMap.mul_apply, h₁, h₂, Fintype.sum_mul_sum]
        rw [← Fintype.sum_equiv finProdFinEquiv
          (fun p : Fin n₁ × Fin n₂ => a₁ p.1 q.1 * b₁ p.1 q.2 * (a₂ p.2 q.1 * b₂ p.2 q.2))
          (fun k => (a₁ (finProdFinEquiv.symm k).1 * a₂ (finProdFinEquiv.symm k).2) q.1 *
            (b₁ (finProdFinEquiv.symm k).1 * b₂ (finProdFinEquiv.symm k).2) q.2)
          (fun p => by simp only [ContinuousMap.mul_apply, Equiv.symm_apply_apply]; ring)]
        exact (Fintype.sum_prod_type
          (fun p : Fin n₁ × Fin n₂ =>
            a₁ p.1 q.1 * b₁ p.1 q.2 * (a₂ p.2 q.1 * b₂ p.2 q.2))).symm
      star_mem' := by
        rintro _ ⟨n, a, b, h⟩
        refine ⟨n, fun i => star (a i), fun i => star (b i), fun q => ?_⟩
        simp only [ContinuousMap.star_apply, h, star_sum, star_mul'] }
  have hsep : sepAlg.SeparatesPoints := by
    intro q₁ q₂ hne
    by_cases h1 : q₁.1 ≠ q₂.1
    · let a0 : C(↥B, ℂ) := ⟨fun x => (dist (x : E d) (q₁.1 : E d) : ℂ), by fun_prop⟩
      let F : C(↥B × ↥B, ℂ) := ⟨fun q => a0 q.1 * 1, by fun_prop⟩
      refine ⟨F, ⟨F, ⟨1, fun _ => a0, fun _ => 1, fun q => by simp [F]⟩, rfl⟩, ?_⟩
      change a0 q₁.1 * 1 ≠ a0 q₂.1 * 1
      simp only [a0, ContinuousMap.coe_mk, mul_one, ne_eq, Complex.ofReal_inj]
      rw [dist_self]
      intro h0
      exact h1 (Subtype.ext (dist_eq_zero.mp h0.symm).symm)
    · push Not at h1
      have h2 : q₁.2 ≠ q₂.2 := fun h => hne (Prod.ext h1 h)
      let b0 : C(↥B, ℂ) := ⟨fun y => (dist (y : E d) (q₁.2 : E d) : ℂ), by fun_prop⟩
      let F : C(↥B × ↥B, ℂ) := ⟨fun q => 1 * b0 q.2, by fun_prop⟩
      refine ⟨F, ⟨F, ⟨1, fun _ => 1, fun _ => b0, fun q => by simp [F]⟩, rfl⟩, ?_⟩
      change 1 * b0 q₁.2 ≠ 1 * b0 q₂.2
      simp only [b0, ContinuousMap.coe_mk, one_mul, ne_eq, Complex.ofReal_inj]
      rw [dist_self]
      intro h0
      exact h2 (Subtype.ext (dist_eq_zero.mp h0.symm).symm)
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints sepAlg hsep
  let gB : C(↥B × ↥B, ℂ) :=
    ⟨fun q => g (q.1.val, q.2.val),
      hg_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hmem_clos : gB ∈ closure (sepAlg : Set C(↥B × ↥B, ℂ)) := by
    change gB ∈ (sepAlg.topologicalClosure : Set C(↥B × ↥B, ℂ))
    rw [hdense]; trivial
  have hvolB : volume (B ×ˢ B) < ⊤ := (hB_comp.prod hB_comp).measure_lt_top
  let volR : ℝ := (volume (B ×ˢ B)).toReal
  let η : ℝ := (ε / 2) / (volR ^ (1 / p.toReal) + 1)
  have hη_pos : 0 < η := by
    have h1 : 0 ≤ volR ^ (1 / p.toReal) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    exact div_pos (half_pos hε) (by linarith)
  rcases Metric.mem_closure_iff.mp hmem_clos η hη_pos with ⟨F, hF_mem, hF_dist⟩
  rcases hF_mem with ⟨n, a, b, hF_eq⟩
  let aExt : Fin n → E d → ℂ := fun i x => if hx : x ∈ B then a i ⟨x, hx⟩ else 0
  let bExt : Fin n → E d → ℂ := fun i y => if hy : y ∈ B then b i ⟨y, hy⟩ else 0
  have ha_mem : ∀ i : Fin n, MemLp (aExt i) p volume := by
    intro i
    have hcont_bdd : ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ q : ↥B, ‖a i q‖ ≤ Ca := by
      rcases (isCompact_univ.image (a i).continuous.norm).bddAbove with ⟨Ca, hCa⟩
      exact ⟨max Ca 0, le_max_right _ _, fun q =>
        (hCa ⟨q, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)⟩
    rcases hcont_bdd with ⟨Ca, _, hCa⟩
    have hm : AEStronglyMeasurable (aExt i) volume :=
      (measurable_extendOnClosed hB_closed (a i)).aestronglyMeasurable
    have hind : MemLp (B.indicator (fun _ => Ca)) p volume :=
      memLp_indicator_const p hB_closed.measurableSet Ca (Or.inr hB_comp.measure_lt_top.ne)
    refine MemLp.mono' hind hm ?_
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ B
    · simp only [aExt, dif_pos hx, Set.indicator_of_mem hx]
      exact hCa ⟨x, hx⟩
    · simp [aExt, dif_neg hx, Set.indicator_of_notMem hx]
  have hb_mem : ∀ i : Fin n, MemLp (bExt i) p volume := by
    intro i
    have hcont_bdd : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ q : ↥B, ‖b i q‖ ≤ Cb := by
      rcases (isCompact_univ.image (b i).continuous.norm).bddAbove with ⟨Cb, hCb⟩
      exact ⟨max Cb 0, le_max_right _ _, fun q =>
        (hCb ⟨q, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)⟩
    rcases hcont_bdd with ⟨Cb, _, hCb⟩
    have hm : AEStronglyMeasurable (bExt i) volume :=
      (measurable_extendOnClosed hB_closed (b i)).aestronglyMeasurable
    have hind : MemLp (B.indicator (fun _ => Cb)) p volume :=
      memLp_indicator_const p hB_closed.measurableSet Cb (Or.inr hB_comp.measure_lt_top.ne)
    refine MemLp.mono' hind hm ?_
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ B
    · simp only [bExt, dif_pos hy, Set.indicator_of_mem hy]
      exact hCb ⟨y, hy⟩
    · simp [bExt, dif_neg hy, Set.indicator_of_notMem hy]
  refine ⟨n, aExt, bExt, fun i => ⟨ha_mem i, hb_mem i⟩, ?_⟩
  have hpt : ∀ z : E d × E d,
      ‖g z - ∑ i : Fin n, aExt i z.1 * bExt i z.2‖ ≤
        ‖((B ×ˢ B).indicator (fun _ => η) z : ℝ)‖ := by
    intro z
    by_cases hz : z ∈ B ×ˢ B
    · have hz1 : z.1 ∈ B := hz.1
      have hz2 : z.2 ∈ B := hz.2
      simp only [Set.indicator_of_mem hz, Real.norm_of_nonneg hη_pos.le]
      have hdiff : ‖g z - ∑ i : Fin n, aExt i z.1 * bExt i z.2‖ =
          dist (gB ⟨⟨z.1, hz1⟩, ⟨z.2, hz2⟩⟩) (F ⟨⟨z.1, hz1⟩, ⟨z.2, hz2⟩⟩) := by
        rw [dist_eq_norm]
        congr 1
        change g z - ∑ i, (if h1 : z.1 ∈ B then a i ⟨z.1, h1⟩ else 0) *
            (if h2 : z.2 ∈ B then b i ⟨z.2, h2⟩ else 0) =
          gB ⟨⟨z.1, hz1⟩, ⟨z.2, hz2⟩⟩ - F ⟨⟨z.1, hz1⟩, ⟨z.2, hz2⟩⟩
        simp only [dif_pos hz1, dif_pos hz2, gB, ContinuousMap.coe_mk, hF_eq]
      rw [hdiff]
      calc dist (gB ⟨⟨z.1, hz1⟩, ⟨z.2, hz2⟩⟩) (F ⟨⟨z.1, hz1⟩, ⟨z.2, hz2⟩⟩)
          = ‖(gB - F) ⟨⟨z.1, hz1⟩, ⟨z.2, hz2⟩⟩‖ := dist_eq_norm _ _
        _ ≤ ‖gB - F‖ := ContinuousMap.norm_coe_le_norm _ _
        _ = dist gB F := (dist_eq_norm _ _).symm
        _ ≤ η := hF_dist.le
    · have hgz0 := hsupp_sub z hz
      have hsum0 : ∑ i : Fin n, aExt i z.1 * bExt i z.2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hz1 : z.1 ∈ B
        · have hz2 : z.2 ∉ B := fun h2 => hz ⟨hz1, h2⟩
          simp [bExt, dif_neg hz2]
        · simp [aExt, dif_neg hz1]
      simp [hgz0, hsum0, Set.indicator_of_notMem hz]
  have hel_ind : eLpNorm (fun z : E d × E d => g z - ∑ i : Fin n, aExt i z.1 * bExt i z.2) p volume ≤
      ENNReal.ofReal (ε / 2) := by
    calc eLpNorm (fun z : E d × E d => g z - ∑ i : Fin n, aExt i z.1 * bExt i z.2) p volume
        ≤ eLpNorm ((B ×ˢ B).indicator (fun _ : E d × E d => η)) p volume :=
          eLpNorm_mono (fun z => hpt z)
      _ = ENNReal.ofReal η * (volume (B ×ˢ B)) ^ (1 / p.toReal) := by
          rw [eLpNorm_indicator_const (hB_closed.measurableSet.prod hB_closed.measurableSet) hp0 hp_top,
            ← ofReal_norm, Real.norm_of_nonneg hη_pos.le, one_div]
      _ ≤ ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_toReal hvolB.ne,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul hη_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [η, volR]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hv0 : 0 ≤ (volume (B ×ˢ B)).toReal ^ (1 / p.toReal) :=
            Real.rpow_nonneg ENNReal.toReal_nonneg _
          nlinarith
  calc eLpNorm (fun z : E d × E d => f z - ∑ i : Fin n, aExt i z.1 * bExt i z.2) p volume
      = eLpNorm ((fun z => f z - g z) +
          fun z => g z - ∑ i : Fin n, aExt i z.1 * bExt i z.2) p volume := by
        congr 1 with z; simp
    _ ≤ eLpNorm (fun z => f z - g z) p volume +
          eLpNorm (fun z => g z - ∑ i : Fin n, aExt i z.1 * bExt i z.2) p volume := by
        refine eLpNorm_add_le ?_ ?_ hp1
        · exact hf.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable
        · refine hg_mem.aestronglyMeasurable.sub ?_
          have hsum_f : (fun z : E d × E d => ∑ i : Fin n, aExt i z.1 * bExt i z.2) =
              ∑ i : Fin n, fun z : E d × E d => aExt i z.1 * bExt i z.2 := by
            ext z; simp
          rw [hsum_f]
          exact Finset.aestronglyMeasurable_sum _ fun i _ =>
            ((ha_mem i).aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).mul
              ((hb_mem i).aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hg_err hel_ind
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-! ### Part 3: Compactness for elementary Schwartz symbols `φ(y) * ψ(ξ)` -/

private noncomputable def tensorRankOp {d : ℕ}
    (a b : E d → ℂ) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) : L2 d →L[ℂ] L2 d :=
  ContinuousLinearMap.smulRight (innerSL ℂ (hb.star.toLp (star b))) (ha.toLp a)

private lemma tensorRankOp_compact {d : ℕ}
    (a b : E d → ℂ) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    IsCompactOperator (tensorRankOp a b ha hb) := by
  let L₁ : ℂ →L[ℂ] L2 d := (ContinuousLinearMap.id ℂ ℂ).smulRight (ha.toLp a)
  let L₂ : L2 d →L[ℂ] ℂ := innerSL ℂ (hb.star.toLp (star b))
  have hrank : tensorRankOp a b ha hb = L₁.comp L₂ := by
    ext u; rfl
  rw [hrank]
  have hL₂ : IsCompactOperator (L₂ : L2 d →ₗ[ℂ] ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom L₂
  exact hL₂.clm_comp L₁

private noncomputable def sumRankOp {d : ℕ} (n : ℕ)
    (a b : Fin n → E d → ℂ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume) : L2 d →L[ℂ] L2 d :=
  ∑ i : Fin n, tensorRankOp (a i) (b i) (ha i) (hb i)

private lemma sumRankOp_compact {d : ℕ} (n : ℕ)
    (a b : Fin n → E d → ℂ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume) :
    IsCompactOperator (sumRankOp n a b ha hb) := by
  unfold sumRankOp
  refine Finset.sum_induction _ (fun (T : L2 d →L[ℂ] L2 d) => IsCompactOperator (⇑T))
    (fun _ _ h₁ h₂ => h₁.add h₂) isCompactOperator_zero fun i _ =>
    tensorRankOp_compact (a i) (b i) (ha i) (hb i)

private lemma lp_coeFn_finset_sum {d : ℕ} {ι : Type*} (S : Finset ι) (f : ι → L2 d) :
    ((∑ i ∈ S, f i : L2 d) : E d → ℂ) =ᵐ[volume] fun x => ∑ i ∈ S, (f i : E d → ℂ) x := by
  classical
  induction S using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := ℂ) (α := E d) 2 volume] with x hx
    simp only [Finset.sum_empty]
    rw [hx, Pi.zero_apply]
  | @insert a s has ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert has, hadd, Pi.add_apply, hsum, Finset.sum_insert has]

private lemma sumRankOp_apply_ae {d : ℕ} (n : ℕ)
    (a b : Fin n → E d → ℂ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume) (u : L2 d) :
    ∀ᵐ x : E d ∂volume,
      (sumRankOp n a b ha hb u) x =
        ∫ x' : E d, (∑ i : Fin n, a i x * b i x') * u x' := by
  have hsum_ae : (sumRankOp n a b ha hb u : E d → ℂ) =ᵐ[volume]
      fun x => ∑ i : Fin n,
        (innerSL ℂ ((hb i).star.toLp (star (b i))) u) * a i x := by
    have hfin : ∀ i : Fin n,
        (tensorRankOp (a i) (b i) (ha i) (hb i) u : E d → ℂ) =ᵐ[volume]
          fun x => (innerSL ℂ ((hb i).star.toLp (star (b i))) u) * a i x := by
      intro i
      have hsmul := Lp.coeFn_smul
        (innerSL ℂ ((hb i).star.toLp (star (b i))) u) ((ha i).toLp (a i))
      filter_upwards [hsmul, (ha i).coeFn_toLp] with x hxs hxa
      rw [tensorRankOp, ContinuousLinearMap.smulRight_apply]
      rw [hxs, Pi.smul_apply, smul_eq_mul, hxa]
    have hsum := lp_coeFn_finset_sum (Finset.univ : Finset (Fin n))
      fun i => tensorRankOp (a i) (b i) (ha i) (hb i) u
    have h_all : ∀ᵐ x : E d ∂volume, ∀ i : Fin n,
        (tensorRankOp (a i) (b i) (ha i) (hb i) u) x =
          (innerSL ℂ ((hb i).star.toLp (star (b i))) u) * a i x :=
      ae_all_iff.mpr hfin
    filter_upwards [hsum, h_all] with x hx_sum hx_all
    change ((∑ i : Fin n, tensorRankOp (a i) (b i) (ha i) (hb i)) u) x = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact hx_sum.trans (Finset.sum_congr rfl fun i _ => hx_all i)
  have hcoeff : ∀ i : Fin n,
      (innerSL ℂ ((hb i).star.toLp (star (b i))) u) =
        ∫ x' : E d, b i x' * u x' := by
    intro i
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hb i).star.coeFn_toLp] with x' hx'
    change inner ℂ (((hb i).star.toLp (star (b i))) x') (u x') = b i x' * u x'
    rw [RCLike.inner_apply', hx', Pi.star_apply]
    change star (star (b i x')) * u x' = b i x' * u x'
    rw [star_star]
  have hint_bu : ∀ i : Fin n, Integrable (fun x' : E d => b i x' * u x') := fun i =>
    (hb i).integrable_mul (Lp.memLp u)
  filter_upwards [hsum_ae] with x hx
  rw [hx]
  simp_rw [hcoeff]
  have hint_ab : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x' : E d => (a i x * b i x') * u x') := fun i _ => by
    have : (fun x' : E d => (a i x * b i x') * u x') =
        fun x' => a i x * (b i x' * u x') := by ext x'; ring
    rw [this]
    exact (hint_bu i).const_mul (a i x)
  have hpull : ∀ i : Fin n,
      (∫ x' : E d, b i x' * u x') * a i x = ∫ x' : E d, (a i x * b i x') * u x' := by
    intro i
    rw [← integral_mul_const]
    congr 1 with x'
    ring
  simp_rw [hpull]
  rw [← integral_finsetSum _ hint_ab]
  simp_rw [Finset.sum_mul]

private lemma integral_kernel_L2_norm_le {d : ℕ}
    {K : E d × E d → ℂ} (hK : MemLp K 2 volume)
    {f : E d → ℂ} (hf : MemLp f 2 volume) (u : L2 d)
    (hKx_meas : ∀ᵐ x : E d ∂volume, AEStronglyMeasurable (fun x' : E d => K (x, x')) volume)
    (hf_eq : ∀ᵐ x : E d ∂volume, f x = ∫ x' : E d, K (x, x') * u x') :
    ‖hf.toLp f‖ ≤ ‖hK.toLp K‖ * ‖u‖ := by
  have hK_sq : Integrable (fun p : E d × E d => ‖K p‖ ^ (2 : ℝ)) :=
    hK.integrable_norm_rpow (by norm_num) (by norm_num)
  have hu_sq : Integrable (fun x' : E d => ‖u x'‖ ^ (2 : ℝ)) :=
    (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
  have hf_sq : Integrable (fun x : E d => ‖f x‖ ^ (2 : ℝ)) :=
    hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hu_norm : (∫ x' : E d, ‖u x'‖ ^ (2 : ℝ)) = ‖u‖ ^ 2 := by
    have hL : ‖u‖ = (∫ x' : E d, ‖u x'‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 := norm_sq_rpow_half (Lp.memLp u)
      rwa [Lp.toLp_coeFn] at h1
    rw [hL, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  have hK_norm : (∫ p : E d × E d, ‖K p‖ ^ (2 : ℝ)) = ‖hK.toLp K‖ ^ 2 := by
    have h1 := norm_sq_rpow_half hK
    rw [h1, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  have hf_norm : (∫ x : E d, ‖f x‖ ^ (2 : ℝ)) = ‖hf.toLp f‖ ^ 2 := by
    have h1 := norm_sq_rpow_half hf
    rw [h1, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  have hK_sq' : Integrable (fun p : E d × E d => ‖K p‖ ^ (2 : ℝ)) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hpt : ∀ᵐ x : E d ∂volume,
      ‖f x‖ ^ (2 : ℝ) ≤ (∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) * ‖u‖ ^ 2 := by
    filter_upwards [hf_eq, hKx_meas, hK_sq'.prod_right_ae] with x hx_eq hxm hx_int
    have hKx_mem : MemLp (fun x' : E d => K (x, x')) 2 volume :=
      (integrable_norm_rpow_iff hxm (by norm_num) (by norm_num)).mp (by
        simpa only [ENNReal.toReal_ofNat] using hx_int)
    have hKx_mem' : MemLp (fun x' : E d => K (x, x')) (ENNReal.ofReal 2) volume := by
      rwa [ENNReal.ofReal_ofNat]
    have hu_mem' : MemLp (u : E d → ℂ) (ENNReal.ofReal 2) volume := by
      rw [ENNReal.ofReal_ofNat]
      exact Lp.memLp u
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hKx_mem' hu_mem'
    have hnorm_le : ‖f x‖ ≤
        (∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ‖u‖ := by
      rw [hx_eq]
      calc ‖∫ x' : E d, K (x, x') * u x'‖
          ≤ ∫ x' : E d, ‖K (x, x')‖ * ‖u x'‖ := by
            refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
            congr 1 with x'; exact norm_mul _ _
        _ ≤ (∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫ x' : E d, ‖u x'‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
        _ = (∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ‖u‖ := by
            rw [hu_norm, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u)]
            norm_num
    rw [Real.rpow_two]
    calc ‖f x‖ ^ 2
        = ‖f x‖ * ‖f x‖ := sq _
      _ ≤ ((∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ‖u‖) *
            ((∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * ‖u‖) :=
          mul_self_le_mul_self (norm_nonneg _) hnorm_le
      _ = ((∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * ‖u‖ ^ 2 := by
          rw [Real.rpow_two]; ring
      _ = (∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) * ‖u‖ ^ 2 := by
          rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
          norm_num
  have hint_total : Integrable (fun x : E d => (∫ x' : E d, ‖K (x, x')‖ ^ (2 : ℝ)) * ‖u‖ ^ 2) :=
    (hK_sq'.integral_prod_left).mul_const _
  have hsq_le : ‖hf.toLp f‖ ^ 2 ≤ (‖hK.toLp K‖ * ‖u‖) ^ 2 := by
    rw [← hf_norm, mul_pow, ← hK_norm, Measure.volume_eq_prod,
      integral_prod _ hK_sq', ← integral_mul_const]
    exact integral_mono_ae hf_sq hint_total hpt
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq_le

private lemma memLp_sum_prod {d : ℕ} (n : ℕ) (a b : Fin n → E d → ℂ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume) :
    MemLp (fun p : E d × E d => ∑ i : Fin n, a i p.1 * b i p.2) 2 volume := by
  refine memLp_finsetSum _ fun i _ => ?_
  have ha_sq : Integrable (fun x : E d => ‖a i x‖ ^ (2 : ℝ)) :=
    (ha i).integrable_norm_rpow (by norm_num) (by norm_num)
  have hb_sq : Integrable (fun y : E d => ‖b i y‖ ^ (2 : ℝ)) :=
    (hb i).integrable_norm_rpow (by norm_num) (by norm_num)
  have hm : AEStronglyMeasurable (fun p : E d × E d => a i p.1 * b i p.2) volume :=
    ((ha i).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((hb i).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp ?_
  refine (ha_sq.mul_prod hb_sq).congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofNat, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

private lemma sumRankOp_sub_opNorm_le {d : ℕ}
    (n₁ : ℕ) (a₁ b₁ : Fin n₁ → E d → ℂ)
    (ha₁ : ∀ i, MemLp (a₁ i) 2 volume) (hb₁ : ∀ i, MemLp (b₁ i) 2 volume)
    (n₂ : ℕ) (a₂ b₂ : Fin n₂ → E d → ℂ)
    (ha₂ : ∀ i, MemLp (a₂ i) 2 volume) (hb₂ : ∀ i, MemLp (b₂ i) 2 volume) :
    ‖sumRankOp n₁ a₁ b₁ ha₁ hb₁ - sumRankOp n₂ a₂ b₂ ha₂ hb₂‖ ≤
      ‖(memLp_sum_prod n₁ a₁ b₁ ha₁ hb₁ |>.sub
        (memLp_sum_prod n₂ a₂ b₂ ha₂ hb₂)).toLp
        (fun p : E d × E d => (∑ i : Fin n₁, a₁ i p.1 * b₁ i p.2) -
          (∑ j : Fin n₂, a₂ j p.1 * b₂ j p.2))‖ := by
  let K₁ : E d × E d → ℂ := fun p => ∑ i : Fin n₁, a₁ i p.1 * b₁ i p.2
  let K₂ : E d × E d → ℂ := fun p => ∑ j : Fin n₂, a₂ j p.1 * b₂ j p.2
  have hK₁ := memLp_sum_prod n₁ a₁ b₁ ha₁ hb₁
  have hK₂ := memLp_sum_prod n₂ a₂ b₂ ha₂ hb₂
  have hK_diff := hK₁.sub hK₂
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  set diffOp := (sumRankOp n₁ a₁ b₁ ha₁ hb₁ - sumRankOp n₂ a₂ b₂ ha₂ hb₂) u
  have h_eq : diffOp = (Lp.memLp diffOp).toLp (diffOp : E d → ℂ) := (Lp.toLp_coeFn diffOp _).symm
  rw [h_eq]
  refine integral_kernel_L2_norm_le hK_diff (Lp.memLp diffOp) u ?_ ?_
  · refine ae_of_all _ fun x => ?_
    change AEStronglyMeasurable (fun x' => K₁ (x, x') - K₂ (x, x')) volume
    have hk1_eq : (fun x' => K₁ (x, x')) = ∑ i : Fin n₁, fun x' => a₁ i x * b₁ i x' := by
      ext x'; simp [K₁]
    have hk2_eq : (fun x' => K₂ (x, x')) = ∑ j : Fin n₂, fun x' => a₂ j x * b₂ j x' := by
      ext x'; simp [K₂]
    have hm1 : AEStronglyMeasurable (fun x' => K₁ (x, x')) volume := by
      rw [hk1_eq]
      exact Finset.aestronglyMeasurable_sum _ fun i _ =>
        (hb₁ i).aestronglyMeasurable.const_mul (a₁ i x)
    have hm2 : AEStronglyMeasurable (fun x' => K₂ (x, x')) volume := by
      rw [hk2_eq]
      exact Finset.aestronglyMeasurable_sum _ fun j _ =>
        (hb₂ j).aestronglyMeasurable.const_mul (a₂ j x)
    exact hm1.sub hm2
  · have h1 := sumRankOp_apply_ae n₁ a₁ b₁ ha₁ hb₁ u
    have h2 := sumRankOp_apply_ae n₂ a₂ b₂ ha₂ hb₂ u
    have hs := Lp.coeFn_sub (sumRankOp n₁ a₁ b₁ ha₁ hb₁ u) (sumRankOp n₂ a₂ b₂ ha₂ hb₂ u)
    filter_upwards [h1, h2, hs] with x hx1 hx2 hxs
    change ((sumRankOp n₁ a₁ b₁ ha₁ hb₁ u - sumRankOp n₂ a₂ b₂ ha₂ hb₂ u) : L2 d) x = _
    rw [hxs, Pi.sub_apply, hx1, hx2]
    have hint1 : Integrable (fun x' => K₁ (x, x') * u x') := by
      have : (fun x' => K₁ (x, x') * u x') = fun x' => ∑ i, a₁ i x * (b₁ i x' * u x') := by
        ext x'; simp [K₁, Finset.sum_mul, mul_assoc]
      rw [this]
      exact integrable_finsetSum _ fun i _ => ((hb₁ i).integrable_mul (Lp.memLp u)).const_mul _
    have hint2 : Integrable (fun x' => K₂ (x, x') * u x') := by
      have : (fun x' => K₂ (x, x') * u x') = fun x' => ∑ j, a₂ j x * (b₂ j x' * u x') := by
        ext x'; simp [K₂, Finset.sum_mul, mul_assoc]
      rw [this]
      exact integrable_finsetSum _ fun j _ => ((hb₂ j).integrable_mul (Lp.memLp u)).const_mul _
    rw [← integral_sub hint1 hint2]
    congr 1 with x'
    change (K₁ (x, x') * u x' - K₂ (x, x') * u x') = (K₁ (x, x') - K₂ (x, x')) * u x'
    ring

private noncomputable def elemKernel {d : ℕ} (φ ψ : SchwartzMap (E d) ℂ) : E d × E d → ℂ :=
  fun p => (2 * Real.pi) ^ (-(d : ℝ)) •
    (φ ((2 : ℝ)⁻¹ • (p.1 + p.2)) * (𝓕⁻ ψ) ((2 * Real.pi)⁻¹ • (p.1 - p.2)))

private lemma elemKernel_memLp {d : ℕ} (φ ψ : SchwartzMap (E d) ℂ) :
    MemLp (elemKernel φ ψ) 2 volume := by
  let g : E d × E d → ℂ := fun q =>
    (2 * Real.pi) ^ (-(d : ℝ)) • (φ q.1 * (𝓕⁻ ψ) ((2 * Real.pi)⁻¹ • q.2))
  have hg_mem : MemLp g 2 volume := by
    have hphi : Integrable (fun y : E d => ‖φ y‖ ^ (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using
        (φ.memLp 2).integrable_norm_rpow (by norm_num) (by norm_num)
    have hpsi_base : MemLp (fun z : E d => ((𝓕⁻ ψ : SchwartzMap (E d) ℂ) z)) 2 volume :=
      (𝓕⁻ ψ).memLp 2
    have hmp0 := measurePreserving_smul d (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
    have hmap : ENNReal.ofReal |(((2 * Real.pi)⁻¹) ^ d)⁻¹| =
        ENNReal.ofReal ((2 * Real.pi) ^ d) := by
      rw [inv_pow, inv_inv, abs_of_nonneg (by positivity)]
    rw [hmap] at hmp0
    have hpsi_m : MemLp (fun w : E d => (𝓕⁻ ψ) ((2 * Real.pi)⁻¹ • w)) 2 volume := by
      change MemLp ((fun z : E d => (𝓕⁻ ψ : SchwartzMap (E d) ℂ) z) ∘
        fun w : E d => (2 * Real.pi)⁻¹ • w) 2 volume
      exact (hpsi_base.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp0
    have hpsi_sq : Integrable (fun w : E d => ‖(𝓕⁻ ψ) ((2 * Real.pi)⁻¹ • w)‖ ^ (2 : ℝ)) := by
      simpa only [ENNReal.toReal_ofNat] using
        hpsi_m.integrable_norm_rpow (by norm_num) (by norm_num)
    have hm : AEStronglyMeasurable
        (fun q : E d × E d => φ q.1 * (𝓕⁻ ψ) ((2 * Real.pi)⁻¹ • q.2)) volume :=
      ((φ.continuous.comp continuous_fst).mul
        ((𝓕⁻ ψ).continuous.comp ((continuous_const_smul _).comp continuous_snd))).aestronglyMeasurable
    have hprod : MemLp (fun q : E d × E d => φ q.1 * (𝓕⁻ ψ) ((2 * Real.pi)⁻¹ • q.2)) 2 volume := by
      refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp ?_
      refine (hphi.mul_prod hpsi_sq).congr (ae_of_all _ fun q => ?_)
      dsimp only
      rw [ENNReal.toReal_ofNat, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        SchwartzMap.fourierInv_coe]
    exact hprod.const_smul ((2 * Real.pi) ^ (-(d : ℝ)))
  have hcomp : elemKernel φ ψ = g ∘ shearEquiv d := by
    ext p
    rfl
  rw [hcomp]
  exact hg_mem.comp_measurePreserving (measurePreserving_shearEquiv d)

private lemma weylOp_elem_eq_integral_kernel {d : ℕ} (φ ψ u : SchwartzMap (E d) ℂ) (x : E d) :
    OMA.S_mo_198290.weylOp d (fun q => φ q.1 * ψ q.2) u x =
      ∫ x' : E d, elemKernel φ ψ (x, x') * u x' := by
  have hs_int : Integrable (fun q : E d × E d => φ q.1 * ψ q.2) :=
    (φ.integrable).mul_prod (ψ.integrable)
  have hslice := integrable_weylSlice_integrand hs_int u x
  unfold OMA.S_mo_198290.weylOp elemKernel
  rw [integral_integral_swap hslice, ← integral_smul]
  congr 1 with x'
  have hpull : (∫ ξ : E d, (φ ((2 : ℝ)⁻¹ • (x + x')) * ψ ξ) *
      Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - x') ξ : ℂ)) * u x') =
      φ ((2 : ℝ)⁻¹ • (x + x')) *
        (∫ ξ : E d, Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - x') ξ : ℂ)) * ψ ξ) * u x' := by
    have hrw : (fun ξ : E d => (φ ((2 : ℝ)⁻¹ • (x + x')) * ψ ξ) *
        Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - x') ξ : ℂ)) * u x') =
        fun ξ : E d => (φ ((2 : ℝ)⁻¹ • (x + x')) * u x') *
          (Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - x') ξ : ℂ)) * ψ ξ) := by
      ext ξ; ring
    rw [hrw, integral_const_mul]
    ring
  have hft : (∫ ξ : E d, Complex.exp (Complex.I * (@inner ℝ (E d) _ (x - x') ξ : ℂ)) * ψ ξ) =
      (𝓕⁻ ψ) ((2 * Real.pi)⁻¹ • (x - x')) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    congr 1 with ξ
    rw [smul_eq_mul, real_inner_smul_right]
    have h2pi : 2 * Real.pi * ((2 * Real.pi)⁻¹ * @inner ℝ (E d) _ ξ (x - x')) =
        @inner ℝ (E d) _ (x - x') ξ := by
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, real_inner_comm]
    rw [h2pi]
    ring_nf
  simp only [Complex.real_smul, hpull, hft]
  ring

private lemma elemKernel_slice_aestronglyMeasurable {d : ℕ}
    (φ ψ : SchwartzMap (E d) ℂ) (x : E d) :
    AEStronglyMeasurable (fun x' : E d => elemKernel φ ψ (x, x')) volume := by
  dsimp [elemKernel]
  have h1 : Continuous (fun x' : E d => φ ((2 : ℝ)⁻¹ • (x + x'))) :=
    φ.continuous.comp ((continuous_const_smul (2 : ℝ)⁻¹).comp (continuous_const.add continuous_id))
  have h2 : Continuous (fun x' : E d => (𝓕⁻ ψ : SchwartzMap (E d) ℂ) ((2 * Real.pi)⁻¹ • (x - x'))) :=
    (𝓕⁻ ψ : SchwartzMap (E d) ℂ).continuous.comp
      ((continuous_const_smul (2 * Real.pi)⁻¹).comp (continuous_const.sub continuous_id))
  exact ((h1.mul h2).const_smul ((2 * Real.pi) ^ (-(d : ℝ)))).aestronglyMeasurable

private lemma elemKernel_slice_integrable {d : ℕ}
    (φ ψ : SchwartzMap (E d) ℂ) (x : E d) :
    Integrable (fun x' : E d => elemKernel φ ψ (x, x')) := by
  rcases schwartz_bound φ with ⟨Cφ, _, hCφ⟩
  have hpsi_int : Integrable
      (fun x' : E d => (𝓕⁻ ψ : SchwartzMap (E d) ℂ) ((2 * Real.pi)⁻¹ • (x - x'))) volume := by
    have hpsi0 : Integrable (fun z : E d => (𝓕⁻ ψ : SchwartzMap (E d) ℂ) z) volume :=
      (𝓕⁻ ψ : SchwartzMap (E d) ℂ).integrable
    have h1 : MeasurePreserving (fun w : E d => (2 * Real.pi)⁻¹ • w) volume
        (ENNReal.ofReal ((2 * Real.pi) ^ d) • volume) := by
      have hm := measurePreserving_smul d (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
      rwa [inv_pow, inv_inv, abs_of_nonneg (by positivity)] at hm
    have hmp := h1.comp (measurePreserving_subLeft d x)
    have hemb := (smulHomeo d (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).measurableEmbedding.comp
      (Homeomorph.subLeft x).measurableEmbedding
    exact (hmp.integrable_comp_emb hemb).mpr (hpsi0.smul_measure ENNReal.ofReal_ne_top)
  have hg_asm : AEStronglyMeasurable
      (fun x' : E d => ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) • φ ((2 : ℝ)⁻¹ • (x + x'))) volume := by
    have h1 : Continuous (fun x' : E d => φ ((2 : ℝ)⁻¹ • (x + x'))) :=
      φ.continuous.comp ((continuous_const_smul (2 : ℝ)⁻¹).comp (continuous_const.add continuous_id))
    exact (h1.const_smul ((2 * Real.pi) ^ (-(d : ℝ)))).aestronglyMeasurable
  have hg_bdd : ∀ᵐ x' ∂volume,
      ‖((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) • φ ((2 : ℝ)⁻¹ • (x + x'))‖ ≤
        (2 * Real.pi) ^ (-(d : ℝ)) * Cφ := by
    refine ae_of_all _ fun x' => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hCφ _) (by positivity)
  refine (hpsi_int.bdd_mul hg_asm hg_bdd).congr (ae_of_all _ fun x' => ?_)
  dsimp [elemKernel]
  simp only [mul_assoc]

private lemma sumRankOp_sub_weylCLM_ae {d : ℕ} (φ ψ : SchwartzMap (E d) ℂ)
    (m : ℕ) (a b : Fin m → E d → ℂ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume)
    (u : SchwartzMap (E d) ℂ) :
    ∀ᵐ x ∂volume,
      ((sumRankOp m a b ha hb (u.toLp 2) -
          weylCLM (fun q : E d × E d => φ q.1 * ψ q.2)
            (φ.integrable.mul_prod ψ.integrable) (u.toLp 2) : L2 d) : E d → ℂ) x =
        ∫ x', ((fun p : E d × E d => ∑ i : Fin m, a i p.1 * b i p.2) - elemKernel φ ψ)
          (x, x') * (u.toLp 2) x' := by
  let s : E d × E d → ℂ := fun q => φ q.1 * ψ q.2
  have hs : Integrable s := φ.integrable.mul_prod ψ.integrable
  let Km : E d × E d → ℂ := fun p => ∑ i : Fin m, a i p.1 * b i p.2
  let u2 : L2 d := u.toLp 2
  have h1 := sumRankOp_apply_ae m a b ha hb u2
  have h2 := (weylOp_memLp hs u).coeFn_toLp
  have h3 := Lp.coeFn_sub (sumRankOp m a b ha hb u2) (weylCLM s hs u2)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hxs
  rw [hxs, Pi.sub_apply]
  change (sumRankOp m a b ha hb u2) x - (weylCLM s hs u2) x = _
  rw [weylCLM_schwartz s hs u, hx1, hx2, weylOp_elem_eq_integral_kernel φ ψ u x]
  have hint1 : Integrable (fun x' => Km (x, x') * u2 x') := by
    have : (fun x' => Km (x, x') * u2 x') =
        fun x' => ∑ i, a i x * (b i x' * u2 x') := by
      ext x'; simp [Km, Finset.sum_mul, mul_assoc]
    rw [this]
    exact integrable_finsetSum _ fun i _ =>
      ((hb i).integrable_mul (Lp.memLp u2)).const_mul _
  have hint2 : Integrable (fun x' => elemKernel φ ψ (x, x') * u x') := by
    rcases schwartz_bound u with ⟨Cu, _, hCu⟩
    exact ((elemKernel_slice_integrable φ ψ x).bdd_mul (c := Cu)
      u.continuous.aestronglyMeasurable (ae_of_all _ hCu)).congr
      (ae_of_all _ fun x' => mul_comm _ _)
  have hint2' : Integrable (fun x' => elemKernel φ ψ (x, x') * u2 x') := by
    refine hint2.congr ?_
    filter_upwards [SchwartzMap.coeFn_toLp (E := E d) (F := ℂ) u 2 volume] with x' hx'
    rw [hx']
  have heq2 : (∫ x', elemKernel φ ψ (x, x') * u x') =
      ∫ x', elemKernel φ ψ (x, x') * u2 x' := by
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (E := E d) (F := ℂ) u 2 volume] with x' hx'
    rw [hx']
  rw [heq2, ← integral_sub hint1 hint2']
  congr 1 with x'
  dsimp only [Km, u2]
  simp only [Pi.sub_apply, sub_mul]

private lemma lp_sub_norm_comm {d : ℕ} {f g : E d × E d → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖(hg.sub hf).toLp (g - f)‖ = ‖(hf.sub hg).toLp (f - g)‖ := by
  rw [← norm_neg]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg ((hg.sub hf).toLp (g - f)),
    (hg.sub hf).coeFn_toLp,
    (hf.sub hg).coeFn_toLp] with p h1 h2 h3
  rw [h1, Pi.neg_apply, h2, h3]
  simp only [Pi.sub_apply]
  ring

private lemma weylCLM_elem_approx_bound {d : ℕ} (φ ψ : SchwartzMap (E d) ℂ)
    (m : ℕ) (a b : Fin m → E d → ℂ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume)
    (u : SchwartzMap (E d) ℂ) :
    ‖sumRankOp m a b ha hb (u.toLp 2) -
        weylCLM (fun q : E d × E d => φ q.1 * ψ q.2)
          (φ.integrable.mul_prod ψ.integrable) (u.toLp 2)‖ ≤
      ‖((elemKernel_memLp φ ψ).sub (memLp_sum_prod m a b ha hb)).toLp
        (elemKernel φ ψ - fun p : E d × E d => ∑ i : Fin m, a i p.1 * b i p.2)‖ *
        ‖u.toLp 2‖ := by
  let s : E d × E d → ℂ := fun q => φ q.1 * ψ q.2
  have hs : Integrable s := φ.integrable.mul_prod ψ.integrable
  let K : E d × E d → ℂ := elemKernel φ ψ
  have hK : MemLp K 2 volume := elemKernel_memLp φ ψ
  let Km : E d × E d → ℂ := fun p => ∑ i : Fin m, a i p.1 * b i p.2
  have hKm : MemLp Km 2 volume := memLp_sum_prod m a b ha hb
  let u2 : L2 d := u.toLp 2
  set vdiff : L2 d := sumRankOp m a b ha hb u2 - weylCLM s hs u2
  have hdiff_u : MemLp (vdiff : E d → ℂ) 2 volume := Lp.memLp vdiff
  have h_eq1 : vdiff = hdiff_u.toLp (vdiff : E d → ℂ) := (Lp.toLp_coeFn vdiff hdiff_u).symm
  have h_kern : ‖vdiff‖ ≤ ‖(hKm.sub hK).toLp (Km - K)‖ * ‖u2‖ := by
    rw [h_eq1]
    refine integral_kernel_L2_norm_le (hKm.sub hK) hdiff_u u2 (ae_of_all _ fun x => ?_)
      (sumRankOp_sub_weylCLM_ae φ ψ m a b ha hb u)
    have hk_eq : (fun x' : E d => Km (x, x')) = ∑ i : Fin m, fun x' => a i x * b i x' := by
      ext x'; simp [Km]
    have hKnm : AEStronglyMeasurable (fun x' : E d => Km (x, x')) volume := by
      rw [hk_eq]
      exact Finset.aestronglyMeasurable_sum _ fun i _ =>
        (hb i).aestronglyMeasurable.const_mul (a i x)
    exact hKnm.sub (elemKernel_slice_aestronglyMeasurable φ ψ x)
  rwa [lp_sub_norm_comm hK hKm] at h_kern

private lemma elemKernel_approx_seq_norm {d : ℕ}
    {K Kn : E d × E d → ℂ} (hK : MemLp K 2 volume) (hKn : MemLp Kn 2 volume)
    {r : ℝ} (hr : 0 ≤ r) (hK_err : eLpNorm (K - Kn) 2 volume ≤ ENNReal.ofReal r) :
    ‖(hK.sub hKn).toLp (K - Kn)‖ ≤ r := by
  rw [Lp.norm_toLp]
  calc (eLpNorm (K - Kn) 2 volume).toReal
      ≤ (ENNReal.ofReal r).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_err
    _ = r := ENNReal.toReal_ofReal hr

private lemma elemKernel_approx_cauchy {d : ℕ}
    (K : E d × E d → ℂ) (hK : MemLp K 2 volume)
    (m : ℕ → ℕ) (a b : ∀ n, Fin (m n) → E d → ℂ)
    (ha : ∀ n i, MemLp (a n i) 2 volume) (hb : ∀ n i, MemLp (b n i) 2 volume)
    (hK_err : ∀ n : ℕ,
      eLpNorm (fun p : E d × E d => K p - ∑ i : Fin (m n), a n i p.1 * b n i p.2) 2 volume ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1))) :
    CauchySeq (fun n => sumRankOp (m n) (a n) (b n) (ha n) (hb n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
  refine ⟨N, fun n hn k hk => ?_⟩
  let Kn : ℕ → E d × E d → ℂ := fun j p => ∑ i : Fin (m j), a j i p.1 * b j i p.2
  have hKn : ∀ j, MemLp (Kn j) 2 volume := fun j => memLp_sum_prod (m j) (a j) (b j) (ha j) (hb j)
  have hdiff := sumRankOp_sub_opNorm_le (m n) (a n) (b n) (ha n) (hb n)
    (m k) (a k) (b k) (ha k) (hb k)
  have hvec : ((hKn n).sub (hKn k)).toLp (Kn n - Kn k) =
      (hK.sub (hKn k)).toLp (K - Kn k) - (hK.sub (hKn n)).toLp (K - Kn n) := by
    apply Lp.ext
    filter_upwards [((hKn n).sub (hKn k)).coeFn_toLp,
      Lp.coeFn_sub ((hK.sub (hKn k)).toLp (K - Kn k)) ((hK.sub (hKn n)).toLp (K - Kn n)),
      (hK.sub (hKn k)).coeFn_toLp, (hK.sub (hKn n)).coeFn_toLp] with p h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, Pi.sub_apply, Pi.sub_apply]
    ring
  have hLp_tri : ‖((hKn n).sub (hKn k)).toLp (Kn n - Kn k)‖ ≤
      ‖(hK.sub (hKn n)).toLp (K - Kn n)‖ + ‖(hK.sub (hKn k)).toLp (K - Kn k)‖ := by
    rw [hvec]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hn_norm : ‖(hK.sub (hKn n)).toLp (K - Kn n)‖ ≤ 1 / ((n : ℝ) + 1) :=
    elemKernel_approx_seq_norm hK (hKn n) (by positivity) (hK_err n)
  have hk_norm : ‖(hK.sub (hKn k)).toLp (K - Kn k)‖ ≤ 1 / ((k : ℝ) + 1) :=
    elemKernel_approx_seq_norm hK (hKn k) (by positivity) (hK_err k)
  have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  calc dist (sumRankOp (m n) (a n) (b n) (ha n) (hb n))
        (sumRankOp (m k) (a k) (b k) (ha k) (hb k))
      = ‖sumRankOp (m n) (a n) (b n) (ha n) (hb n) -
          sumRankOp (m k) (a k) (b k) (ha k) (hb k)‖ := dist_eq_norm _ _
    _ ≤ ‖((hKn n).sub (hKn k)).toLp (Kn n - Kn k)‖ := hdiff
    _ ≤ ‖(hK.sub (hKn n)).toLp (K - Kn n)‖ + ‖(hK.sub (hKn k)).toLp (K - Kn k)‖ := hLp_tri
    _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hn_norm hk_norm
    _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add hn_le hk_le
    _ < ε / 2 + ε / 2 := add_lt_add hN hN
    _ = ε := add_halves ε

private lemma weylCLM_elem_tendsto_schwartz {d : ℕ} (φ ψ : SchwartzMap (E d) ℂ)
    (m : ℕ → ℕ) (a b : ∀ n, Fin (m n) → E d → ℂ)
    (ha : ∀ n i, MemLp (a n i) 2 volume) (hb : ∀ n i, MemLp (b n i) 2 volume)
    (hK_err : ∀ n : ℕ,
      eLpNorm (fun p : E d × E d =>
        elemKernel φ ψ p - ∑ i : Fin (m n), a n i p.1 * b n i p.2) 2 volume ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    (u : SchwartzMap (E d) ℂ) :
    Tendsto (fun n => sumRankOp (m n) (a n) (b n) (ha n) (hb n) (u.toLp 2)) atTop
      (nhds (weylCLM (fun q : E d × E d => φ q.1 * ψ q.2)
        (φ.integrable.mul_prod ψ.integrable) (u.toLp 2))) := by
  let u2 : L2 d := u.toLp 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / (‖u2‖ + 1))
  refine ⟨N, fun n hn => ?_⟩
  let Kn : E d × E d → ℂ := fun p => ∑ i : Fin (m n), a n i p.1 * b n i p.2
  have hKn := memLp_sum_prod (m n) (a n) (b n) (ha n) (hb n)
  have h_kern := weylCLM_elem_approx_bound φ ψ (m n) (a n) (b n) (ha n) (hb n) u
  have hnorm_n : ‖((elemKernel_memLp φ ψ).sub hKn).toLp (elemKernel φ ψ - Kn)‖ ≤
      1 / ((n : ℝ) + 1) :=
    elemKernel_approx_seq_norm (elemKernel_memLp φ ψ) hKn (by positivity) (hK_err n)
  have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  calc dist (sumRankOp (m n) (a n) (b n) (ha n) (hb n) u2)
        (weylCLM (fun q : E d × E d => φ q.1 * ψ q.2)
          (φ.integrable.mul_prod ψ.integrable) u2)
      = ‖sumRankOp (m n) (a n) (b n) (ha n) (hb n) u2 -
          weylCLM (fun q : E d × E d => φ q.1 * ψ q.2)
            (φ.integrable.mul_prod ψ.integrable) u2‖ := dist_eq_norm _ _
    _ ≤ ‖((elemKernel_memLp φ ψ).sub hKn).toLp (elemKernel φ ψ - Kn)‖ * ‖u2‖ := h_kern
    _ ≤ (1 / ((n : ℝ) + 1)) * ‖u2‖ := mul_le_mul_of_nonneg_right hnorm_n (norm_nonneg _)
    _ ≤ (1 / ((N : ℝ) + 1)) * ‖u2‖ := mul_le_mul_of_nonneg_right hn_le (norm_nonneg _)
    _ < ε := by
        by_cases hu0 : ‖u2‖ = 0
        · rw [hu0, mul_zero]; exact hε
        · have hpos : 0 < ‖u2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
          calc (1 / ((N : ℝ) + 1)) * ‖u2‖
              < (ε / (‖u2‖ + 1)) * ‖u2‖ := mul_lt_mul_of_pos_right hN hpos
            _ ≤ ε := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                nlinarith [norm_nonneg u2]

private lemma weylCLM_tensor_schwartz_compact {d : ℕ} (φ ψ : SchwartzMap (E d) ℂ) :
    IsCompactOperator (weylCLM (fun q : E d × E d => φ q.1 * ψ q.2)
      (φ.integrable.mul_prod ψ.integrable)) := by
  let s : E d × E d → ℂ := fun q => φ q.1 * ψ q.2
  have hs : Integrable s := φ.integrable.mul_prod ψ.integrable
  have happrox : ∀ n : ℕ, ∃ (m : ℕ) (a b : Fin m → E d → ℂ)
      (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume),
      eLpNorm (fun p : E d × E d => elemKernel φ ψ p - ∑ i, a i p.1 * b i p.2) 2 volume ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    rcases memLp_prod_approx_sum_mul 2 (by norm_num) (by norm_num) (elemKernel φ ψ)
        (elemKernel_memLp φ ψ) (by positivity : 0 < 1 / ((n : ℝ) + 1)) with ⟨m, a, b, hab, herr⟩
    exact ⟨m, a, b, fun i => (hab i).1, fun i => (hab i).2, herr⟩
  choose m a b ha hb hK_err using happrox
  let Tseq : ℕ → L2 d →L[ℂ] L2 d := fun n => sumRankOp (m n) (a n) (b n) (ha n) (hb n)
  have hT_cauchy : CauchySeq Tseq :=
    elemKernel_approx_cauchy (elemKernel φ ψ) (elemKernel_memLp φ ψ) m a b ha hb hK_err
  obtain ⟨Tlim, hT_lim⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  have hTlim_cpt : IsCompactOperator Tlim :=
    isCompactOperator_of_tendsto hT_lim (Eventually.of_forall fun n =>
      sumRankOp_compact (m n) (a n) (b n) (ha n) (hb n))
  have hT_eq : weylCLM s hs = Tlim := by
    refine weylCLM_congr_fun s hs Tlim fun u => ?_
    have hu_lim : Tendsto (fun n => Tseq n (u.toLp 2)) atTop (nhds (Tlim (u.toLp 2))) := by
      have hcont : Continuous (fun T : L2 d →L[ℂ] L2 d => T (u.toLp 2)) :=
        continuous_id.clm_apply continuous_const
      exact (hcont.tendsto Tlim).comp hT_lim
    exact tendsto_nhds_unique (weylCLM_elem_tendsto_schwartz φ ψ m a b ha hb hK_err u) hu_lim
  rw [hT_eq]
  exact hTlim_cpt

/-! ### Part 4: Approximation in `L¹` and compactness of `weylCLM s` -/

private lemma L1_integral_norm_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) :
    ‖(memLp_one_iff_integrable.mpr hf).toLp f‖ = ∫ x : α, ‖f x‖ ∂μ := by
  rw [Lp.norm_toLp, (memLp_one_iff_integrable.mpr hf).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  norm_num

private lemma approx_L1_by_schwartz {d : ℕ} {f : E d → ℂ} (hf : Integrable f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : SchwartzMap (E d) ℂ, (∫ x : E d, ‖f x - φ x‖) < δ := by
  have hdense1 : DenseRange (SchwartzMap.toLpCLM ℂ (E := E d) ℂ 1 volume) :=
    SchwartzMap.denseRange_toLpCLM (E := E d) (F := ℂ) ENNReal.one_ne_top
  have hmem : (memLp_one_iff_integrable.mpr hf).toLp f ∈
      closure (Set.range (SchwartzMap.toLpCLM ℂ (E := E d) ℂ 1 volume)) := by
    rw [hdense1.closure_eq]; trivial
  rcases Metric.mem_closure_iff.mp hmem δ hδ with ⟨_, ⟨φ, rfl⟩, hdist⟩
  refine ⟨φ, ?_⟩
  have hsub : (memLp_one_iff_integrable.mpr hf).toLp f -
      (SchwartzMap.toLpCLM ℂ (E := E d) ℂ 1 volume) φ =
      (memLp_one_iff_integrable.mpr (hf.sub φ.integrable)).toLp (f - (φ : E d → ℂ)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((memLp_one_iff_integrable.mpr hf).toLp f)
        ((SchwartzMap.toLpCLM ℂ (E := E d) ℂ 1 volume) φ),
      (memLp_one_iff_integrable.mpr hf).coeFn_toLp,
      SchwartzMap.coeFn_toLp (E := E d) (F := ℂ) φ 1 volume,
      (memLp_one_iff_integrable.mpr (hf.sub φ.integrable)).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h4, Pi.sub_apply, SchwartzMap.toLpCLM_apply, h3]
  rw [dist_eq_norm, hsub, L1_integral_norm_eq (hf.sub φ.integrable)] at hdist
  simpa using hdist

private lemma weylCLM_zero (d : ℕ) :
    weylCLM (0 : (E d × E d) → ℂ) (integrable_zero _ _ _) = 0 := by
  rw [← norm_le_zero_iff]
  simpa using opNorm_weylCLM_le (0 : (E d × E d) → ℂ) (integrable_zero _ _ _)

private lemma weylCLM_finset_sum {d : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → (E d × E d) → ℂ) (hf : ∀ i, Integrable (f i)) :
    weylCLM (fun p => ∑ i ∈ S, f i p) (integrable_finsetSum S fun i _ => hf i) =
      ∑ i ∈ S, weylCLM (f i) (hf i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact weylCLM_zero d
  | @insert a s has ih =>
    have hsum_int : Integrable (fun p => ∑ i ∈ s, f i p) :=
      integrable_finsetSum s fun i _ => hf i
    have heq_f : (fun p => ∑ i ∈ insert a s, f i p) = f a + fun p => ∑ i ∈ s, f i p := by
      ext p; simp [Finset.sum_insert has]
    have hcongr : weylCLM (fun p => ∑ i ∈ insert a s, f i p)
        (integrable_finsetSum (insert a s) fun i _ => hf i) =
        weylCLM (f a + fun p => ∑ i ∈ s, f i p) ((hf a).add hsum_int) := by
      refine weylCLM_congr_fun _ _ _ fun u => ?_
      rw [weylCLM_schwartz, weylCLM_schwartz]
      apply Lp.ext
      filter_upwards [(weylOp_memLp (integrable_finsetSum (insert a s) fun i _ => hf i) u).coeFn_toLp,
        (weylOp_memLp ((hf a).add hsum_int) u).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      unfold OMA.S_mo_198290.weylOp
      congr 1; congr 1 with ξ; congr 1 with x'
      rw [heq_f]
    rw [hcongr, weylCLM_add (f a) (fun p => ∑ i ∈ s, f i p) (hf a) hsum_int,
      Finset.sum_insert has, ih]

private lemma weylCLM_compact {d : ℕ} (s : (E d × E d) → ℂ) (hs : Integrable s) :
    IsCompactOperator (weylCLM s hs) := by
  have happrox : ∀ n : ℕ, ∃ (m : ℕ) (φ ψ : Fin m → SchwartzMap (E d) ℂ),
      (∫ p : E d × E d, ‖s p - ∑ i : Fin m, φ i p.1 * ψ i p.2‖) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    let δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    rcases memLp_prod_approx_sum_mul 1 le_rfl ENNReal.one_ne_top s (memLp_one_iff_integrable.mpr hs)
        hδ with ⟨m, a, b, hab, herr⟩
    have ha_int : ∀ i : Fin m, Integrable (a i) := fun i =>
      memLp_one_iff_integrable.mp (hab i).1
    have hb_int : ∀ i : Fin m, Integrable (b i) := fun i =>
      memLp_one_iff_integrable.mp (hab i).2
    have herr_int : (∫ p : E d × E d, ‖s p - ∑ i : Fin m, a i p.1 * b i p.2‖) ≤ δ := by
      have hsub_int : Integrable (fun p : E d × E d => s p - ∑ i : Fin m, a i p.1 * b i p.2) :=
        hs.sub (integrable_finsetSum _ fun i _ => (ha_int i).mul_prod (hb_int i))
      rw [← L1_integral_norm_eq (f := fun p : E d × E d => s p - ∑ i : Fin m, a i p.1 * b i p.2)
          hsub_int, Lp.norm_toLp]
      calc (eLpNorm (fun p : E d × E d => s p - ∑ i, a i p.1 * b i p.2) 1 volume).toReal
          ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
        _ = δ := ENNReal.toReal_ofReal hδ.le
    have h_each : ∀ i : Fin m, ∃ φi ψi : SchwartzMap (E d) ℂ,
        (∫ p : E d × E d, ‖a i p.1 * b i p.2 - φi p.1 * ψi p.2‖) ≤
          1 / (2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
      intro i
      let η : ℝ := 1 / (2 * ((m : ℝ) + 1) * ((n : ℝ) + 1))
      have hη : 0 < η := by positivity
      let Bb : ℝ := ∫ y : E d, ‖b i y‖
      have hBb0 : 0 ≤ Bb := integral_nonneg fun _ => norm_nonneg _
      let δa : ℝ := (η / 2) / (Bb + 1)
      have hδa : 0 < δa := div_pos (half_pos hη) (by linarith)
      obtain ⟨φi, hφi⟩ := approx_L1_by_schwartz (ha_int i) hδa
      let Bφ : ℝ := ∫ x : E d, ‖φi x‖
      have hBφ0 : 0 ≤ Bφ := integral_nonneg fun _ => norm_nonneg _
      let δb : ℝ := (η / 2) / (Bφ + 1)
      have hδb : 0 < δb := div_pos (half_pos hη) (by linarith)
      obtain ⟨ψi, hψi⟩ := approx_L1_by_schwartz (hb_int i) hδb
      refine ⟨φi, ψi, ?_⟩
      have hdiff_int : Integrable (fun p : E d × E d => a i p.1 * b i p.2 - φi p.1 * ψi p.2) :=
        ((ha_int i).mul_prod (hb_int i)).sub (φi.integrable.mul_prod ψi.integrable)
      have h1_int : Integrable (fun p : E d × E d => ‖a i p.1 - φi p.1‖ * ‖b i p.2‖) :=
        ((ha_int i).sub φi.integrable).norm.mul_prod (hb_int i).norm
      have h2_int : Integrable (fun p : E d × E d => ‖φi p.1‖ * ‖b i p.2 - ψi p.2‖) :=
        φi.integrable.norm.mul_prod ((hb_int i).sub ψi.integrable).norm
      calc (∫ p : E d × E d, ‖a i p.1 * b i p.2 - φi p.1 * ψi p.2‖)
          ≤ ∫ p : E d × E d,
              (‖a i p.1 - φi p.1‖ * ‖b i p.2‖ + ‖φi p.1‖ * ‖b i p.2 - ψi p.2‖) := by
            refine integral_mono hdiff_int.norm (h1_int.add h2_int) fun p => ?_
            calc ‖a i p.1 * b i p.2 - φi p.1 * ψi p.2‖
                = ‖(a i p.1 - φi p.1) * b i p.2 + φi p.1 * (b i p.2 - ψi p.2)‖ := by
                  congr 1; ring
              _ ≤ ‖(a i p.1 - φi p.1) * b i p.2‖ + ‖φi p.1 * (b i p.2 - ψi p.2)‖ :=
                  norm_add_le _ _
              _ = ‖a i p.1 - φi p.1‖ * ‖b i p.2‖ + ‖φi p.1‖ * ‖b i p.2 - ψi p.2‖ := by
                  rw [norm_mul, norm_mul]
        _ = (∫ p : E d × E d, ‖a i p.1 - φi p.1‖ * ‖b i p.2‖) +
              (∫ p : E d × E d, ‖φi p.1‖ * ‖b i p.2 - ψi p.2‖) :=
            integral_add h1_int h2_int
        _ = (∫ x : E d, ‖a i x - φi x‖) * Bb + Bφ * (∫ y : E d, ‖b i y - ψi y‖) := by
            rw [Measure.volume_eq_prod,
              integral_prod_mul (f := fun x => ‖a i x - φi x‖) (g := fun y => ‖b i y‖),
              integral_prod_mul (f := fun x => ‖φi x‖) (g := fun y => ‖b i y - ψi y‖)]
        _ ≤ δa * Bb + Bφ * δb := add_le_add
            (mul_le_mul_of_nonneg_right hφi.le hBb0)
            (mul_le_mul_of_nonneg_left hψi.le hBφ0)
        _ ≤ η / 2 + η / 2 := by
            refine add_le_add ?_ ?_
            · dsimp [δa]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
            · dsimp [δb]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
        _ = η := add_halves η
    choose φ ψ h_each_le using h_each
    refine ⟨m, φ, ψ, ?_⟩
    have hsum_int : Integrable (fun p : E d × E d =>
        (∑ i : Fin m, a i p.1 * b i p.2) - ∑ i : Fin m, φ i p.1 * ψ i p.2) :=
      (integrable_finsetSum _ fun i _ => (ha_int i).mul_prod (hb_int i)).sub
        (integrable_finsetSum _ fun i _ => (φ i).integrable.mul_prod (ψ i).integrable)
    have hsub1 : Integrable (fun p : E d × E d => s p - ∑ i : Fin m, a i p.1 * b i p.2) :=
      hs.sub (integrable_finsetSum _ fun i _ => (ha_int i).mul_prod (hb_int i))
    have hsub_tot : Integrable (fun p : E d × E d => s p - ∑ i : Fin m, φ i p.1 * ψ i p.2) :=
      hs.sub (integrable_finsetSum _ fun i _ => (φ i).integrable.mul_prod (ψ i).integrable)
    have h_tri : (∫ p : E d × E d, ‖s p - ∑ i : Fin m, φ i p.1 * ψ i p.2‖) ≤
        (∫ p : E d × E d, ‖s p - ∑ i : Fin m, a i p.1 * b i p.2‖) +
        (∫ p : E d × E d, ‖(∑ i : Fin m, a i p.1 * b i p.2) -
          ∑ i : Fin m, φ i p.1 * ψ i p.2‖) := by
      rw [← integral_add hsub1.norm hsum_int.norm]
      refine integral_mono hsub_tot.norm (hsub1.norm.add hsum_int.norm) fun p => ?_
      calc ‖s p - ∑ i, φ i p.1 * ψ i p.2‖
          = ‖(s p - ∑ i, a i p.1 * b i p.2) +
              ((∑ i, a i p.1 * b i p.2) - ∑ i, φ i p.1 * ψ i p.2)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have h_sum_each :
        (∫ p : E d × E d, ‖(∑ i : Fin m, a i p.1 * b i p.2) -
          ∑ i : Fin m, φ i p.1 * ψ i p.2‖) ≤
        ∑ i : Fin m, ∫ p : E d × E d, ‖a i p.1 * b i p.2 - φ i p.1 * ψ i p.2‖ := by
      have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          Integrable (fun p : E d × E d => ‖a i p.1 * b i p.2 - φ i p.1 * ψ i p.2‖) := fun i _ =>
        (((ha_int i).mul_prod (hb_int i)).sub ((φ i).integrable.mul_prod (ψ i).integrable)).norm
      rw [← integral_finsetSum _ hint_i]
      refine integral_mono hsum_int.norm (integrable_finsetSum _ hint_i) fun p => ?_
      calc ‖(∑ i, a i p.1 * b i p.2) - ∑ i, φ i p.1 * ψ i p.2‖
          = ‖∑ i : Fin m, (a i p.1 * b i p.2 - φ i p.1 * ψ i p.2)‖ := by
            rw [Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin m, ‖a i p.1 * b i p.2 - φ i p.1 * ψ i p.2‖ := norm_sum_le _ _
    have hm_bound : (∑ _i : Fin m, 1 / (2 * ((m : ℝ) + 1) * ((n : ℝ) + 1))) ≤
        1 / (2 * ((n : ℝ) + 1)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      calc (m : ℝ) * (1 / (2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)))
          ≤ ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1) * ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp
    have h_two : δ + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      dsimp [δ]
      field_simp
      ring
    calc (∫ p : E d × E d, ‖s p - ∑ i : Fin m, φ i p.1 * ψ i p.2‖)
        ≤ δ + ∑ i : Fin m, (∫ p : E d × E d, ‖a i p.1 * b i p.2 - φ i p.1 * ψ i p.2‖) :=
          h_tri.trans (add_le_add herr_int h_sum_each)
      _ ≤ δ + ∑ _i : Fin m, 1 / (2 * ((m : ℝ) + 1) * ((n : ℝ) + 1)) :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ => h_each_le i)
      _ ≤ δ + 1 / (2 * ((n : ℝ) + 1)) := add_le_add le_rfl hm_bound
      _ = 1 / ((n : ℝ) + 1) := h_two
  choose m φ ψ hs_err using happrox
  let sn : ℕ → (E d × E d) → ℂ := fun n p => ∑ i : Fin (m n), φ n i p.1 * ψ n i p.2
  have hsn_int : ∀ n : ℕ, Integrable (sn n) := fun n =>
    integrable_finsetSum _ fun i _ => (φ n i).integrable.mul_prod (ψ n i).integrable
  let Tseq : ℕ → L2 d →L[ℂ] L2 d := fun n => weylCLM (sn n) (hsn_int n)
  have hT_cpt : ∀ n : ℕ, IsCompactOperator (Tseq n) := by
    intro n
    have h_f : ∀ i : Fin (m n), Integrable (fun p : E d × E d => φ n i p.1 * ψ n i p.2) :=
      fun i => (φ n i).integrable.mul_prod (ψ n i).integrable
    have hsum : Tseq n = ∑ i : Fin (m n),
        weylCLM (fun p => φ n i p.1 * ψ n i p.2) (h_f i) :=
      weylCLM_finset_sum Finset.univ _ h_f
    rw [hsum]
    refine Finset.sum_induction _ (fun (T : L2 d →L[ℂ] L2 d) => IsCompactOperator (⇑T))
      (fun _ _ h₁ h₂ => h₁.add h₂) isCompactOperator_zero fun i _ =>
      weylCLM_tensor_schwartz_compact (φ n i) (ψ n i)
  have hT_tendsto : Tendsto Tseq atTop (nhds (weylCLM s hs)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C := Real.pi ^ (-(d : ℝ))
    have hC_pos : 0 < C := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / C)
    refine ⟨N, fun n hn => ?_⟩
    have hsub_op : Tseq n - weylCLM s hs = -(weylCLM (s - sn n) (hs.sub (hsn_int n))) := by
      rw [weylCLM_sub s (sn n) hs (hsn_int n)]
      abel
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    calc dist (Tseq n) (weylCLM s hs)
        = ‖Tseq n - weylCLM s hs‖ := dist_eq_norm _ _
      _ = ‖weylCLM (s - sn n) (hs.sub (hsn_int n))‖ := by rw [hsub_op, norm_neg]
      _ ≤ C * ∫ p : E d × E d, ‖s p - sn n p‖ := opNorm_weylCLM_le _ _
      _ ≤ C * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hs_err n) hC_pos.le
      _ ≤ C * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hn_le hC_pos.le
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hN hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  exact isCompactOperator_of_tendsto hT_tendsto (Eventually.of_forall hT_cpt)

end OMA.P198290

theorem OMA.solution : type_of% @OMA.S_mo_198290.main := by
  intro d s hs
  refine ⟨OMA.P198290.weylCLM s hs, OMA.P198290.weylCLM_compact s hs, fun u => ?_⟩
  rw [OMA.P198290.weylCLM_schwartz]
  exact (OMA.P198290.weylOp_memLp hs u).coeFn_toLp



import OMAStatements.S_mo_152672

namespace OMA.P_mo_152672

open OMA.S_mo_152672 MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Convolution

private abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

private noncomputable def foldPartial {d : ℕ} (α : Fin d → ℕ) (L : List (Fin d))
    (f : E d → ℝ) : E d → ℝ :=
  L.foldr (fun i g => (partialDeriv i)^[α i] g) f

private lemma contDiff_partialDeriv {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (partialDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_partialDeriv_iter {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d)
    (n : ℕ) : ContDiff ℝ ∞ ((partialDeriv i)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_partialDeriv ih i

private lemma contDiff_foldPartial {d : ℕ} (α : Fin d → ℕ) (L : List (Fin d)) {f : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (foldPartial α L f) := by
  induction L with
  | nil => exact hf
  | cons i L ih => exact contDiff_partialDeriv_iter ih i (α i)

private lemma tsupport_partialDeriv_subset {d : ℕ} (f : E d → ℝ) (i : Fin d) :
    tsupport (partialDeriv i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))

private lemma tsupport_partialDeriv_iter_subset {d : ℕ} (f : E d → ℝ) (i : Fin d) (n : ℕ) :
    tsupport ((partialDeriv i)^[n] f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_partialDeriv_subset _ i).trans ih

private lemma tsupport_foldPartial_subset {d : ℕ} (α : Fin d → ℕ) (L : List (Fin d))
    (f : E d → ℝ) : tsupport (foldPartial α L f) ⊆ tsupport f := by
  induction L with
  | nil => exact Subset.rfl
  | cons i L ih => exact (tsupport_partialDeriv_iter_subset _ i (α i)).trans ih

private lemma tsupport_partialIter_subset {d : ℕ} (α : Fin d → ℕ) (f : E d → ℝ) :
    tsupport (partialIter α f) ⊆ tsupport f :=
  tsupport_foldPartial_subset α (List.finRange d) f

private lemma partialDeriv_convolution_left {d : ℕ} {f g : E d → ℝ}
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (hg : LocallyIntegrable g volume)
    (i : Fin d) :
    partialDeriv i (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      (partialDeriv i f) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x₀
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hflip : f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g =
      g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] f :=
    (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)).symm
  have hfd := hcf.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hg hf1 x₀
  unfold partialDeriv
  rw [hflip, hfd.fderiv,
    convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hg (hcf.fderiv ℝ)
      (hf1.continuous_fderiv one_ne_zero) x₀ (EuclideanSpace.single i (1 : ℝ)),
    convolution_flip]

private lemma partialDeriv_iter_convolution_left {d : ℕ} {f g : E d → ℝ}
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (hg : LocallyIntegrable g volume)
    (i : Fin d) (n : ℕ) :
    (partialDeriv i)^[n] (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      ((partialDeriv i)^[n] f) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact partialDeriv_convolution_left
      (hcf.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialDeriv_iter_subset f i n))
      (contDiff_partialDeriv_iter hf i n) hg i

private lemma partialIter_convolution_left {d : ℕ} {f g : E d → ℝ}
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (hg : LocallyIntegrable g volume)
    (α : Fin d → ℕ) :
    partialIter α (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      (partialIter α f) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  change foldPartial α (List.finRange d) _ = foldPartial α (List.finRange d) f ⋆[_ , volume] g
  suffices ∀ L : List (Fin d),
      foldPartial α L (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
        (foldPartial α L f) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g from
    this (List.finRange d)
  intro L
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [foldPartial, List.foldr_cons] at ih ⊢
    rw [ih]
    exact partialDeriv_iter_convolution_left
      (hcf.of_isClosed_subset (isClosed_tsupport _) (tsupport_foldPartial_subset α L f))
      (contDiff_foldPartial α L hf) hg i (α i)

private lemma partialDeriv_const_mul {d : ℕ} (c : ℝ) {f : E d → ℝ}
    (hf : Differentiable ℝ f) (i : Fin d) :
    partialDeriv i (fun x => c * f x) = fun x => c * partialDeriv i f x := by
  funext x
  unfold partialDeriv
  rw [fderiv_const_mul (hf x), smul_apply, smul_eq_mul]

private lemma partialDeriv_sub_left {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (y : E d)
    (i : Fin d) :
    partialDeriv i (fun x => f (y - x)) = fun x => (-1 : ℝ) * partialDeriv i f (y - x) := by
  funext x
  have h1 : HasFDerivAt (fun t : E d => y - t) (0 - ContinuousLinearMap.id ℝ (E d)) x :=
    (hasFDerivAt_const y x).sub (hasFDerivAt_id x)
  rw [zero_sub] at h1
  have h2 : HasFDerivAt f (fderiv ℝ f (y - x)) (y - x) :=
    (hf.differentiable (by simp) (y - x)).hasFDerivAt
  have hcomp : HasFDerivAt (fun t : E d => f (y - t))
      ((fderiv ℝ f (y - x)).comp (-ContinuousLinearMap.id ℝ (E d))) x :=
    h2.comp x h1
  unfold partialDeriv
  rw [hcomp.fderiv]
  simp

private lemma partialDeriv_iter_sub_left {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (y : E d)
    (i : Fin d) (n : ℕ) :
    (partialDeriv i)^[n] (fun x => f (y - x)) =
      fun x => (-1 : ℝ) ^ n * ((partialDeriv i)^[n] f) (y - x) := by
  induction n with
  | zero =>
    funext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hfn : ContDiff ℝ ∞ ((partialDeriv i)^[n] f) := contDiff_partialDeriv_iter hf i n
    have hdiff : Differentiable ℝ (fun x => ((partialDeriv i)^[n] f) (y - x)) :=
      (hfn.comp (contDiff_const.sub contDiff_id)).differentiable (by simp)
    rw [partialDeriv_const_mul ((-1 : ℝ) ^ n) hdiff i, partialDeriv_sub_left hfn y i]
    funext x
    rw [pow_succ]
    ring

private lemma partialIter_sub_left {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (y : E d)
    (α : Fin d → ℕ) :
    partialIter α (fun x => f (y - x)) =
      fun x => (-1 : ℝ) ^ (∑ i : Fin d, α i) * (partialIter α f) (y - x) := by
  have hfold : ∀ L : List (Fin d),
      foldPartial α L (fun x => f (y - x)) =
        fun x => (-1 : ℝ) ^ ((L.map α).sum) * (foldPartial α L f) (y - x) := by
    intro L
    induction L with
    | nil =>
      funext x; simp [foldPartial]
    | cons i L ih =>
      have hcons : ∀ g : E d → ℝ,
          foldPartial α (i :: L) g = (partialDeriv i)^[α i] (foldPartial α L g) := fun _ => rfl
      rw [hcons, hcons, ih, List.map_cons, List.sum_cons]
      have hfl : ContDiff ℝ ∞ (foldPartial α L f) := contDiff_foldPartial α L hf
      have hiter_mul : ∀ m (c : ℝ) (g : E d → ℝ), ContDiff ℝ ∞ g →
          (partialDeriv i)^[m] (fun x => c * g x) = fun x => c * (partialDeriv i)^[m] g x := by
        intro m c g hg
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
          exact partialDeriv_const_mul c
            ((contDiff_partialDeriv_iter hg i m).differentiable (by simp)) i
      have hcomp_cd : ContDiff ℝ ∞ (fun x => (foldPartial α L f) (y - x)) :=
        hfl.comp (contDiff_const.sub contDiff_id)
      rw [hiter_mul (α i) ((-1 : ℝ) ^ (L.map α).sum) _ hcomp_cd,
        partialDeriv_iter_sub_left hfl y i (α i)]
      funext x
      rw [pow_add]
      ring
  have hsum : ((List.finRange d).map α).sum = ∑ i : Fin d, α i :=
    (Fin.sum_univ_def α).symm
  simpa [partialIter, foldPartial, hsum] using hfold (List.finRange d)

private noncomputable def mkBump {d : ℕ} {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : E d) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

private lemma lintegral_enorm_normed {d : ℕ} (φ : ContDiffBump (0 : E d)) :
    ∫⁻ x, ‖φ.normed volume x‖ₑ = 1 := by
  have heq : (fun x => ‖φ.normed volume x‖ₑ) = fun x => ENNReal.ofReal (φ.normed volume x) := by
    funext x
    rw [Real.enorm_eq_ofReal (φ.nonneg_normed x)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

private lemma eLpNorm_normed_convolution_le {d : ℕ} (φ : ContDiffBump (0 : E d))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) {h : E d → ℝ} (hh : MemLp h p volume) :
    eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) p volume ≤
      eLpNorm h p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpR_ge : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp1
  let h0 : E d → ℝ := hh.aestronglyMeasurable.mk h
  have hh0_ae : h =ᵐ[volume] h0 := hh.aestronglyMeasurable.ae_eq_mk
  have hh0_meas : Measurable h0 := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hconv_eq : ∀ x : E d,
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x =
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x := by
    intro x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hshift : (fun y => h (x - y)) =ᵐ[volume] fun y => h0 (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hh0_ae
    filter_upwards [hshift] with y hy
    rw [hy]
  rw [eLpNorm_congr_ae (Eventually.of_forall hconv_eq), eLpNorm_congr_ae hh0_ae]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hφ_meas : Measurable (φ.normed volume) := φ.continuous_normed.measurable
  have hφ_lint : ∫⁻ y, ‖φ.normed volume y‖ₑ = 1 := lintegral_enorm_normed φ
  have hpt : ∀ x : E d,
      ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal ≤
        ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
    intro x
    have h1 : ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ≤
        ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine lintegral_congr fun y => ?_
      rw [enorm_mul]
    calc ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal
        ≤ (∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ) ^ p.toReal := by gcongr
      _ ≤ ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
          rcases eq_or_lt_of_le hpR_ge with hp_eq | hp_gt
          · simp [← hp_eq]
          · have hconj : p.toReal.HolderConjugate p.toReal.conjExponent :=
              Real.HolderConjugate.conjExponent hp_gt
            set q := p.toReal.conjExponent
            have hq_pos : 0 < q := hconj.symm.pos
            have hinv_add : 1 / p.toReal + 1 / q = 1 := by
              simpa [one_div] using hconj.inv_add_inv_eq_one
            have hsplit : ∀ y,
                ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ =
                  (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) *
                    (‖φ.normed volume y‖ₑ ^ (1 / q)) := by
              intro y
              rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / p.toReal) (1 / q)
                (by positivity) (by positivity), hinv_add, ENNReal.rpow_one]
            simp_rw [hsplit]
            have hf_meas : AEMeasurable
                (fun y => ‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) volume :=
              ((hφ_meas.enorm.pow_const _).mul
                ((hh0_meas.comp (measurable_const.sub measurable_id)).enorm)).aemeasurable
            have hg_meas : AEMeasurable (fun y => ‖φ.normed volume y‖ₑ ^ (1 / q)) volume :=
              (hφ_meas.enorm.pow_const _).aemeasurable
            have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf_meas hg_meas
            have hq_term : (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
              have hpow : ∀ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q = ‖φ.normed volume y‖ₑ := by
                intro y
                rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]
              simp_rw [hpow]
              rw [hφ_lint, ENNReal.one_rpow]
            have hp_term : ∀ y,
                (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) ^ p.toReal =
                  ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
              intro y
              rw [ENNReal.mul_rpow_of_nonneg _ _ hpR_pos.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel (ne_of_gt hpR_pos), ENNReal.rpow_one]
            simp_rw [hp_term] at hhol
            rw [hq_term, mul_one] at hhol
            calc (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) *
                    ‖φ.normed volume y‖ₑ ^ (1 / q)) ^ p.toReal
                ≤ ((∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal) ^
                    (1 / p.toReal)) ^ p.toReal :=
                  ENNReal.rpow_le_rpow hhol hpR_pos.le
              _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
                  rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hpR_pos), ENNReal.rpow_one]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x y : E d => ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal)
      (volume.prod volume) := by
    refine Measurable.aemeasurable ?_
    exact (hφ_meas.comp measurable_snd).enorm.mul
      (((hh0_meas.comp (measurable_fst.sub measurable_snd)).enorm).pow_const _)
  calc ∫⁻ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal :=
        lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal :=
        lintegral_lintegral_swap hmeas_prod
    _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ∫⁻ x, ‖h0 (x - y)‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => lintegral_const_mul _ ?_
        exact ((hh0_meas.comp (measurable_id.sub measurable_const)).enorm).pow_const _
    _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => ?_
        congr 1
        exact lintegral_sub_right_eq_self (fun x => ‖h0 x‖ₑ ^ p.toReal) y
    _ = (∫⁻ y, ‖φ.normed volume y‖ₑ) * ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal :=
        lintegral_mul_const _ hφ_meas.enorm
    _ = ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal := by rw [hφ_lint, one_mul]

private lemma exists_delta_eLpNorm_convolution_sub_lt {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) {f : E d → ℝ} (hf : MemLp f p volume)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {r : ℝ} (hr : 0 < r), r ≤ δ →
      eLpNorm ((mkBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f) p volume <
        ε := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let ε' : ℝ≥0∞ := min (ε / 4) 1
  have hε'_pos : 0 < ε' := by
    refine lt_min ?_ one_pos
    exact ENNReal.div_pos hε.ne' (by norm_num)
  have hε'_lt : ε' + ε' + ε' < ε := by
    by_cases htop : ε = ⊤
    · subst htop
      have hle : ε' ≤ 1 := min_le_right _ _
      calc ε' + ε' + ε' ≤ 1 + 1 + 1 := add_le_add (add_le_add hle hle) hle
        _ < ⊤ := by norm_num
    · have hle : ε' ≤ ε / 4 := min_le_left _ _
      have h3 : ε' + ε' + ε' ≤ 3 * (ε / 4) := by
        calc ε' + ε' + ε' ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add hle hle) hle
          _ = 3 * (ε / 4) := by ring
      refine lt_of_le_of_lt h3 ?_
      rw [← ENNReal.ofReal_toReal htop]
      have hposR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      have h4 : ENNReal.ofReal ε.toReal / 4 = ENNReal.ofReal (ε.toReal / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]
      rw [h4, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_lt_ofReal_iff hposR |>.mpr (by linarith)
  obtain ⟨g, hg_cs, hg_lp, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hε'_pos.ne'
  obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : E d)
  set R' : ℝ := max R 0 + 1
  have hR_le : R ≤ max R 0 := le_max_left _ _
  have hvol_lt : volume (Metric.closedBall (0 : E d) R') < ⊤ := measure_closedBall_lt_top
  let M : ℝ≥0∞ := volume (Metric.closedBall (0 : E d) R') ^ p.toReal⁻¹
  have hM_ne_top : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_lt.ne
  let η : ℝ := if hM : M = 0 then 1 else ε'.toReal / (M.toReal + 1)
  have hε'_ne_top : ε' ≠ ⊤ := (min_le_right _ _ |>.trans_lt (by norm_num : (1 : ℝ≥0∞) < ⊤)).ne
  have hη_pos : 0 < η := by
    by_cases hM : M = 0
    · simp [η, hM]
    · simp only [η, dif_neg hM]
      have h1 : 0 < ε'.toReal := ENNReal.toReal_pos hε'_pos.ne' hε'_ne_top
      have h2 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      positivity
  have hMη_le : M * ENNReal.ofReal η ≤ ε' := by
    by_cases hM : M = 0
    · simp [hM]
    · simp only [η, dif_neg hM]
      have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM hM_ne_top
      have hε'R : 0 < ε'.toReal := ENNReal.toReal_pos hε'_pos.ne' hε'_ne_top
      calc M * ENNReal.ofReal (ε'.toReal / (M.toReal + 1))
          = ENNReal.ofReal M.toReal * ENNReal.ofReal (ε'.toReal / (M.toReal + 1)) := by
            rw [ENNReal.ofReal_toReal hM_ne_top]
        _ = ENNReal.ofReal (M.toReal * (ε'.toReal / (M.toReal + 1))) :=
            (ENNReal.ofReal_mul hM_pos.le).symm
        _ ≤ ENNReal.ofReal ε'.toReal := ENNReal.ofReal_le_ofReal (by
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith)
        _ = ε' := ENNReal.ofReal_toReal hε'_ne_top
  have huc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun {r} hr hr_le => ?_⟩
  have hr1 : r ≤ 1 := hr_le.trans (min_le_left _ _)
  have hrδ₀ : r ≤ δ₀ := hr_le.trans (min_le_right _ _)
  let φ : ContDiffBump (0 : E d) := mkBump hr
  have hφ_rOut : φ.rOut = r := rfl
  have hfg_conv :
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) -
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g) := by
    funext x
    simp only [Pi.sub_apply, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hint_f : Integrable (fun t => φ.normed volume t * f (x - t)) volume :=
      φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.continuous_normed (hf.locallyIntegrable hp1) x
    have hint_g : Integrable (fun t => φ.normed volume t * g (x - t)) volume :=
      φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.continuous_normed (hg_mem.locallyIntegrable hp1) x
    rw [← integral_sub hint_f hint_g]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    ring
  have hterm1 :
      eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) p volume ≤ ε' :=
    (eLpNorm_normed_convolution_le φ hp1 hp_top (hf.sub hg_mem)).trans hg_lp
  have hterm2 :
      eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) p volume ≤ ε' := by
    have hpt_bound : ∀ x : E d,
        ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) x‖ ≤ η := by
      intro x
      change dist ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) (g x) ≤ η
      refine φ.dist_normed_convolution_le hg_cont.aestronglyMeasurable fun y hy => ?_
      rw [hφ_rOut, Metric.mem_ball] at hy
      exact (hδ₀_prop (lt_of_lt_of_le hy hrδ₀)).le
    have hsupp : ∀ x : E d, x ∉ Metric.closedBall (0 : E d) R' →
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) x = 0 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hgx : g x = 0 := by
        by_contra hne
        have hmem : x ∈ Metric.closedBall (0 : E d) R := hR (subset_tsupport g hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith
      have hconvx : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
        rw [φ.normed_convolution_eq_right (x₀ := x) (g := g)]
        · exact hgx
        · intro y hy
          rw [hφ_rOut, Metric.mem_ball, dist_eq_norm] at hy
          have hgy : g y = 0 := by
            by_contra hne
            have hmem : y ∈ Metric.closedBall (0 : E d) R := hR (subset_tsupport g hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
              have hsub := norm_sub_le y (y - x)
              rwa [sub_sub_cancel] at hsub
            linarith
          rw [hgy, hgx]
      simp [hconvx, hgx]
    have hind : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) =
        (Metric.closedBall (0 : E d) R').indicator
          (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) := by
      funext x
      by_cases hx : x ∈ Metric.closedBall (0 : E d) R'
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hsupp x hx]
    rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall]
    have hbound := eLpNorm_le_of_ae_bound (p := p)
      (μ := volume.restrict (Metric.closedBall (0 : E d) R'))
      (Eventually.of_forall hpt_bound)
    rw [Measure.restrict_apply_univ] at hbound
    exact hbound.trans hMη_le
  have hterm3 : eLpNorm (g - f) p volume ≤ ε' := by
    rw [eLpNorm_sub_comm]
    exact hg_lp
  have hdecomp :
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f =
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g) +
          (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g)) + (g - f) := by
    rw [← hfg_conv]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hm1 : AEStronglyMeasurable
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) volume :=
    ((φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.contDiff_normed (n := 0)) ((hf.sub hg_mem).locallyIntegrable hp1)).continuous).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) volume :=
    (((φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.contDiff_normed (n := 0)) (hg_mem.locallyIntegrable hp1)).continuous).sub hg_cont).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (g - f) volume :=
    hg_mem.aestronglyMeasurable.sub hf.aestronglyMeasurable
  rw [hdecomp]
  calc eLpNorm
        ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g) +
          (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g)) + (g - f)) p volume
      ≤ eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g) +
          (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g)) p volume +
        eLpNorm (g - f) p volume :=
          eLpNorm_add_le (hm1.add hm2) hm3 hp1
    _ ≤ (eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) p volume +
          eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) p volume) +
        eLpNorm (g - f) p volume :=
          add_le_add (eLpNorm_add_le hm1 hm2 hp1) le_rfl
    _ ≤ ε' + ε' + ε' := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ < ε := hε'_lt

private lemma partialIter_mollify_eq {d k : ℕ} {Ω K₀ K₁ : Set (E d)} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {u : E d → ℝ} {D : (Fin d → ℕ) → E d → ℝ}
    (hW : InWkpLoc Ω k p u D)
    (hK₁_comp : IsCompact K₁) (hK₁_sub : K₁ ⊆ Ω)
    {r : ℝ} (hr : 0 < r) (hball : ∀ y ∈ K₀, Metric.closedBall y r ⊆ K₁)
    {α : Fin d → ℕ} (hα : ∑ i : Fin d, α i ≤ k) {y : E d} (hy : y ∈ K₀) :
    partialIter α ((mkBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        K₁.indicator u) y =
      ((mkBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        K₁.indicator (D α)) y := by
  let φ : ContDiffBump (0 : E d) := mkBump hr
  have hD0_mem : MemLp u p (volume.restrict K₁) := by
    have h0 : ∑ i : Fin d, (0 : Fin d → ℕ) i ≤ k := by simp
    have := (hW.2 0 h0).2 K₁ hK₁_comp hK₁_sub
    rwa [hW.1] at this
  have hu_int : Integrable (K₁.indicator u) volume := by
    rw [integrable_indicator_iff hK₁_comp.isClosed.measurableSet]
    have _ : IsFiniteMeasure (volume.restrict K₁) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK₁_comp.measure_lt_top⟩
    exact hD0_mem.integrable hp1
  rw [partialIter_convolution_left φ.hasCompactSupport_normed φ.contDiff_normed
    hu_int.locallyIntegrable α]
  rw [convolution_eq_swap, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  let ψ : E d → ℝ := fun x => φ.normed volume (y - x)
  have hψ_cd : ContDiff ℝ ∞ ψ := φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψ_tsupp : tsupport ψ ⊆ Metric.closedBall y r := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    simp only [Function.mem_support, ψ] at hx
    have hmem : y - x ∈ Function.support (φ.normed volume) := hx
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hmem.le
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r)
      ((subset_tsupport ψ).trans hψ_tsupp)
  have hψ_sub_K₁ : tsupport ψ ⊆ K₁ := hψ_tsupp.trans (hball y hy)
  have hψ_sub_Ω : tsupport ψ ⊆ Ω := hψ_sub_K₁.trans hK₁_sub
  have hpar_sub : ∀ x : E d, partialIter α ψ x =
      (-1 : ℝ) ^ (∑ i : Fin d, α i) * partialIter α (φ.normed volume) (y - x) :=
    fun x => congrFun (partialIter_sub_left φ.contDiff_normed y α) x
  have hsign : (-1 : ℝ) ^ (∑ i : Fin d, α i) * (-1 : ℝ) ^ (∑ i : Fin d, α i) = 1 := by
    rw [← mul_pow]; norm_num
  have hlhs :
      ∫ x, partialIter α (φ.normed volume) (y - x) * K₁.indicator u x =
        (-1 : ℝ) ^ (∑ i : Fin d, α i) * ∫ x, u x * partialIter α ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ K₁
    · rw [Set.indicator_of_mem hx, hpar_sub x]
      calc partialIter α (φ.normed volume) (y - x) * u x
          = 1 * (partialIter α (φ.normed volume) (y - x) * u x) := (one_mul _).symm
        _ = ((-1 : ℝ) ^ (∑ i : Fin d, α i) * (-1 : ℝ) ^ (∑ i : Fin d, α i)) *
              (partialIter α (φ.normed volume) (y - x) * u x) := by rw [hsign]
        _ = (-1 : ℝ) ^ (∑ i : Fin d, α i) *
              (u x * ((-1 : ℝ) ^ (∑ i : Fin d, α i) *
                partialIter α (φ.normed volume) (y - x))) := by ring
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have h0 : partialIter α ψ x = 0 := by
        by_contra hne
        exact hx (hψ_sub_K₁ (tsupport_partialIter_subset α ψ (subset_tsupport _ hne)))
      simp [h0]
  have hrhs :
      ∫ x, D α x * ψ x = ∫ x, φ.normed volume (y - x) * K₁.indicator (D α) x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ K₁
    · rw [Set.indicator_of_mem hx, mul_comm]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have h0 : ψ x = 0 := by
        by_contra hne
        exact hx (hψ_sub_K₁ (subset_tsupport ψ hne))
      simp [h0]
  rw [hlhs, ← (hW.2 α hα).1 ψ hψ_cd hψ_cs hψ_sub_Ω, hrhs]

private lemma main_aux :
    ∀ (d k : ℕ) (Ω : Set (E d)) (p : ℝ≥0∞),
      IsOpen Ω → 1 ≤ p → p ≠ ⊤ →
      ∀ (u : E d → ℝ) (D : (Fin d → ℕ) → E d → ℝ),
        InWkpLoc Ω k p u D →
        ∃ u_seq : ℕ → E d → ℝ,
          (∀ n, ContDiff ℝ ∞ (u_seq n)) ∧
          ∀ V : Set (E d), IsCompact V → V ⊆ Ω →
            ∀ α : Fin d → ℕ, ∑ i : Fin d, α i ≤ k →
              Filter.Tendsto
                (fun n => eLpNorm (fun x => partialIter α (u_seq n) x - D α x) p
                  (volume.restrict V))
                Filter.atTop (nhds 0) := by
  intro d k Ω p hΩ hp1 hp_top u D hW
  have _ : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let exh : CompactExhaustion Ω := CompactExhaustion.choice Ω
  let K : ℕ → Set (E d) := fun n => ((↑) : Ω → E d) '' exh n
  have hK_comp : ∀ n, IsCompact (K n) := fun n => (exh.isCompact n).image continuous_subtype_val
  have hK_sub : ∀ n, K n ⊆ Ω := fun n => Subtype.coe_image_subset Ω (exh n)
  have hK_mono : ∀ {m n}, m ≤ n → K m ⊆ K n :=
    fun h => Set.image_mono (exh.subset h)
  have hK_int : ∀ n, K n ⊆ interior (K (n + 1)) := by
    intro n
    have hopen : IsOpen (((↑) : Ω → E d) '' interior (exh (n + 1))) :=
      hΩ.isOpenMap_subtype_val _ isOpen_interior
    have hsub : ((↑) : Ω → E d) '' interior (exh (n + 1)) ⊆ K (n + 1) :=
      Set.image_mono interior_subset
    exact (Set.image_mono (exh.subset_interior_succ n)).trans (interior_maximal hsub hopen)
  let I_k : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter fun α => ∑ i : Fin d, α i ≤ k
  have hmem_Ik : ∀ α : Fin d → ℕ, α ∈ I_k ↔ ∑ i : Fin d, α i ≤ k := by
    intro α
    simp only [I_k, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro h i
    have hle : α i ≤ ∑ j : Fin d, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h0_mem : (0 : Fin d → ℕ) ∈ I_k := (hmem_Ik 0).mpr (by simp)
  have hIk_ne : I_k.Nonempty := ⟨0, h0_mem⟩
  have hexists_δ : ∀ n : ℕ, ∃ (δ : ℝ) (hδ : 0 < δ),
      (∀ y ∈ K n, Metric.closedBall y δ ⊆ K (n + 1)) ∧
      ∀ α ∈ I_k,
        eLpNorm ((mkBump hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (K (n + 1)).indicator (D α) - (K (n + 1)).indicator (D α)) p volume <
          ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    obtain ⟨r₀, hr₀, hthick⟩ :=
      (hK_comp n).exists_thickening_subset_open isOpen_interior (hK_int n)
    have hrad : ∀ y ∈ K n, ∀ {r : ℝ}, r ≤ r₀ / 2 → Metric.closedBall y r ⊆ K (n + 1) := by
      intro y hy r hr x hx
      rw [Metric.mem_closedBall] at hx
      have hmem : x ∈ Metric.thickening r₀ (K n) :=
        Metric.mem_thickening_iff.mpr ⟨y, hy, by linarith⟩
      exact interior_subset (hthick hmem)
    have hα_delta : ∀ α : Fin d → ℕ, α ∈ I_k →
        ∃ δ > 0, ∀ {r : ℝ} (hr : 0 < r), r ≤ δ →
          eLpNorm ((mkBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (K (n + 1)).indicator (D α) - (K (n + 1)).indicator (D α)) p volume <
            ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro α hα
      have hmem_res : MemLp (D α) p (volume.restrict (K (n + 1))) :=
        (hW.2 α ((hmem_Ik α).mp hα)).2 (K (n + 1)) (hK_comp (n + 1)) (hK_sub (n + 1))
      have hmem_ind : MemLp ((K (n + 1)).indicator (D α)) p volume :=
        (memLp_indicator_iff_restrict (hK_comp (n + 1)).isClosed.measurableSet).mpr hmem_res
      have hε_pos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.mpr (by simp)
      exact exists_delta_eLpNorm_convolution_sub_lt hp1 hp_top hmem_ind hε_pos
    classical
    let δ_fn : (Fin d → ℕ) → ℝ := fun α => if h : α ∈ I_k then Classical.choose (hα_delta α h) else 1
    have hδ_fn_pos : ∀ α ∈ I_k, 0 < δ_fn α := fun α h => by
      simp only [δ_fn, dif_pos h]
      exact (Classical.choose_spec (hα_delta α h)).1
    let δ : ℝ := min (r₀ / 2) (I_k.inf' hIk_ne δ_fn)
    have hδ_pos : 0 < δ := by
      refine lt_min (half_pos hr₀) ?_
      rw [Finset.lt_inf'_iff]
      exact hδ_fn_pos
    refine ⟨δ, hδ_pos, fun y hy => hrad y hy (min_le_left _ _), fun α hα => ?_⟩
    have hle : δ ≤ δ_fn α := (min_le_right _ _).trans (Finset.inf'_le δ_fn hα)
    have hspec := (Classical.choose_spec (hα_delta α hα)).2 hδ_pos
    simp only [δ_fn, dif_pos hα] at hle
    exact hspec hle
  let δ : ℕ → ℝ := fun n => Classical.choose (hexists_δ n)
  have hδ_pos : ∀ n, 0 < δ n := fun n => (Classical.choose_spec (hexists_δ n)).choose
  have hδ_ball : ∀ n, ∀ y ∈ K n, Metric.closedBall y (δ n) ⊆ K (n + 1) :=
    fun n => (Classical.choose_spec (hexists_δ n)).choose_spec.1
  have hδ_lp : ∀ n, ∀ α ∈ I_k,
      eLpNorm ((mkBump (hδ_pos n)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (K (n + 1)).indicator (D α) - (K (n + 1)).indicator (D α)) p volume <
        ((n : ℝ≥0∞) + 1)⁻¹ :=
    fun n => (Classical.choose_spec (hexists_δ n)).choose_spec.2
  let u_seq : ℕ → E d → ℝ :=
    fun n => (mkBump (hδ_pos n)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (K (n + 1)).indicator u
  refine ⟨u_seq, ?_, ?_⟩
  · intro n
    have hD0_mem : MemLp u p (volume.restrict (K (n + 1))) := by
      have := (hW.2 0 (by simp)).2 (K (n + 1)) (hK_comp (n + 1)) (hK_sub (n + 1))
      rwa [hW.1] at this
    have hu_int : Integrable ((K (n + 1)).indicator u) volume := by
      rw [integrable_indicator_iff (hK_comp (n + 1)).isClosed.measurableSet]
      have _ : IsFiniteMeasure (volume.restrict (K (n + 1))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (hK_comp (n + 1)).measure_lt_top⟩
      exact hD0_mem.integrable hp1
    exact (mkBump (hδ_pos n)).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (mkBump (hδ_pos n)).contDiff_normed hu_int.locallyIntegrable
  · intro V hV_comp hV_sub α hα
    have hV_pre_comp : IsCompact (((↑) : Ω → E d) ⁻¹' V) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hV_comp (by simpa using hV_sub)
    obtain ⟨N, hN⟩ := exh.exists_superset_of_isCompact hV_pre_comp
    have hV_KN : V ⊆ K N := by
      intro x hx
      exact ⟨⟨x, hV_sub hx⟩, hN hx, rfl⟩
    have hbound : ∀ᶠ n in Filter.atTop,
        eLpNorm (fun x => partialIter α (u_seq n) x - D α x) p (volume.restrict V) ≤
          ((n : ℝ≥0∞) + 1)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hV_Kn : V ⊆ K n := hV_KN.trans (hK_mono hn)
      have hV_Kn1 : V ⊆ K (n + 1) := hV_Kn.trans (hK_mono (Nat.le_succ n))
      have hae : (fun x => partialIter α (u_seq n) x - D α x) =ᵐ[volume.restrict V]
          ((mkBump (hδ_pos n)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (K (n + 1)).indicator (D α) - (K (n + 1)).indicator (D α)) := by
        filter_upwards [ae_restrict_mem hV_comp.isClosed.measurableSet] with x hx
        simp only [Pi.sub_apply, Set.indicator_of_mem (hV_Kn1 hx)]
        rw [partialIter_mollify_eq hp1 hW (hK_comp (n + 1)) (hK_sub (n + 1))
          (hδ_pos n) (hδ_ball n) hα (hV_Kn hx)]
      calc eLpNorm (fun x => partialIter α (u_seq n) x - D α x) p (volume.restrict V)
          = eLpNorm ((mkBump (hδ_pos n)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (K (n + 1)).indicator (D α) - (K (n + 1)).indicator (D α)) p (volume.restrict V) :=
            eLpNorm_congr_ae hae
        _ ≤ eLpNorm ((mkBump (hδ_pos n)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (K (n + 1)).indicator (D α) - (K (n + 1)).indicator (D α)) p volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := (hδ_lp n α ((hmem_Ik α).mpr hα)).le
    have ht_inv : Filter.Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have ht_top : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)) Filter.atTop (nhds ⊤) :=
        ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
      have ht_top' : Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞) + 1) Filter.atTop (nhds ⊤) := by
        simpa [Nat.cast_add, Nat.cast_one] using ht_top
      simpa using (tendsto_inv_iff (a := (⊤ : ℝ≥0∞))).mpr ht_top'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_inv
      (Eventually.of_forall fun _ => zero_le) hbound

end OMA.P_mo_152672

theorem OMA.solution : type_of% @OMA.S_mo_152672.main :=
  OMA.P_mo_152672.main_aux

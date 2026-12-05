import OMAStatements.S_mo_395817
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

open Set Filter Metric MeasureTheory
open scoped ENNReal

namespace OMA.PolarBoundary

noncomputable def pole (z : ℂ) : EReal :=
  if z = 0 then ⊤ else ((-Real.log ‖z‖ : ℝ) : EReal)

noncomputable def clip (t : ℝ) (z : ℂ) : ℝ :=
  -Real.log (max ‖z‖ (Real.exp (-t)))

lemma clip_eq (t : ℝ) (z : ℂ) : (clip t z : EReal) = min (pole z) (t : EReal) := by
  by_cases hz : z = 0
  · simp [hz, pole, clip, max_eq_right (Real.exp_pos (-t)).le]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [pole, if_neg hz]
  by_cases h : ‖z‖ ≤ Real.exp (-t)
  · rw [clip, max_eq_right h, Real.log_exp, neg_neg, min_eq_right]
    exact EReal.coe_le_coe_iff.mpr (by linarith [Real.log_le_log hn h, Real.log_exp (-t)])
  · have he := le_of_not_ge h
    rw [clip, max_eq_left he, min_eq_left]
    exact EReal.coe_le_coe_iff.mpr
      (by linarith [Real.log_le_log (Real.exp_pos (-t)) he, Real.log_exp (-t)])

lemma continuous_clip (t : ℝ) : Continuous (clip t) := by
  exact ((continuous_norm.max continuous_const).log
    (fun _ => ne_of_gt ((Real.exp_pos (-t)).trans_le (le_max_right _ _)))).neg

lemma lsc_pole : LowerSemicontinuous pole := by
  have h : pole = fun z => ⨆ t : ℝ, (clip t z : EReal) := by
    funext z
    simp_rw [clip_eq]
    apply le_antisymm _ (iSup_le fun t => min_le_left _ _)
    apply le_of_forall_lt
    intro a ha
    obtain ⟨t, hat, htz⟩ := EReal.exists_between_coe_real ha
    exact hat.trans_le (le_iSup_of_le t (by rw [min_eq_right htz.le]))
  rw [h]
  apply lowerSemicontinuous_iSup
  intro t
  exact (continuous_coe_real_ereal.comp (continuous_clip t)).lowerSemicontinuous

lemma circle_clip_le (t : ℝ) {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    Real.circleAverage (clip t) c r ≤ -Real.log ‖c‖ := by
  by_cases hr : r = 0
  · rw [hr, Real.circleAverage_zero, ← EReal.coe_le_coe_iff, clip_eq, pole, if_neg hc]
    exact min_le_left _ _
  let g : ℂ → ℝ := fun z => -Real.log ‖z‖
  let g' : ℂ → ℝ := fun z => if z = 0 then t else g z
  have hg : CircleIntegrable g c r := by
    have hm : MeromorphicOn (fun z : ℂ => z) (sphere c |r|) := fun z _ => by fun_prop
    exact hm.circleIntegrable_log_norm.neg
  have he : g =ᶠ[codiscreteWithin (sphere c |r|)] g' := by
    have hmem : ({0} : Set ℂ)ᶜ ∈ codiscreteWithin (sphere c |r|) := by
      refine codiscreteWithin_mono (subset_univ _) ?_
      rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
      intro z hz
      exact ⟨univ, univ_mem, by simp⟩
    filter_upwards [hmem] with z hz
    have hn : z ≠ 0 := by simpa using hz
    simp [g', hn]
  calc
    Real.circleAverage (clip t) c r ≤ Real.circleAverage g' c r := by
      apply Real.circleAverage_mono (continuous_clip _).continuousOn.circleIntegrable'
        (hg.congr_codiscreteWithin he)
      intro z _
      by_cases hz : z = 0
      · simp [g', hz, clip, max_eq_right (Real.exp_pos (-t)).le]
      · simp only [g', if_neg hz, g, clip, neg_le_neg_iff]
        exact Real.log_le_log (norm_pos_iff.mpr hz) (le_max_left _ _)
    _ = Real.circleAverage g c r := (Real.circleAverage_congr_codiscreteWithin he hr).symm
    _ = -(Real.log r + Real.posLog (r⁻¹ * ‖c‖)) := by
      have heq := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
        (c := c) (a := 0) hr
      simpa [g, Real.circleAverage_def, intervalIntegral.integral_neg] using
        congrArg Neg.neg heq
    _ ≤ -Real.log ‖c‖ := by
      have hd := Real.log_mul (inv_ne_zero hr) (norm_ne_zero_iff.mpr hc)
      rw [Real.log_inv] at hd
      simp only [Real.posLog_apply]
      linarith [(le_max_right 0 (Real.log (r⁻¹ * ‖c‖)))]

abbrev PlaneProduct (n : ℕ) := WithLp 2 (ℂ × EuclideanSpace ℝ (Fin n))

noncomputable def linearRotate {n : ℕ} (θ : ℝ) : PlaneProduct n ≃ₗᵢ[ℝ] PlaneProduct n :=
  LinearIsometryEquiv.withLpProdCongr 2 (_root_.rotation (Circle.exp θ))
    (LinearIsometryEquiv.refl ℝ _)

noncomputable def rotate {n : ℕ} (x : PlaneProduct n) (θ : ℝ) (y : PlaneProduct n) :
    PlaneProduct n :=
  x + linearRotate θ (y - x)

lemma rotate_fst {n : ℕ} (x y : PlaneProduct n) (θ : ℝ) :
    (rotate x θ y).fst = x.fst + Complex.exp (θ * Complex.I) * (y.fst - x.fst) := by
  change x.fst + (linearRotate θ (y - x)).fst = _
  rw [show (linearRotate θ (y - x)).fst =
    _root_.rotation (Circle.exp θ) (y.fst - x.fst) from rfl, _root_.rotation_apply, Circle.coe_exp]

lemma continuous_rotate_fst {n : ℕ} (x : PlaneProduct n) :
    Continuous (fun p : ℝ × PlaneProduct n => (rotate x p.1 p.2).fst) := by
  simp_rw [rotate_fst]
  exact continuous_const.add
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
      continuous_const)).mul (((WithLp.continuous_fst 2 ℂ (EuclideanSpace ℝ (Fin n))).comp
        continuous_snd).sub continuous_const))

lemma rotate_fst_circleMap {n : ℕ} (x y : PlaneProduct n) (θ : ℝ) :
    (rotate x θ y).fst =
      circleMap x.fst ‖y.fst - x.fst‖ (θ + (y.fst - x.fst).arg) := by
  rw [rotate_fst, circleMap]
  congr 1
  let z := y.fst - x.fst
  change Complex.exp (θ * Complex.I) * z =
    (‖z‖ : ℂ) * Complex.exp (((θ + z.arg : ℝ) : ℂ) * Complex.I)
  push_cast
  rw [add_mul, Complex.exp_add]
  calc
    Complex.exp (↑θ * Complex.I) * z =
        Complex.exp (↑θ * Complex.I) * (↑‖z‖ * Complex.exp (↑z.arg * Complex.I)) :=
      congrArg (fun v : ℂ => Complex.exp (↑θ * Complex.I) * v)
        (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = _ := by ring

lemma integral_rotate {n : ℕ} (x : PlaneProduct n) (θ r : ℝ) (g : PlaneProduct n → ℝ) :
    (∫ y in ball x r, g (rotate x θ y)) = ∫ y in ball x r, g y := by
  have hm : MeasurePreserving (rotate x θ) volume volume :=
    (measurePreserving_add_left volume x).comp ((linearRotate θ).measurePreserving.comp
      (by simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-x)))
  have hsub : Isometry (fun y : PlaneProduct n => y - x) := by
    simpa only [sub_eq_add_neg] using isometry_add_right (-x)
  have hi : Isometry (rotate x θ) :=
    (isometry_add_left x).comp ((linearRotate θ).isometry.comp hsub)
  have hx : rotate x θ x = x := by simp [rotate]
  have hb : rotate x θ ⁻¹' ball x r = ball x r := by
    simpa only [hx] using hi.preimage_ball x r
  simpa only [hb] using
    hm.setIntegral_preimage_emb hi.isClosedEmbedding.measurableEmbedding g (ball x r)

lemma integral_plane_le {n : ℕ} (x : PlaneProduct n) (r : ℝ)
    (f : ℂ → ℝ) (hf : Continuous f) (A : ℝ)
    (hc : ∀ s, Real.circleAverage f x.fst s ≤ A) :
    (∫ y in ball x r, f y.fst) ≤ volume.real (ball x r) * A := by
  let L := 2 * Real.pi
  have hL : 0 < L := Real.two_pi_pos
  let ν : Measure ℝ := volume.restrict (Ioc 0 L)
  let μ : Measure (PlaneProduct n) := volume.restrict (ball x r)
  let F : ℝ → PlaneProduct n → ℝ := fun θ y => f (rotate x θ y).fst
  have hF : Continuous (Function.uncurry F) := hf.comp (continuous_rotate_fst x)
  have hInt : Integrable (Function.uncurry F) (ν.prod μ) := by
    change Integrable _ ((volume.restrict (Ioc 0 L)).prod (volume.restrict (ball x r)))
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set _ (Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall x r))
  have hν : ν.real univ = L := by
    simp [ν, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hL.le]
  have hangle (y : PlaneProduct n) :
      (∫ θ, F θ y ∂ν) ≤ L * A := by
    have hEq : Real.circleAverage f x.fst ‖y.fst - x.fst‖ =
        L⁻¹ * (∫ θ, F θ y ∂ν) := by
      rw [Real.circleAverage_eq_integral_add (y.fst - x.fst).arg,
        intervalIntegral.integral_of_le hL.le, smul_eq_mul]
      simp only [F, rotate_fst_circleMap]
      rfl
    have h := hc ‖y.fst - x.fst‖
    rw [hEq] at h
    exact (inv_mul_le_iff₀ hL).mp h
  have hswap := integral_integral_swap hInt
  have hconst : ∀ θ, (∫ y, F θ y ∂μ) = ∫ y, f y.fst ∂μ := by
    intro θ
    exact integral_rotate x θ r (fun y => f y.fst)
  simp_rw [hconst, integral_const, hν, smul_eq_mul] at hswap
  have hUpper := integral_mono (μ := μ) hInt.integral_prod_right
    (integrableOn_const (C := L * A) measure_ball_lt_top.ne) hangle
  change (∫ y, ∫ θ, F θ y ∂ν ∂μ) ≤ (∫ _, L * A ∂μ) at hUpper
  rw [integral_const, smul_eq_mul, ← hswap] at hUpper
  have hμ : μ.real univ = volume.real (ball x r) := by simp [μ, Measure.real]
  rw [hμ] at hUpper
  apply (mul_le_mul_iff_of_pos_left hL).mp
  linarith only [hUpper]

noncomputable def splitSpace (m : ℕ) (hm : 2 ≤ m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] PlaneProduct (m - 2) := by
  have hd : Module.finrank ℝ (PlaneProduct (m - 2)) = m := by
    change Module.finrank ℝ (WithLp 2 (ℂ × EuclideanSpace ℝ (Fin (m - 2)))) = m
    rw [(WithLp.linearEquiv 2 ℝ (ℂ × EuclideanSpace ℝ (Fin (m - 2)))).finrank_eq,
      Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    omega
  exact (EuclideanSpace.basisFun (Fin m) ℝ).repr.trans
    (((stdOrthonormalBasis ℝ _).reindex (finCongr hd)).repr.symm)

theorem topology_and_polar (m : ℕ) (hm : 2 ≤ m)
    (hp : OMA.S_mo_395817.IsPolar ({0} : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ Bornology.IsBounded U ∧
      ∃ E : Set (EuclideanSpace ℝ (Fin m)), E.Nonempty ∧
        (∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ E = O ∩ frontier U) ∧
        OMA.S_mo_395817.IsPolar E := by
  let X := EuclideanSpace ℝ (Fin m)
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let V : Set X := ball 0 1
  let U : Set X := V \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have h0V : (0 : X) ∈ V := mem_ball_self zero_lt_one
  refine ⟨U, hU, isBounded_ball.subset sdiff_subset, {0}, ⟨0, rfl⟩, ⟨V, isOpen_ball, ?_⟩, hp⟩
  have h0U : (0 : X) ∈ closure U := by
    apply (mem_closure_iff_nhds.2 ?_)
    intro W hW
    obtain ⟨y, hy, hy0⟩ := (dense_compl_singleton (0 : X)).inter_open_nonempty
      (interior W ∩ V) (isOpen_interior.inter isOpen_ball)
      ⟨0, mem_interior_iff_mem_nhds.mpr hW, h0V⟩
    exact ⟨y, interior_subset hy.1, hy.2, hy0⟩
  ext x
  rw [frontier, hU.interior_eq]
  constructor
  · rintro hx
    have hx0 : x = 0 := by simpa using hx
    subst x
    exact ⟨h0V, h0U, by simp [U]⟩
  · rintro ⟨hxV, _, hxU⟩
    by_contra hn
    exact hxU ⟨hxV, hn⟩

lemma singleton_polar (m : ℕ) (hm : 2 ≤ m) :
    OMA.S_mo_395817.IsPolar ({0} : Set (EuclideanSpace ℝ (Fin m))) := by
  let e := splitSpace m hm
  let p : EuclideanSpace ℝ (Fin m) → ℂ := fun x => (e x).fst
  have hp : Continuous p :=
    (WithLp.continuous_fst 2 ℂ (EuclideanSpace ℝ (Fin (m - 2)))).comp e.continuous
  refine ⟨univ, isOpen_univ, subset_univ _, fun z => pole (p z), ?_, ?_⟩
  · refine ⟨(lsc_pole.comp hp).lowerSemicontinuousOn univ,
      ?_, ?_, ?_⟩
    · intro x _
      change pole (p x) ≠ ⊥
      by_cases hx : p x = 0 <;> simp [pole, hx]
    · intro x _
      let w : PlaneProduct (m - 2) := WithLp.toLp 2 ((1 : ℂ), 0)
      have hw : p (e.symm w) = 1 := by
        change (e (e.symm w)).fst = 1
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      refine ⟨e.symm w, ?_, ?_⟩
      · simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      · change pole (p (e.symm w)) ≠ ⊤
        simp [hw, pole]
    · intro x r hr _ t
      have ht : (fun z => (min (pole (p z)) (t : EReal)).toReal) = fun z => clip t (p z) := by
        funext z
        rw [← clip_eq]
        simp
      rw [ht]
      refine ⟨((continuous_clip t).comp hp).continuousOn.integrableOn_compact
        (isCompact_closedBall x r) |>.mono_set ball_subset_closedBall, ?_⟩
      change ((⨍ z in ball x r, clip t (p z) : ℝ) : EReal) ≤ pole (p x)
      by_cases hx : p x = 0
      · simp [pole, hx]
      rw [pole, if_neg hx, EReal.coe_le_coe_iff, setAverage_eq, smul_eq_mul]
      have hb : e.symm ⁻¹' ball x r = ball (e x) r := by
        simp
      have htransport (g : EuclideanSpace ℝ (Fin m) → ℝ) :
          (∫ z in ball (e x) r, g (e.symm z)) = ∫ z in ball x r, g z := by
        simpa only [hb] using (e.symm.measurePreserving.setIntegral_preimage_emb
          e.symm.toMeasurableEquiv.measurableEmbedding g (ball x r))
      have hvol := htransport (fun _ => 1)
      simp only [setIntegral_const, smul_eq_mul, mul_one] at hvol
      have h := integral_plane_le (e x) r (clip t) (continuous_clip t) (-Real.log ‖p x‖)
        (fun s => circle_clip_le t hx s)
      have hEq : (∫ z in ball (e x) r, clip t z.fst) = ∫ z in ball x r, clip t (p z) := by
        simpa only [p, LinearIsometryEquiv.apply_symm_apply] using
          htransport (fun z => clip t (p z))
      rw [hEq, hvol] at h
      have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball x r) :=
        ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' (measure_ball_lt_top.ne)
      exact (inv_mul_le_iff₀ hpos).2 h
  · intro x hx
    have hzero : x = 0 := mem_singleton_iff.mp hx
    have hp0 : p 0 = 0 := by
      change (e 0).fst = 0
      rw [map_zero]
      rfl
    change pole (p x) = ⊤
    simp [hzero, hp0, pole]

end OMA.PolarBoundary

theorem OMA.solution : type_of% @OMA.S_mo_395817.main := by
  intro m hm
  exact OMA.PolarBoundary.topology_and_polar m hm (OMA.PolarBoundary.singleton_polar m hm)

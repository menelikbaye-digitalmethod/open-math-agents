import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R8
import Mathlib

/-! A physical Morse sample contributes a universal normalized Jacobian tail. -/

namespace OMA.MaxwellJacobianTail

open MeasureTheory Filter Set Metric
open scoped Topology Pointwise

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem single_root (F : E → E) (p : E) (A : E ≃L[ℝ] E)
    (hp : F p = 0) (hA : HasFDerivAt F (A : E →L[ℝ] E) p)
    (hc : ContinuousAt (fderiv ℝ F) p) {V : Set E} (hV : V ∈ 𝓝 p) :
    ∀ᶠ M : ℝ in atTop, ENNReal.ofReal (1/100 : ℝ) ≤
      ENNReal.ofReal M * volume (V ∩ {y | M * ‖F y‖^3 < |(fderiv ℝ F y).det|}) := by
  let d := |LinearMap.det (A : E →ₗ[ℝ] E)|
  have hd : 0 < d := abs_pos.mpr (LinearEquiv.isUnit_det' (A : E ≃ₗ[ℝ] E)).ne_zero
  let l := fun z : E => p + A.symm z
  have hl : l 0 = p := by simp [l]
  have hld : HasFDerivAt l (A.symm : E →L[ℝ] E) 0 := A.symm.hasFDerivAt.const_add p
  have ht : Tendsto l (𝓝 0) (𝓝 p) := hl ▸ hld.continuousAt.tendsto
  have hcomp : HasFDerivAt (F ∘ l) (ContinuousLinearMap.id ℝ E) 0 := by
    have h := (hl.symm ▸ hA).comp 0 hld
    simpa using h
  have hsmall := Asymptotics.isLittleO_iff.mp hcomp.isLittleO (by norm_num : (0:ℝ)<1)
  have hbound : ∀ᶠ z : E in 𝓝 0, ‖F (l z)‖ ≤ 2 * ‖z‖ := by
    filter_upwards [hsmall] with z hz
    simp [hl,hp] at hz
    calc
      _ ≤ ‖F (l z) - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
  have hdet : ContinuousAt (fun y => |(fderiv ℝ F y).det|) p :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hc).abs
  have hdetp : |(fderiv ℝ F p).det| = d := by rw [hA.fderiv]; rfl
  have haway := hdet.eventually (eventually_gt_nhds
    (show d/2 < |(fderiv ℝ F p).det| by rw [hdetp]; linarith))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    ((ht.eventually hV).and (hbound.and (ht.eventually haway)))
  filter_upwards [eventually_gt_atTop (d / (16 * δ^3))] with M hM
  have hMpos : 0 < M := lt_trans (by positivity) hM
  let r := (d / (16*M)) ^ (1/3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hcube : r^3 = d/(16*M) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hrδ : r < δ := by
    have h := (div_lt_iff₀ (by positivity : 0 < 16*δ^3)).mp hM
    have hc' : r^3 < δ^3 := by
      rw [hcube, div_lt_iff₀ (by positivity : 0 < 16*M)]
      linarith only [h]
    exact lt_of_not_ge fun hn => hc'.not_ge (pow_le_pow_left₀ hδ.le hn 3)
  let S := p +ᵥ ((A : E →ₗ[ℝ] E) ⁻¹' ball 0 r)
  have hsub : S ⊆ V ∩ {y | M * ‖F y‖^3 < |(fderiv ℝ F y).det|} := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' : ‖A y‖ < r := by simpa [mem_ball] using hy
    obtain ⟨hv,hb,hd'⟩ := hball (show A y ∈ ball 0 δ by simpa [mem_ball] using hy'.trans hrδ)
    simp only [l, A.symm_apply_apply] at hv hb hd'
    refine ⟨hv, lt_trans ?_ hd'⟩
    have hlt : ‖F (p+y)‖ < 2*r := hb.trans_lt (by linarith)
    have hc' := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : (3:ℕ) ≠ 0)
    have hval : M * (2*r)^3 = d/2 := by rw [mul_pow,hcube]; field_simp; norm_num
    exact (mul_lt_mul_of_pos_left hc' hMpos).trans_eq hval
  have hmeasure : volume S = ENNReal.ofReal d⁻¹ *
      (ENNReal.ofReal (r^3) * ENNReal.ofReal (Real.pi*4/3)) := by
    rw [show S = _ from rfl, measure_vadd, Measure.addHaar_preimage_linearMap volume
      (LinearEquiv.isUnit_det' (A : E ≃ₗ[ℝ] E)).ne_zero, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_pow hr.le, abs_inv]
  refine le_trans ?_ (mul_le_mul_right (measure_mono hsub) _)
  rw [hmeasure, ← ENNReal.ofReal_mul (pow_nonneg hr.le 3), ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le),
    ← ENNReal.ofReal_mul hMpos.le, hcube]
  apply ENNReal.ofReal_le_ofReal
  have hval : M * (d⁻¹ * (d/(16*M) * (Real.pi*4/3))) = Real.pi / 12 := by
    field_simp
    ring
  rw [hval]
  linarith [Real.pi_gt_three]

end OMA.MaxwellJacobianTail

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
noncomputable section
namespace MaxwellJacobianAggregation

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

theorem finite_aggregate (μ : Measure X) (T P : Finset X)
    (havoid : Disjoint (T : Set X) (P : Set X))
    (E : ℝ → Set X) (hE : ∀ ℓ, MeasurableSet (E ℓ))
    (scale : ℝ → ℝ≥0∞) (c : ℝ≥0∞)
    (hloc : ∀ x ∈ T, ∀ r : ℝ, 0 < r →
      ∀ᶠ ℓ in atTop, c ≤ scale ℓ * μ (E ℓ ∩ Metric.ball x r)) :
    ∃ S : Set X, IsCompact S ∧ Disjoint S (P : Set X) ∧
      ∀ᶠ ℓ in atTop, (T.card : ℝ≥0∞) * c ≤ scale ℓ * μ (E ℓ ∩ S) := by
  classical
  obtain ⟨U, hU, hdisj⟩ := T.finite_toSet.t2_separation
  have hopen (x : X) : IsOpen (U x \ (P : Set X)) :=
    (hU x).2.sdiff P.finite_toSet.isClosed
  have hmem (x : T) : (x : X) ∈ U x \ (P : Set X) := by
    refine ⟨(hU x).1, ?_⟩
    exact fun hp => Set.disjoint_left.mp havoid x.property hp
  have hex (x : T) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x : X) r ⊆ U x \ (P : Set X) := by
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((hopen x).mem_nhds (hmem x))
    refine ⟨r/2, by linarith, ?_⟩
    intro y hy
    apply hb
    rw [Metric.mem_ball, Metric.mem_closedBall] at *
    linarith
  choose r hr hsub using hex
  let B (x : T) := Metric.closedBall (x : X) (r x)
  let S : Set X := ⋃ x : T, B x
  have hcompact : IsCompact S := isCompact_iUnion fun x => isCompact_closedBall (x : X) (r x)
  have hspole : Disjoint S (P : Set X) := by
    apply Set.disjoint_left.mpr
    intro y hy hp
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
    exact (hsub x hx).2 hp
  have hBdisj : Pairwise (fun i j : T => Disjoint (B i) (B j)) := by
    intro i j hij
    have hij' : (i : X) ≠ j := fun h => hij (Subtype.ext h)
    exact (hdisj i.property j.property hij').mono
      ((hsub i).trans Set.sdiff_subset) ((hsub j).trans Set.sdiff_subset)
  have hevent : ∀ᶠ ℓ in atTop, ∀ i : T,
      c ≤ scale ℓ * μ (E ℓ ∩ Metric.ball (i : X) (r i)) := by
    exact Filter.eventually_all.mpr (fun i => hloc i i.property (r i) (hr i))
  refine ⟨S, hcompact, hspole, ?_⟩
  filter_upwards [hevent] with ℓ hℓ
  have hlocal (i : T) : c ≤ scale ℓ * μ (E ℓ ∩ B i) :=
    (hℓ i).trans (by
      have hm : μ (E ℓ ∩ Metric.ball (i : X) (r i)) ≤ μ (E ℓ ∩ B i) := by
        apply measure_mono
        intro y hy
        exact ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩
      gcongr)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset T)) => hlocal i)
  have hmeas (i : T) : MeasurableSet (E ℓ ∩ B i) := (hE ℓ).inter measurableSet_closedBall
  have hd : Pairwise (fun i j : T => Disjoint (E ℓ ∩ B i) (E ℓ ∩ B j)) :=
    fun i j hij => (hBdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hunion : (⋃ i : T, E ℓ ∩ B i) = E ℓ ∩ S := by
    ext x
    simp [S, exists_and_left]
  have hmeasure := measure_iUnion (μ := μ) hd hmeas
  rw [hunion, tsum_fintype] at hmeasure
  simpa [Finset.sum_mul, Finset.mul_sum, hmeasure, mul_comm] using hsum

end MaxwellJacobianAggregation

namespace OMA.MaxwellJacobianPhysical

open Arxiv.«2607.27197» MeasureTheory Filter Set InnerProductSpace
open scoped Gradient Topology

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ

private lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

private theorem smooth_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) :
    ContDiffOn ℝ 2 (potential q a) (Set.range a)ᶜ := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have haway (j : Fin n) : x ≠ a j := fun h => hx ⟨j, h.symm⟩
  unfold potential
  apply ContDiffAt.sum
  intro j _
  have hd : ContDiffAt ℝ 2 (fun y : E => dist y (a j)) x := by
    simpa only [dist_eq_norm, id_eq] using
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr (haway j))
  exact contDiffAt_const.div hd (dist_ne_zero.mpr (haway j))

set_option maxHeartbeats 400000 in
theorem physical_tail_lower :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R8.H1 := by
  classical
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro n hn q a ha hq T hT
  let U := potential q a
  let F := ∇ U
  let W : Set E := (Set.range a)ᶜ
  have hW : IsOpen W := (Set.finite_range a).isClosed.isOpen_compl
  let D : E ≃L[ℝ] Dual := (toDual ℝ E).toContinuousLinearEquiv
  have hFdef : F = fun x => D.symm (fderiv ℝ U x) := rfl
  have hDU : ContDiffOn ℝ 1 (fderiv ℝ U) W :=
    (smooth_potential q a).fderiv_of_isOpen hW (by norm_num)
  have hF : ContDiffOn ℝ 1 F W := by
    rw [hFdef]
    exact (D.symm.contDiff.contDiffOn.comp hDU (Set.mapsTo_univ _ _))
  have hDF : ContinuousOn (fderiv ℝ F) W :=
    hF.continuousOn_fderiv_of_isOpen hW (by norm_num)
  have hcountable : Wᶜ.Countable := by
    change ((Set.range a)ᶜ)ᶜ.Countable
    rw [compl_compl]
    exact (Set.finite_range a).countable
  have hFmeas : Measurable F := hF.continuousOn.measurable_of_countable_compl hcountable
  have hDFmeas : Measurable (fderiv ℝ F) := hDF.measurable_of_countable_compl hcountable
  let event (level : ℝ) : Set E := {x | level * ‖F x‖ ^ 3 < |(fderiv ℝ F x).det|}
  have hEvent (level : ℝ) : MeasurableSet (event level) :=
    measurableSet_lt (measurable_const.mul (hFmeas.norm.pow_const 3))
      ((ContinuousLinearMap.continuous_det.measurable.comp hDFmeas).abs)
  let P : Finset E := Finset.univ.image a
  have hP : (P : Set E) = Set.range a := by simp [P]
  have havoid : Disjoint (T : Set E) (P : Set E) := by
    rw [hP, Set.disjoint_left]
    exact fun x hx hp => (hT x (Finset.mem_coe.mp hx)).1.1 hp
  have hLocal (x : E) (hx : x ∈ T) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ level : ℝ in atTop, ENNReal.ofReal (1 / 100 : ℝ) ≤
        ENNReal.ofReal level * volume (event level ∩ Metric.ball x r) := by
    have hroot := hT x hx
    have hxW : x ∈ W := hroot.1.1
    have hx0 : F x = 0 := hroot.1.2
    obtain ⟨A, hA⟩ := (hessian_iff U x).mp hroot.2
    let L : E ≃L[ℝ] E := A.trans D.symm
    have hdiff : HasFDerivAt (fderiv ℝ U) (A : E →L[ℝ] Dual) x := by
      rw [hA]
      exact ((hDU.contDiffAt (hW.mem_nhds hxW)).differentiableAt one_ne_zero).hasFDerivAt
    have hderiv : HasFDerivAt F (L : E →L[ℝ] E) x := by
      rw [hFdef]
      exact (D.symm : Dual →L[ℝ] E).hasFDerivAt.comp x hdiff
    have hc : ContinuousAt (fderiv ℝ F) x := (hDF x hxW).continuousAt (hW.mem_nhds hxW)
    have hevent (level : ℝ) : event level ∩ Metric.ball x r =
        Metric.ball x r ∩ {y | level * ‖F y‖ ^ 3 < |(fderiv ℝ F y).det|} :=
      inter_comm _ _
    simp only [hevent]
    exact OMA.MaxwellJacobianTail.single_root F x L hx0 hderiv hc (Metric.ball_mem_nhds x hr)
  obtain ⟨S, hS, hspole, hTail⟩ := MaxwellJacobianAggregation.finite_aggregate
    volume T P havoid event hEvent ENNReal.ofReal (ENNReal.ofReal (1 / 100 : ℝ)) hLocal
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp hTail
  have hspole' : Disjoint S (Set.range a) := by rw [← hP]; exact hspole
  refine ⟨S, max threshold 1, hS, hspole', zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro level hlevel
  have h := hthreshold level ((le_max_left _ _).trans hlevel.le)
  change ENNReal.ofReal ((1 / 100 : ℝ) * (T.card : ℝ)) ≤
    ENNReal.ofReal level * volume (S ∩ event level)
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 100 : ℝ)), ENNReal.ofReal_natCast,
    mul_comm (ENNReal.ofReal (1 / 100 : ℝ)), inter_comm S]
  exact h

end OMA.MaxwellJacobianPhysical

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R8.H1 :=
  OMA.MaxwellJacobianPhysical.physical_tail_lower

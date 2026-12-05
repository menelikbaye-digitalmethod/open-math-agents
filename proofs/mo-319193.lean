import OMAStatements.S_mo_319193
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Polynomial Filter
open scoped Topology NNReal

namespace OMA.S_mo_319193

private theorem domain_measurable : MeasurableSet domain :=
  measurableSet_Icc

private theorem domain_volume : volume domain = ENNReal.ofReal 2 := by
  norm_num [domain, Real.volume_Icc]

private theorem volume_lt_top_of_subset {E : Set ℝ} (hE : E ⊆ domain) :
    volume E < ⊤ :=
  (measure_mono hE).trans_lt (by rw [domain_volume]; exact ENNReal.ofReal_lt_top)

private theorem mass_integrable (p : ℝ[X]) {E : Set ℝ} (hE : E ⊆ domain) :
    IntegrableOn (fun x ↦ |p.eval x|) E volume :=
  (p.continuous.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set hE

private theorem admissible_interval {s : ℝ} (hs₂ : s < 2) :
    admissible s (Icc (-1) (-1 + s)) := by
  refine ⟨Icc_subset_Icc le_rfl (by linarith), measurableSet_Icc.nullMeasurableSet, ?_⟩
  rw [Real.volume_Icc]
  congr 1
  ring

private theorem mass_pos {p : ℝ[X]} (hp : p ≠ 0) {E : Set ℝ} (hE : E ⊆ domain)
    (hvol : 0 < volume E) : 0 < mass p E := by
  have hroot : volume {x | p.eval x = 0} = 0 :=
    (finite_setOfPred_isRoot hp).measure_zero volume
  have hsupp : Function.support (fun x ↦ |p.eval x|) = {x | p.eval x = 0}ᶜ := by
    ext x
    simp [Function.mem_support]
  rw [mass, setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ abs_nonneg (p.eval x)) (mass_integrable p hE),
    hsupp, inter_comm, ← sdiff_eq, measure_sdiff_null hroot]
  exact hvol

private theorem mass_compl (p : ℝ[X]) {s : ℝ} {E : Set ℝ} (hE : admissible s E) :
    mass p (domain \ E) = mass p domain - mass p E :=
  setIntegral_sdiff₀ hE.2.1 (mass_integrable p Subset.rfl) hE.1

private theorem mass_compl_pos {p : ℝ[X]} (hp : p ≠ 0) {s : ℝ} {E : Set ℝ}
    (hs₂ : s < 2) (hE : admissible s E) : 0 < mass p (domain \ E) := by
  apply mass_pos hp sdiff_subset
  rw [measure_sdiff hE.1 hE.2.1 (volume_lt_top_of_subset hE.1).ne,
    domain_volume, hE.2.2, tsub_pos_iff_lt]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2 hs₂

private theorem abs_level_null {p : ℝ[X]} (hp : ∀ c : ℝ, p ≠ C c) (t : ℝ) :
    volume {x | |p.eval x| = t} = 0 := by
  have h₁ : p - C t ≠ 0 := sub_ne_zero.mpr (hp t)
  have h₂ : p - C (-t) ≠ 0 := sub_ne_zero.mpr (hp (-t))
  apply Set.Finite.measure_zero _ volume
  refine ((finite_setOfPred_isRoot h₁).union (finite_setOfPred_isRoot h₂)).subset ?_
  intro x hx
  change |p.eval x| = t at hx
  rcases abs_choice (p.eval x) with h | h
  · left
    change (p - C t).eval x = 0
    rw [eval_sub, eval_C, sub_eq_zero, ← h]
    exact hx
  · right
    change (p - C (-t)).eval x = 0
    rw [eval_sub, eval_C, sub_eq_zero]
    linarith only [h, hx]

private def superlevel (p : ℝ[X]) (t : ℝ) : Set ℝ :=
  domain ∩ {x | t < |p.eval x|}

private theorem superlevel_measurable (p : ℝ[X]) (t : ℝ) :
    MeasurableSet (superlevel p t) :=
  domain_measurable.inter (measurableSet_lt measurable_const p.continuous.abs.measurable)

/-- At a fixed threshold, the indicator of a superlevel set varies continuously almost everywhere. -/
private theorem continuous_superlevel_volume {p : ℝ[X]} (hp : ∀ c : ℝ, p ≠ C c) :
    Continuous (fun t ↦ volume.real (superlevel p t)) := by
  let μ := volume.restrict domain
  have : IsFiniteMeasure μ :=
    ⟨by
      change volume.restrict domain univ < ⊤
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, domain_volume]
      exact ENNReal.ofReal_lt_top⟩
  let F (t x : ℝ) : ℝ := ({y | t < |p.eval y|} : Set ℝ).indicator (fun _ ↦ 1) x
  have hm (t : ℝ) : MeasurableSet {x | t < |p.eval x|} :=
    measurableSet_lt measurable_const p.continuous.abs.measurable
  have hf (t : ℝ) : (∫ x, F t x ∂μ) = volume.real (superlevel p t) := by
    simp only [F, integral_indicator (hm t), setIntegral_const, smul_eq_mul, mul_one]
    change (volume.restrict domain {x | t < |p.eval x|}).toReal =
      (volume (superlevel p t)).toReal
    rw [Measure.restrict_apply (hm t), superlevel, inter_comm]
  simp_rw [← hf]
  refine continuous_iff_continuousAt.mpr fun t ↦
    continuousAt_of_dominated (bound := fun _ ↦ 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun u ↦
      (measurable_const.indicator (hm u)).aestronglyMeasurable
  · exact Eventually.of_forall fun u ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : u < |p.eval x| <;> simp [F, indicator_apply, hx]
  · have hne : ∀ᵐ x ∂μ, |p.eval x| ≠ t :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (abs_level_null hp t))
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr
      filter_upwards [Ioi_mem_nhds h] with u hu
      simp [F, indicator_apply, not_lt.mpr (show |p.eval x| ≤ u from (mem_Ioi.mp hu).le)]
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) t).congr
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [F, indicator_apply, show u < |p.eval x| from hu]

private theorem exists_superlevel {p : ℝ[X]} (hp : ∀ c : ℝ, p ≠ C c)
    {s : ℝ} (hs : 0 < s) (hs₂ : s < 2) : ∃ t, admissible s (superlevel p t) := by
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) p.continuous.abs.continuousOn
  let M := |p.eval x|
  have hhi : superlevel p M = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hy' : |p.eval y| ≤ M := hx (show y ∈ Icc (-1) 1 from hy.1)
    exact (not_lt_of_ge hy') (show M < |p.eval y| from hy.2)
  have hlo : superlevel p (-1) = domain :=
    inter_eq_left.mpr fun y _ ↦ by
      change -1 < |p.eval y|
      linarith [abs_nonneg (p.eval y)]
  have hend : s ∈ Icc (volume.real (superlevel p M)) (volume.real (superlevel p (-1))) := by
    rw [hhi, hlo]
    exact ⟨by simpa using hs.le, by simpa [Measure.real, domain_volume] using hs₂.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show -1 ≤ M by dsimp [M]; linarith [abs_nonneg (p.eval x)])
    (continuous_superlevel_volume hp).continuousOn hend
  refine ⟨t, inter_subset_left, (superlevel_measurable p t).nullMeasurableSet, ?_⟩
  change volume.real (superlevel p t) = s at ht
  have hfinite := (volume_lt_top_of_subset (show superlevel p t ⊆ domain from inter_subset_left)).ne
  simpa only [Measure.real, ENNReal.ofReal_toReal hfinite] using congrArg ENNReal.ofReal ht

/-- For a nonconstant polynomial, a superlevel set of the prescribed measure maximizes the integral. -/
private theorem exists_mass_maximizer (p : ℝ[X]) {s : ℝ} (hs : 0 < s) (hs₂ : s < 2) :
    ∃ A, admissible s A ∧ ∀ E, admissible s E → mass p E ≤ mass p A := by
  by_cases hc : ∃ c, p = C c
  · obtain ⟨c, rfl⟩ := hc
    refine ⟨_, admissible_interval hs₂, fun E hE ↦ ?_⟩
    have hvol := (admissible_interval hs₂).2.2
    simp only [mass, eval_C, setIntegral_const, Measure.real, hE.2.2, hvol, le_refl]
  have hn (c : ℝ) : p ≠ C c := fun h ↦ hc ⟨c, h⟩
  obtain ⟨t, hA⟩ := exists_superlevel hn hs hs₂
  let A := superlevel p t
  refine ⟨A, hA, fun E hE ↦ ?_⟩
  let f : ℝ → ℝ := fun x ↦ |p.eval x| - t
  have hint : IntegrableOn f domain volume :=
    (mass_integrable p Subset.rfl).sub (integrableOn_const (volume_lt_top_of_subset Subset.rfl).ne)
  have he : (∫ x in E \ A, f x) ≤ 0 := by
    apply integral_nonpos_of_ae
    apply (ae_restrict_iff'₀ (hE.2.1.diff hA.2.1)).mpr
    exact Eventually.of_forall fun x hx ↦
      sub_nonpos.mpr (le_of_not_gt fun h ↦ hx.2 ⟨hE.1 hx.1, h⟩)
  have ha : 0 ≤ ∫ x in A \ E, f x := by
    apply integral_nonneg_of_ae
    apply (ae_restrict_iff'₀ (hA.2.1.diff hE.2.1)).mpr
    exact Eventually.of_forall fun x hx ↦ sub_nonneg.mpr hx.1.2.le
  have hsplitE := integral_inter_add_sdiff₀ hA.2.1 (hint.mono_set hE.1)
  have hsplitA := integral_inter_add_sdiff₀ hE.2.1 (hint.mono_set hA.1)
  rw [inter_comm A E] at hsplitA
  have hshift {B : Set ℝ} (hB : admissible s B) :
      (∫ x in B, f x) = mass p B - s * t := by
    rw [show f = (fun x ↦ |p.eval x| - t) from rfl,
      integral_sub (mass_integrable p hB.1)
        (integrableOn_const (volume_lt_top_of_subset hB.1).ne),
      setIntegral_const, smul_eq_mul, Measure.real, hB.2.2, ENNReal.toReal_ofReal hs.le, mass]
  rw [hshift hE] at hsplitE
  rw [hshift hA] at hsplitA
  linarith

private abbrev Coefficients (n : ℕ) := Fin (n + 1) → ℝ

private noncomputable def polynomial (n : ℕ) (v : Coefficients n) : ℝ[X] :=
  ofFn (n + 1) v

private theorem polynomial_degree {n : ℕ} (v : Coefficients n) :
    (polynomial n v).natDegree ≤ n :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos n) v)

private theorem eval_polynomial {n : ℕ} (v : Coefficients n) (x : ℝ) :
    (polynomial n v).eval x = ∑ i : Fin (n + 1), v i * x ^ (i : ℕ) := by
  simp [polynomial, ofFn_eq_sum_monomial, eval_finsetSum]

/-- The same Lipschitz estimate applies to the mass on every subset of the domain. -/
private theorem mass_difference {n : ℕ} (v w : Coefficients n) {E : Set ℝ}
    (hE : E ⊆ domain) :
    |mass (polynomial n v) E - mass (polynomial n w) E| ≤
      (2 * (n + 1) : ℝ) * ‖v - w‖ := by
  have hvol : volume.real E ≤ 2 := by
    have h := measure_mono (μ := volume) hE
    rw [domain_volume] at h
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa [Measure.real] using h'
  unfold mass
  rw [← integral_sub (mass_integrable _ hE) (mass_integrable _ hE), ← Real.norm_eq_abs]
  calc
    _ ≤ ((n + 1 : ℝ) * ‖v - w‖) * volume.real E := by
      apply norm_setIntegral_le_of_norm_le_const (volume_lt_top_of_subset hE)
      intro x hx
      have hx' : |x| ≤ 1 := abs_le.mpr (hE hx)
      rw [Real.norm_eq_abs]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [eval_polynomial, eval_polynomial, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin (n + 1), ‖v - w‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sub_mul, abs_mul, abs_pow]
          have hi : |v i - w i| ≤ ‖v - w‖ := by
            simpa [Real.norm_eq_abs] using (norm_le_pi_norm (v - w) i)
          exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx')).trans hi
        _ = _ := by simp
    _ ≤ ((n + 1 : ℝ) * ‖v - w‖) * 2 :=
      mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = _ := by ring

private theorem continuous_mass {n : ℕ} {E : Set ℝ} (hE : E ⊆ domain) :
    Continuous (fun v : Coefficients n ↦ mass (polynomial n v) E) := by
  apply LipschitzWith.continuous (K := (2 * (n + 1) : ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simpa [Real.dist_eq, dist_eq_norm] using mass_difference v w hE

private theorem continuous_best_mass {n : ℕ} {s : ℝ} {A : Coefficients n → Set ℝ}
    (hA : ∀ v, admissible s (A v) ∧
      ∀ E, admissible s E → mass (polynomial n v) E ≤ mass (polynomial n v) (A v)) :
    Continuous (fun v : Coefficients n ↦ mass (polynomial n v) (A v)) := by
  apply LipschitzWith.continuous (K := (2 * (n + 1) : ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast]
  have hv := (abs_le.mp (mass_difference v w (hA v).1.1)).2
  have hw := (abs_le.mp (mass_difference v w (hA w).1.1)).1
  have hvw := (hA w).2 (A v) (hA v).1
  have hwv := (hA v).2 (A w) (hA w).1
  constructor <;> linarith

private theorem ratio_le_of_fraction_le {p q : ℝ[X]} {E A : Set ℝ} {s : ℝ}
    (hE : admissible s E) (hA : admissible s A) (hp : 0 < mass p (domain \ E))
    (hq : 0 < mass q (domain \ A)) (hp' : 0 < mass p domain) (hq' : 0 < mass q domain)
    (h : mass p E / mass p domain ≤ mass q A / mass q domain) :
    ratio p E ≤ ratio q A := by
  have hcross := (div_le_div_iff₀ hp' hq').mp h
  apply (div_le_div_iff₀ hp hq).mpr
  rw [mass_compl q hA, mass_compl p hE]
  nlinarith only [hcross]

private theorem ratio_smul (p : ℝ[X]) (E : Set ℝ) {c : ℝ} (hc : c ≠ 0) :
    ratio (c • p) E = ratio p E := by
  have h (B : Set ℝ) : mass (c • p) B = |c| * mass p B := by
    simp only [mass, eval_smul, smul_eq_mul, abs_mul, integral_const_mul]
  rw [ratio, h, h, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
  rfl

private theorem norm_prod_comparison (roots : Multiset ℂ) (f g : ℂ → ℂ) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ z ∈ roots, ‖f z‖ ≤ K * ‖g z‖) :
    ‖(roots.map f).prod‖ ≤ K ^ roots.card * ‖(roots.map g).prod‖ := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have ha := h a (by simp)
    have hr := ih fun z hz ↦ h z (by simp [hz])
    calc
      _ ≤ (K * ‖g a‖) * (K ^ r.card * ‖(r.map g).prod‖) :=
        mul_le_mul ha hr (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
      _ = _ := by ring

/-- Excluding short intervals near the real parts of the roots gives a numerical estimate. -/
private theorem explicit_bound {n : ℕ} {s : ℝ} (hs : 0 < s) (hs₂ : s < 2)
    {E : Set ℝ} (hE : admissible s E) {p : ℝ[X]} (hp : p ≠ 0) (hn : p.natDegree ≤ n) :
    ratio p E ≤ (2 * s / (2 - s)) * (1 + 8 * (n + 1) / (2 - s)) ^ n := by
  classical
  let t := 2 - s
  let δ := t / (4 * (n + 1))
  let K := 1 + 2 / δ
  have ht : 0 < t := sub_pos.mpr hs₂
  have hδ : 0 < δ := div_pos ht (by positivity)
  have hK : 1 ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_right (by positivity)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let q := p.map Complex.ofRealHom
  have hcard : q.roots.card ≤ n :=
    (card_roots' q).trans (natDegree_map_le.trans hn)
  let I (z : ℂ) : Set ℝ := Ioo (z.re - δ) (z.re + δ)
  -- Outside these intervals, every complex root is at distance at least δ.
  let U : Set ℝ := ⋃ z ∈ q.roots.toFinset, I z
  let D := domain \ E
  let T := D \ U
  have hD : D ⊆ domain := sdiff_subset
  have hT : T ⊆ D := sdiff_subset
  have hvolI (z : ℂ) : volume (I z) = ENNReal.ofReal (2 * δ) := by
    change volume (Ioo (z.re - δ) (z.re + δ)) = _
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hvolU : volume U ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_biUnion_finset_le q.roots.toFinset I).trans_lt
    simp only [hvolI, ENNReal.sum_lt_top, ENNReal.ofReal_lt_top, implies_true]
  have hrealU : volume.real U ≤ (n : ℝ) * (2 * δ) := by
    calc
      _ ≤ ∑ z ∈ q.roots.toFinset, volume.real (I z) :=
        measureReal_biUnion_finset_le _ _
      _ = (q.roots.toFinset.card : ℝ) * (2 * δ) := by
        simp [Measure.real, hvolI, hδ.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Multiset.toFinset_card_le q.roots).trans hcard) (by positivity)
  have hrealD : volume.real D = t := by
    rw [Measure.real, show D = domain \ E from rfl,
      measure_sdiff hE.1 hE.2.1 (volume_lt_top_of_subset hE.1).ne, domain_volume, hE.2.2,
      ← ENNReal.ofReal_sub _ hs.le, ENNReal.toReal_ofReal ht.le]
  have hrealT : t / 2 ≤ volume.real T := by
    have h := le_measureReal_sdiff (s₁ := D) hvolU
    have hδmul : 4 * ((n : ℝ) + 1) * δ = t := by
      dsimp [δ]
      field_simp
    rw [hrealD] at h
    nlinarith only [hrealU, hδmul, h, hδ.le]
  have hpoly (x : ℝ) :
      |p.eval x| = ‖q.leadingCoeff‖ * ‖(q.roots.map ((x : ℂ) - ·)).prod‖ := by
    have he : q.eval (x : ℂ) = Complex.ofReal (p.eval x) :=
      eval_map_apply (f := Complex.ofRealHom) x
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← he,
      (IsAlgClosed.splits q).eval_eq_prod_roots, norm_mul]
  have hpoint (a : ℝ) (ha : a ∈ domain) (x : ℝ) (hx : x ∈ T) :
      |p.eval a| ≤ K ^ n * |p.eval x| := by
    have hxD : x ∈ domain := hD (hT hx)
    have hfactor (z : ℂ) (hz : z ∈ q.roots) :
        ‖(a : ℂ) - z‖ ≤ K * ‖(x : ℂ) - z‖ := by
      have hxz : δ ≤ ‖(x : ℂ) - z‖ := by
        refine le_trans ?_ (show |x - z.re| ≤ ‖(x : ℂ) - z‖ by
          simpa using Complex.abs_re_le_norm ((x : ℂ) - z))
        apply le_of_not_gt
        intro hl
        have hl' := abs_lt.mp hl
        apply hx.2
        refine mem_iUnion₂.mpr ⟨z, by simpa using hz, ?_⟩
        change z.re - δ < x ∧ x < z.re + δ
        constructor <;> linarith
      have hax : ‖(a : ℂ) - (x : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ha.1, hxD.2], by linarith [ha.2, hxD.1]⟩
      have htwo : 2 ≤ (2 / δ) * ‖(x : ℂ) - z‖ := by
        calc
          2 = (2 / δ) * δ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hxz (by positivity)
      calc
        _ ≤ ‖(a : ℂ) - (x : ℂ)‖ + ‖(x : ℂ) - z‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le ((a : ℂ) - x) ((x : ℂ) - z)
        _ ≤ _ := by
          dsimp [K]
          rw [add_mul, one_mul]
          linarith
    have hprod := norm_prod_comparison q.roots ((a : ℂ) - ·) ((x : ℂ) - ·) hK₀.le hfactor
    have hpow : K ^ q.roots.card ≤ K ^ n := pow_le_pow_right₀ hK hcard
    rw [hpoly a, hpoly x]
    calc
      _ ≤ ‖q.leadingCoeff‖ * (K ^ q.roots.card * ‖(q.roots.map ((x : ℂ) - ·)).prod‖) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ ‖q.leadingCoeff‖ * (K ^ n * ‖(q.roots.map ((x : ℂ) - ·)).prod‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hm (a : ℝ) (ha : a ∈ domain) :
      |p.eval a| ≤ (2 * mass p D / t) * K ^ n := by
    have hlow : (|p.eval a| / K ^ n) * volume.real T ≤ mass p T := by
      rw [mass]
      have hU : MeasurableSet U :=
        q.roots.toFinset.finite_toSet.measurableSet_biUnion (fun _ _ ↦ measurableSet_Ioo)
      have hTm : NullMeasurableSet T volume :=
        (domain_measurable.nullMeasurableSet.diff hE.2.1).diff hU.nullMeasurableSet
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on₀ (integrableOn_const (volume_lt_top_of_subset (hT.trans hD)).ne)
        (mass_integrable p (hT.trans hD)) hTm
        (fun x hx ↦ (div_le_iff₀ (pow_pos hK₀ n)).mpr (by simpa [mul_comm] using hpoint a ha x hx))
    have hmon : mass p T ≤ mass p D :=
      setIntegral_mono_set (mass_integrable p hD)
        (Eventually.of_forall fun x ↦ abs_nonneg (p.eval x))
        (Eventually.of_forall fun x hx ↦ hT hx)
    have h := (mul_le_mul_of_nonneg_left hrealT
      (div_nonneg (abs_nonneg _) (pow_nonneg hK₀.le _))).trans (hlow.trans hmon)
    apply (div_le_iff₀ (pow_pos hK₀ n)).mp
    apply (le_div_iff₀ ht).mpr
    linarith only [h]
  have hmass : mass p E ≤ ((2 * mass p D / t) * K ^ n) * s := by
    have h := norm_setIntegral_le_of_norm_le_const
      (f := fun x ↦ |p.eval x|) (volume_lt_top_of_subset hE.1)
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hm x (hE.1 hx))
    have hnon : 0 ≤ mass p E := integral_nonneg fun x ↦ abs_nonneg (p.eval x)
    change ‖mass p E‖ ≤ _ at h
    rwa [Real.norm_of_nonneg hnon,
      Measure.real, hE.2.2, ENNReal.toReal_ofReal hs.le] at h
  have hk : K = 1 + 8 * ((n : ℝ) + 1) / t := by
    dsimp [K, δ]
    field_simp
    ring
  change mass p E / mass p D ≤ _
  rw [← show t = 2 - s from rfl, ← hk]
  apply (div_le_iff₀ (mass_compl_pos hp hs₂ hE)).mpr
  exact hmass.trans_eq (by ring)

end OMA.S_mo_319193

open OMA.S_mo_319193 in
theorem OMA.solution : type_of% @OMA.S_mo_319193.main := by
  classical
  intro n s hs hs₂
  choose A hA using fun v : Coefficients n ↦ exists_mass_maximizer (polynomial n v) hs hs₂
  let S : Set (Coefficients n) := Metric.sphere 0 1
  have hS : S.Nonempty := by
    refine ⟨fun _ ↦ 1, ?_⟩
    simp [S]
  have hne {v : Coefficients n} (hv : v ∈ S) : polynomial n v ≠ 0 := by
    intro h
    have hv0 := (injective_ofFn (n + 1)) (show ofFn (n + 1) v = ofFn (n + 1) 0 by
      simpa [polynomial] using h)
    simp [S, hv0] at hv
  have htotal {v : Coefficients n} (hv : v ∈ S) : 0 < mass (polynomial n v) domain :=
    mass_pos (hne hv) Subset.rfl (by rw [domain_volume]; norm_num)
  -- The fraction of the total mass is an increasing function of the localization ratio.
  let F := fun v : Coefficients n ↦ mass (polynomial n v) (A v) / mass (polynomial n v) domain
  have hc : ContinuousOn F S :=
    (continuous_best_mass hA).continuousOn.div (continuous_mass Subset.rfl).continuousOn
      (fun _ hv ↦ (htotal hv).ne')
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0 : Coefficients n) 1).exists_isMaxOn hS hc
  refine ⟨ratio (polynomial n w) (A w),
    explicit_bound hs hs₂ (hA w).1 (hne hw) (polynomial_degree w), ?_,
    A w, polynomial n w, (hA w).1, hne hw, polynomial_degree w, rfl⟩
  intro E p hE hp hdeg
  refine ⟨mass_compl_pos hp hs₂ hE, ?_⟩
  let u : Coefficients n := toFn (n + 1) p
  have hpu : polynomial n u = p :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
  have hu : u ≠ 0 := by
    intro h
    exact hp (by simpa [h, polynomial] using hpu.symm)
  let v : Coefficients n := ‖u‖⁻¹ • u
  have hv : v ∈ S := by
    simp [S, v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hpv : polynomial n v = ‖u‖⁻¹ • p := by
    simpa only [polynomial, v, map_smul] using congrArg (‖u‖⁻¹ • ·) hpu
  rw [← ratio_smul p E (inv_ne_zero (norm_ne_zero_iff.mpr hu)), ← hpv]
  apply ratio_le_of_fraction_le hE (hA w).1 (mass_compl_pos (hne hv) hs₂ hE)
    (mass_compl_pos (hne hw) hs₂ (hA w).1) (htotal hv) (htotal hw)
  exact (div_le_div_of_nonneg_right ((hA v).2 E hE) (htotal hv).le).trans (hmax hv)

import OMAStatements.S_mo_413940

open MeasureTheory Set
open scoped ENNReal

namespace OMA.Baker

-- Both inverse branches swap coordinates and then compress horizontally.

open S_mo_413940

private noncomputable def branch (c : ℝ) (x : Plane) : Plane :=
  ((1 / 2 : ℝ) * x.2 + c, x.1)

private def strip (c : ℝ) : Set Plane :=
  Icc c (c + 1 / 2) ×ˢ Icc 0 1

private noncomputable def leftPart : Set Plane :=
  Ico 0 (1 / 2) ×ˢ Icc 0 1

private lemma cont_branch (c : ℝ) : Continuous (branch c) := by
  unfold branch
  fun_prop

private lemma inj_branch (c : ℝ) : Function.Injective (branch c) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (1 / 2 : ℝ) * x.2 + c = (1 / 2 : ℝ) * y.2 + c at h₁
  exact Prod.ext h₂ (by linarith)

private lemma image_branch (c : ℝ) : branch c '' S = strip c := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ⟨⟨by dsimp [branch]; linarith [hy₂.1],
      by dsimp [branch]; linarith [hy₂.2]⟩, hy₁⟩
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨(x.2, 2 * (x.1 - c)), ⟨hx₂, ⟨?_, ?_⟩⟩, ?_⟩
    · change 0 ≤ 2 * (x.1 - c)
      linarith [hx₁.1]
    · change 2 * (x.1 - c) ≤ 1
      linarith [hx₁.2]
    · exact Prod.ext (by dsimp [branch]; ring) rfl

private lemma left_subset : leftPart ⊆ S := by
  rintro x ⟨hx, hy⟩
  exact ⟨⟨hx.1, by linarith [hx.2]⟩, hy⟩

private lemma left_measurable : MeasurableSet leftPart :=
  measurableSet_Ico.prod measurableSet_Icc

private lemma closure_left : closure leftPart = strip 0 := by
  rw [leftPart, strip, closure_prod_eq, closure_Ico (by norm_num), isClosed_Icc.closure_eq,
    zero_add]

private lemma compl_left : S \ leftPart = strip (1/2) := by
  ext x
  simp only [S, leftPart, strip, mem_sdiff, mem_prod, mem_Icc, mem_Ico]
  constructor
  · rintro ⟨⟨⟨hx₀, hx₁⟩, hy⟩, h⟩
    exact ⟨⟨le_of_not_gt (fun hlt => h ⟨⟨hx₀, hlt⟩, hy⟩), by linarith⟩, hy⟩
  · rintro ⟨⟨hx₀, hx₁⟩, hy⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, hy⟩, fun h => (not_lt_of_ge hx₀) h.1.2⟩

private lemma closed_strip (c : ℝ) : IsClosed (strip c) :=
  isClosed_Icc.prod isClosed_Icc

private lemma volume_strip (c : ℝ) : volume (strip c) = 1 / 2 := by
  rw [strip, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rw [show c + 1 / 2 - c = (1 : ℝ) / 2 by ring]
  norm_num [ENNReal.ofReal_div_of_pos]

private lemma volume_square : volume S = 1 := by
  rw [S, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

private lemma map_volume_branch (c : ℝ) :
    (volume : Measure Plane).map (branch c) = (2 : ℝ≥0∞) • volume := by
  let a : ℝ → ℝ := fun t => (1 / 2 : ℝ) * t + c
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hA : (volume : Measure ℝ).map a = (2 : ℝ≥0∞) • volume := by
    have hmul : (volume : Measure ℝ).map ((1 / 2 : ℝ) * ·) = (2 : ℝ≥0∞) • volume := by
      rw [Real.map_volume_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      norm_num
    change (volume : Measure ℝ).map ((· + c) ∘ ((1 / 2 : ℝ) * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hmul, Measure.map_smul,
      map_add_right_eq_self]
  change (volume : Measure Plane).map (Prod.map a id ∘ Prod.swap) = _
  rw [← Measure.map_map (ha.prodMap measurable_id) measurable_swap,
    Measure.volume_eq_prod, Measure.prod_swap, ← Measure.map_prod_map _ _ ha measurable_id,
    Measure.map_id, hA, Measure.prod_smul_left]

private lemma map_square_branch (c : ℝ) :
    (volume.restrict S).map (branch c) = (2 : ℝ≥0∞) • volume.restrict (strip c) := by
  have hpre : branch c ⁻¹' strip c = S := by
    rw [← image_branch c, preimage_image_eq _ (inj_branch c)]
  rw [← hpre, ← Measure.restrict_map (cont_branch c).measurable (closed_strip c).measurableSet,
    map_volume_branch, Measure.restrict_smul]

private lemma split : Split leftPart (branch 0) (branch (1 / 2)) := by
  refine ⟨left_subset, left_measurable, (cont_branch _).continuousOn,
    (cont_branch _).continuousOn, (inj_branch _).injOn, (inj_branch _).injOn, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [closure_left, image_branch]
  · rw [compl_left, image_branch]
  · rw [closure_left, volume_strip]
  · rw [compl_left, (closed_strip _).closure_eq, volume_strip]
  · rw [closure_left, map_square_branch]
  · rw [compl_left, map_square_branch]

open Filter

private lemma square_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc

private lemma maps_left : MapsTo (branch 0) S S := by
  intro x hx
  have hi : branch 0 x ∈ strip 0 := image_branch 0 ▸ mem_image_of_mem _ hx
  exact ⟨⟨hi.1.1, by linarith [hi.1.2]⟩, hi.2⟩

private lemma maps_right : MapsTo (branch (1 / 2)) S S := by
  intro x hx
  have hi : branch (1 / 2) x ∈ S \ leftPart := by
    rw [compl_left, ← image_branch]
    exact mem_image_of_mem _ hx
  exact hi.1

private noncomputable def fold (f : Plane → ℝ) : Plane → ℝ :=
  step (branch 0) (branch (1 / 2)) f

private noncomputable def run (f : Plane → ℝ) (n : ℕ) : Plane → ℝ :=
  iter (fun _ => branch 0) (fun _ => branch (1 / 2)) f n

private lemma run_succ (f : Plane → ℝ) (n : ℕ) (x : Plane) :
    run f (n + 1) x = (run f n (branch 0 x) + run f n (branch (1 / 2) x)) / 2 := rfl

private lemma dist_double_branch (a b : ℝ) (x y : Plane) :
    dist (branch a (branch b x)) (branch a (branch b y)) = dist x y / 2 := by
  simp only [Prod.dist_eq, Real.dist_eq, branch]
  rw [show (1 / 2 : ℝ) * x.1 + a - ((1 / 2 : ℝ) * y.1 + a) = (x.1 - y.1) / 2 by ring,
    show (1 / 2 : ℝ) * x.2 + b - ((1 / 2 : ℝ) * y.2 + b) = (x.2 - y.2) / 2 by ring,
    abs_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]

private lemma dist_in_square {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ 1 := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  exact ⟨⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩,
    ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩⟩

private lemma abs_avg_sub_avg {a b c d e : ℝ}
    (h₁ : |a - c| ≤ e) (h₂ : |b - d| ≤ e) :
    |(a + b) / 2 - (c + d) / 2| ≤ e := by
  rw [abs_le] at h₁ h₂ ⊢
  exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

-- Two folds halve the distance between points evaluated along any matching pair of branches.
private lemma run_even_oscillation {f : Plane → ℝ} {δ e : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → |f x - f y| ≤ e)
    (k : ℕ) (x : Plane) (hx : x ∈ S) (y : Plane) (hy : y ∈ S)
    (hd : (1 / 2 : ℝ)^k * dist x y < δ) :
    |run f (2 * k) x - run f (2 * k) y| ≤ e := by
  induction k generalizing x y with
  | zero => exact h x hx y hy (by simpa using hd)
  | succ k ih =>
    have hdist (a b : ℝ) :
        (1 / 2 : ℝ)^k * dist (branch a (branch b x)) (branch a (branch b y)) < δ := by
      convert hd using 1
      rw [dist_double_branch, pow_succ]
      ring
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [run_succ]
    exact abs_avg_sub_avg
      (abs_avg_sub_avg
        (ih _ (maps_left (maps_left hx)) _ (maps_left (maps_left hy)) (hdist _ _))
        (ih _ (maps_right (maps_left hx)) _ (maps_right (maps_left hy)) (hdist _ _)))
      (abs_avg_sub_avg
        (ih _ (maps_left (maps_right hx)) _ (maps_left (maps_right hy)) (hdist _ _))
        (ih _ (maps_right (maps_right hx)) _ (maps_right (maps_right hy)) (hdist _ _)))

private lemma eventual_oscillation {f : Plane → ℝ} (hf : ContinuousOn f S)
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, ∀ y ∈ S, |run f n x - run f n y| ≤ e := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuousOn_iff.mp (square_compact.uniformContinuousOn_of_continuous hf) e he
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk⟩ := (hpow.eventually_lt_const hδ).exists
  refine ⟨2 * k, fun n hn => ?_⟩
  refine Nat.le_induction ?_ ?_ n hn
  · intro x hx y hy
    apply run_even_oscillation (fun a ha b hb hab => (Real.dist_eq _ _ ▸ h a ha b hb hab).le)
      k x hx y hy
    exact (mul_le_of_le_one_right (by positivity) (dist_in_square hx hy)).trans_lt hk
  · intro m _ ih x hx y hy
    rw [run_succ, run_succ]
    exact abs_avg_sub_avg
      (ih _ (maps_left hx) _ (maps_left hy))
      (ih _ (maps_right hx) _ (maps_right hy))

-- The shared edge has measure zero, so the two strip measures add to the square measure.
private lemma left_restrict :
    (volume : Measure Plane).restrict (strip 0) = volume.restrict leftPart := by
  apply Measure.restrict_congr_set
  simpa only [strip, leftPart, zero_add, Measure.volume_eq_prod] using
    (Measure.set_prod_ae_eq (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := (1 / 2 : ℝ))).symm
      (Filter.EventuallyEq.rfl : Icc (0 : ℝ) 1 =ᵐ[volume] Icc 0 1))

private lemma strip_add :
    (volume : Measure Plane).restrict (strip 0) + volume.restrict (strip (1 / 2)) =
      volume.restrict S := by
  rw [left_restrict, ← compl_left]
  simpa only [inter_eq_right.mpr left_subset] using
    (Measure.restrict_inter_add_sdiff (μ := (volume : Measure Plane)) S left_measurable)

private lemma cont_fold {f : Plane → ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fold f) S := by
  unfold fold step
  exact ((hf.comp (cont_branch _).continuousOn maps_left).add
    (hf.comp (cont_branch _).continuousOn maps_right)).div_const _

private lemma cont_run {f : Plane → ℝ} (hf : ContinuousOn f S) (n : ℕ) :
    ContinuousOn (run f n) S := by
  induction n with
  | zero => exact hf
  | succ n ih => exact cont_fold ih

private lemma integral_fold {f : Plane → ℝ} (hf : ContinuousOn f S) :
    (∫ z in S, fold f z) = ∫ z in S, f z := by
  have hS : IntegrableOn f S := hf.integrableOn_compact square_compact
  have hi (c : ℝ) (hc : MapsTo (branch c) S S) :
      Integrable f (volume.restrict (strip c)) :=
    Integrable.mono_measure hS <| Measure.restrict_mono (by
      rw [← image_branch]
      exact hc.image_subset) le_rfl
  have hcomp (c : ℝ) (hc : MapsTo (branch c) S S) :
      IntegrableOn (fun z => f (branch c z)) S :=
    (hf.comp (cont_branch c).continuousOn hc).integrableOn_compact square_compact
  have hm (c : ℝ) (hc : MapsTo (branch c) S S) :
      (∫ z in S, f (branch c z)) = 2 * ∫ z in strip c, f z := by
    have hmInt : Integrable f ((volume.restrict S).map (branch c)) := by
      rw [map_square_branch]
      exact (hi c hc).smul_measure (by simp)
    rw [← integral_map (cont_branch c).measurable.aemeasurable hmInt.aestronglyMeasurable,
      map_square_branch, integral_smul_measure]
    simp [smul_eq_mul]
  calc
    (∫ z in S, fold f z) = ((∫ z in S, f (branch 0 z)) +
        (∫ z in S, f (branch (1 / 2) z))) / 2 := by
      unfold fold step
      rw [integral_div, integral_add (hcomp _ maps_left) (hcomp _ maps_right)]
    _ = (∫ z in strip 0, f z) + (∫ z in strip (1 / 2), f z) := by
      rw [hm _ maps_left, hm _ maps_right]
      ring
    _ = ∫ z in S, f z := by
      rw [← integral_add_measure (hi _ maps_left) (hi _ maps_right), strip_add]

private lemma integral_run {f : Plane → ℝ} (hf : ContinuousOn f S) (n : ℕ) :
    (∫ z in S, run f n z) = ∫ z in S, f z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (integral_fold (cont_run hf n)).trans ih

private lemma uniform_run {f : Plane → ℝ} (hf : ContinuousOn f S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, |run f n x - ∫ z in S, f z| < ε := by
  obtain ⟨N, hN⟩ := eventual_oscillation hf (half_pos hε)
  refine ⟨N, fun n hn x hx => ?_⟩
  have : IsProbabilityMeasure ((volume : Measure Plane).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_square]⟩
  have hbound : ∀ᵐ y ∂(volume : Measure Plane).restrict S,
      ‖run f n x - run f n y‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem square_compact.measurableSet] with y hy
    exact Real.norm_eq_abs _ ▸ hN n hn x hx y hy
  have hb := norm_integral_le_of_norm_le_const hbound
  have hmass : ((volume : Measure Plane).restrict S).real univ = 1 := by
    simp [measureReal_def]
  rw [integral_sub (integrable_const _) ((cont_run hf n).integrableOn_compact square_compact),
    integral_const, hmass, one_smul, mul_one, integral_run hf n, Real.norm_eq_abs] at hb
  exact hb.trans_lt (half_lt_self hε)

end OMA.Baker

open OMA.Baker

theorem OMA.solution : type_of% @OMA.S_mo_413940.main := by
  refine ⟨fun _ => leftPart, fun _ => branch 0, fun _ => branch (1 / 2), fun _ => split, ?_⟩
  exact fun f hf ε hε => uniform_run hf ε hε

import OMAStatements.S_mo_342507

/-! Direct `Lp` norm bounds replace comparisons with constant functions. Clipping
contracts distance because minima and maxima with constants are 1-Lipschitz. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_342507

local instance : IsProbabilityMeasure intervalMeasure := by
  constructor
  simp [intervalMeasure, Real.volume_Icc]

namespace OMA.S_mo_342507

private noncomputable abbrev IntervalL2 := Lp ℝ 2 intervalMeasure

private noncomputable def inclLinear : IntervalL2 →ₗ[ℝ] IntervalL1 where
  toFun x := ⟨x.val, Lp.antitone (by norm_num) x.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def incl : IntervalL2 →L[ℝ] IntervalL1 :=
  inclLinear.mkContinuous 1 fun x => by
    have h : (inclLinear x : ℝ → ℝ) = x := rfl
    rw [one_mul, Lp.norm_def, Lp.norm_def, h]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.memLp x).1)

private theorem dist_bdd {f : ℕ → IntervalL1} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M)
    (g : IntervalL1) : IsBoundedUnder (· ≤ ·) atTop (fun n => dist g (f n)) := by
  refine ⟨‖g‖ + M, ?_⟩
  change ∀ᶠ n : ℕ in atTop, dist g (f n) ≤ ‖g‖ + M
  exact Eventually.of_forall fun n =>
    (dist_le_norm_add_norm _ _).trans (add_le_add_right (hf n) _)

private theorem dist_cobdd (f : ℕ → IntervalL1) (g : IntervalL1) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n => dist g (f n)) := by
  refine IsBoundedUnder.isCoboundedUnder_le ⟨0, ?_⟩
  change ∀ᶠ n : ℕ in atTop, 0 ≤ dist g (f n)
  exact Eventually.of_forall fun _ => dist_nonneg

private theorem eventually_cost_lt {f : ℕ → IntervalL1} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (g : IntervalL1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, dist g (f n) < asymptoticDistance f g + ε :=
  eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) (dist_bdd hf g)

private theorem costContinuous {f : ℕ → IntervalL1} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) : Continuous (asymptoticDistance f) := by
  have step (g h : IntervalL1) :
      asymptoticDistance f g ≤ asymptoticDistance f h + dist g h := by
    apply le_of_forall_pos_le_add
    intro ε hε
    apply limsup_le_of_le (dist_cobdd f g)
    filter_upwards [eventually_cost_lt hf h hε] with n hn
    linarith [dist_triangle g h (f n)]
  apply (show LipschitzWith 1 (asymptoticDistance f) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro g h
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · linarith [step h g, dist_comm h g]
  · linarith [step g h]

private theorem costConvex {f : ℕ → IntervalL1} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) : ConvexOn ℝ univ (asymptoticDistance f) := by
  refine ⟨convex_univ, ?_⟩
  intro g _ h _ a b ha hb hab
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (dist_cobdd f _)
  filter_upwards [eventually_cost_lt hf g hε, eventually_cost_lt hf h hε] with n hgn hhn
  calc
    dist (a • g + b • h) (f n) ≤ a * dist g (f n) + b * dist h (f n) :=
      (convexOn_univ_dist (f n)).2 (mem_univ g) (mem_univ h) ha hb hab
    _ ≤ a • asymptoticDistance f g + b • asymptoticDistance f h + ε := by
      calc
        _ ≤ a * (asymptoticDistance f g + ε) + b * (asymptoticDistance f h + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hgn.le ha) (mul_le_mul_of_nonneg_left hhn.le hb)
        _ = _ := by simp only [smul_eq_mul]; rw [mul_add, mul_add]; linear_combination ε * hab

private theorem reflexiveHilbert {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  let R := InnerProductSpace.toDual ℝ E
  intro f
  let f' : StrongDual ℝ E := f.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨u, hu⟩ := R.surjective f'
  refine ⟨u, ?_⟩
  ext g
  obtain ⟨v, rfl⟩ := R.surjective g
  have hh := congrArg (fun k : StrongDual ℝ E => k v) hu
  change inner ℝ u v = f (R v) at hh
  change inner ℝ v u = f (R v)
  rwa [real_inner_comm]

private theorem weakClosed {S : Set IntervalL2} (h₁ : IsClosed S) (h₂ : Convex ℝ S) :
    IsClosed (toWeakSpace ℝ IntervalL2 '' S) := by
  have he := h₂.toWeakSpace_closure ℝ
  rw [h₁.closure_eq] at he
  rw [he]
  exact isClosed_closure

private theorem weakCompactBall (M : ℝ) :
    IsCompact (toWeakSpace ℝ IntervalL2 '' Metric.closedBall 0 M) := by
  let W := toWeakSpace ℝ IntervalL2
  have hSurj : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ IntervalL2) := by
    intro f
    obtain ⟨g, hg⟩ := reflexiveHilbert (show StrongDual ℝ (StrongDual ℝ IntervalL2) from f)
    exact ⟨W g, hg⟩
  have hb : Bornology.IsBounded (W ⁻¹' (W '' Metric.closedBall 0 M)) := by
    rw [Set.preimage_image_eq _ W.injective]
    exact Metric.isBounded_closedBall
  have hc := NormedSpace.isCompact_closure_of_isBounded ℝ IntervalL2 _ hb
    (Set.range_eq_univ.mpr hSurj ▸ Set.subset_univ _)
  rwa [(weakClosed Metric.isClosed_closedBall (convex_closedBall 0 M)).closure_eq] at hc

private theorem clip_exists {f : ℕ → IntervalL1} {M : ℝ} (hM : 0 < M)
    (hf : ∀ n, ∀ᵐ x ∂intervalMeasure, |f n x| < M) (h : IntervalL1) :
    ∃ g : IntervalL2, ‖g‖ ≤ M ∧ ∀ n, dist (incl g) (f n) ≤ dist h (f n) := by
  let v : ℝ → ℝ := fun x => max (-M) (min M (h x))
  have hbound (x : ℝ) : ‖v x‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hv : MemLp v 2 intervalMeasure := by
    apply MemLp.of_bound (C := M) ?_ (ae_of_all _ hbound)
    exact (measurable_const.max (measurable_const.min (Lp.stronglyMeasurable h).measurable)).aestronglyMeasurable
  let g := hv.toLp v
  have hgv : (g : ℝ → ℝ) =ᵐ[intervalMeasure] v := hv.coeFn_toLp
  have hg : ‖g‖ ≤ M := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f := g) hM.le
      (hgv.mono fun x hx => by simpa [hx] using hbound x)
  refine ⟨g, hg, fun n => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (incl g) (f n), Lp.coeFn_sub h (f n), hgv, hf n] with x h₁ h₂ h₃ h₄
  have hgx : incl g x = g x := rfl
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hgx, h₃, Real.norm_eq_abs, Real.norm_eq_abs]
  have hh := abs_lt.mp h₄
  simpa [v, Real.dist_eq, min_eq_right hh.2.le, max_eq_right hh.1.le] using
    ((LipschitzWith.id.const_min M).const_max (-M)).dist_le_mul (h x) (f n x)

end OMA.S_mo_342507

theorem OMA.solution : type_of% @OMA.S_mo_342507.main := by
  intro f _ ⟨M, hM, hf⟩
  have hf₁ (n : ℕ) : ‖f n‖ ≤ M := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f := f n) hM.le
      ((hf n).mono fun x hx => by simpa [Real.norm_eq_abs] using hx.le)
  let W := toWeakSpace ℝ IntervalL2
  let S := W '' Metric.closedBall 0 M
  let F : IntervalL2 → ℝ := asymptoticDistance f ∘ incl
  have hF : Continuous F := (costContinuous hf₁).comp incl.continuous
  have hFc : ConvexOn ℝ univ F := by
    simpa [F] using (costConvex hf₁).comp_linearMap incl.toLinearMap
  have hLSC : LowerSemicontinuous (F ∘ W.symm) := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun t => ?_
    have he : (F ∘ W.symm) ⁻¹' Set.Iic t = W '' {g | F g ≤ t} := by
      ext w
      constructor
      · intro hw
        exact ⟨W.symm w, hw, W.apply_symm_apply w⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [he]
    exact weakClosed (isClosed_le hF continuous_const) (by simpa using hFc.convex_le t)
  have hne : S.Nonempty :=
    ⟨W 0, ⟨0, Metric.mem_closedBall_self hM.le, rfl⟩⟩
  obtain ⟨w, hw, hmin⟩ := (hLSC.lowerSemicontinuousOn S).exists_isMinOn hne (weakCompactBall M)
  refine ⟨incl (W.symm w), fun h => ?_⟩
  obtain ⟨g, hg, hclip⟩ := clip_exists hM hf h
  have hgw : W g ∈ S := ⟨g, by simpa [Metric.mem_closedBall, dist_zero_right] using hg, rfl⟩
  refine (show F (W.symm w) ≤ F g from by simpa using hmin hgw).trans ?_
  exact limsup_le_limsup (Eventually.of_forall hclip) (dist_cobdd f _) (dist_bdd hf₁ _)

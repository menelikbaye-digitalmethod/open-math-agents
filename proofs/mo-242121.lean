import OMAStatements.S_mo_242121

open Filter MeasureTheory Set
open scoped Topology

namespace VarifoldAux

open OMA.S_mo_242121

lemma compact_normalSphere : IsCompact normalSphere := by
  have hc : IsClosed normalSphere := by
    change IsClosed {p : Position | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 = 1}
    apply isClosed_eq _ continuous_const
    fun_prop
  refine (isCompact_closedBall (0 : Position) 1).of_isClosed_subset hc ?_
  intro p hp
  change p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 = 1 at hp
  have hx : |p.1.1| ≤ 1 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1.2, sq_nonneg p.2]) (by norm_num)
  have hy : |p.1.2| ≤ 1 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.2]) (by norm_num)
  have hz : |p.2| ≤ 1 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]) (by norm_num)
  simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    using And.intro (And.intro hx hy) hz

noncomputable def bump {E : Type} [Norm E] (x : E) : ℝ :=
  max (1 - ‖x‖) 0

lemma continuous_bump {E : Type} [SeminormedAddGroup E] : Continuous (bump : E → ℝ) := by
  unfold bump
  fun_prop

lemma bump_nonneg {E : Type} [Norm E] (x : E) : 0 ≤ bump x := le_max_right _ _

lemma bump_le_one {E : Type} [SeminormedAddGroup E] (x : E) : bump x ≤ 1 := by
  unfold bump
  exact max_le (by linarith [norm_nonneg x]) (by norm_num)

lemma bump_vanish {E : Type} [SeminormedAddGroup E] {x : E} (h : 1 ≤ ‖x‖) : bump x = 0 :=
  max_eq_right (by linarith)

noncomputable def test (q : Position × UnitNormal) : ℝ :=
  bump q.1.1 * bump q.1.2 * |q.2.val.2|

lemma test_continuous : Continuous test := by
  have hnormal : Continuous (fun q : Position × UnitNormal => q.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_bump.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_bump.comp (continuous_snd.comp continuous_fst))).mul hnormal.abs

lemma test_compact : HasCompactSupport test := by
  have : CompactSpace UnitNormal := isCompact_iff_compactSpace.mp compact_normalSphere
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Position) 1).prod (isCompact_univ : IsCompact (univ : Set UnitNormal)))
  intro q hq
  refine ⟨?_, mem_univ _⟩
  have hn : test q ≠ 0 := hq
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · by_contra! h
    apply hn
    simp [test, bump_vanish h.le]
  · by_contra! h
    apply hn
    simp [test, bump_vanish h.le]

lemma test_even (p : Position) (u : UnitNormal) : test (p, opposite u) = test (p, u) := by
  change bump p.1 * bump p.2 * |-(u.val.2)| = _
  rw [abs_neg]
  rfl

lemma plane_test : planeIntegral test = ∫ x : Base, bump x := by
  unfold planeIntegral
  congr 1
  funext x
  change bump x * bump (0 : ℝ) * |(1 : ℝ)| = bump x
  norm_num [show bump (0 : ℝ) = 1 by norm_num [bump]]

lemma graph_test (f : Base → ℝ) : graphIntegral f test =
    ∫ x : Base, bump x * bump (f x) := by
  unfold graphIntegral
  congr 1
  funext x
  let a := slopeX f x
  let b := slopeY f x
  have hj : 0 < areaFactor a b := by
    unfold areaFactor
    positivity
  change bump x * bump (f x) * |1 / areaFactor a b| * areaFactor a b = _
  rw [abs_of_pos (one_div_pos.2 hj), mul_assoc, one_div_mul_cancel hj.ne', mul_one]

lemma bump_compact : HasCompactSupport (bump : Base → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Base) 1)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hn
  exact hx (bump_vanish hn.le)

end VarifoldAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242121.main) := by
  open OMA.S_mo_242121 VarifoldAux in
  rintro ⟨f, _, hlim⟩
  specialize hlim test test_continuous test_compact test_even
  rw [plane_test] at hlim
  have hpos : 0 < ∫ x : Base, bump x :=
    continuous_bump.integral_pos_of_hasCompactSupport_nonneg_nonzero bump_compact
      bump_nonneg (x := (0 : Base)) (by norm_num [bump])
  have hbound (n : ℕ) : graphIntegral (f n) test ≤ ∫ x : Base, bump x := by
    rw [graph_test]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (bump_nonneg x) (bump_nonneg (f n x)))
      (continuous_bump.integrable_of_hasCompactSupport bump_compact) ?_
    exact Eventually.of_forall fun x => mul_le_of_le_one_right (bump_nonneg x) (bump_le_one (f n x))
  have hle := le_of_tendsto' hlim hbound
  linarith

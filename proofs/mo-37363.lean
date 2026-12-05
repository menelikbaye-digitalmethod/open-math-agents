import OMAStatements.S_mo_37363

/-!
The statement is false. Take `q x = min 1 |x|`, the target `g = (1, 0, 0, ...)` and the kernel
`f x = (1 - q x, q x, 0, 0, ...)`. For every probability measure `μ` the cost is `2 ∫ q dμ`.

* If `μ` is absolutely continuous then `μ {0} = 0`, so `q > 0` almost everywhere and the cost is
  positive.
* The normalized Lebesgue measure on `[0, δ]` has cost at most `2 δ`.

So no absolutely continuous probability measure minimizes the cost: take `δ` equal to a quarter
of the cost of the candidate.
-/

open MeasureTheory
open OMA.S_mo_37363

namespace MO37363

/-- The second coordinate of the kernel. -/
noncomputable def q (x : ℝ) : ℝ := min 1 |x|

theorem q_nonneg (x : ℝ) : 0 ≤ q x := le_min zero_le_one (abs_nonneg x)

theorem q_le_one (x : ℝ) : q x ≤ 1 := min_le_left _ _

theorem q_cont : Continuous q := continuous_const.min continuous_abs

theorem q_pos {x : ℝ} (hx : x ≠ 0) : 0 < q x := lt_min one_pos (abs_pos.mpr hx)

theorem q_zero : q 0 = 0 := by
  unfold q
  rw [abs_zero]
  exact min_eq_right zero_le_one

theorem q_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable q μ := by
  refine Integrable.mono' (integrable_const 1) q_cont.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg x)]
  exact q_le_one x

/-- The kernel. -/
noncomputable def f (x : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 - q x else if n = 1 then q x else 0

/-- The target. -/
def g (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem g_prob : IsProbSeq g := by
  refine ⟨fun n => ?_, ?_⟩
  · unfold g
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  · exact tsum_ite_eq 0 (fun _ => (1 : ℝ))

theorem f_zero (x : ℝ) : f x 0 = 1 - q x := by
  unfold f
  rw [if_pos rfl]

theorem f_one (x : ℝ) : f x 1 = q x := by
  unfold f
  rw [if_neg one_ne_zero, if_pos rfl]

theorem f_big (x : ℝ) {n : ℕ} (hn : 2 ≤ n) : f x n = 0 := by
  unfold f
  rw [if_neg (by omega), if_neg (by omega)]

theorem f_prob (x : ℝ) : IsProbSeq (f x) := by
  refine ⟨fun n => ?_, ?_⟩
  · unfold f
    split_ifs
    · linarith [q_le_one x]
    · exact q_nonneg x
    · exact le_refl 0
  · have h : ∀ n ∉ Finset.range 2, f x n = 0 := by
      intro n hn
      exact f_big x (by have := Finset.mem_range.not.mp hn; omega)
    rw [tsum_eq_sum h, Finset.sum_range_succ, Finset.sum_range_one, f_zero, f_one]
    ring

theorem f_cont (n : ℕ) : Continuous fun x => f x n := by
  unfold f
  split_ifs
  · exact continuous_const.sub q_cont
  · exact q_cont
  · exact continuous_const

theorem cost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cost g f μ = 2 * ∫ x, q x ∂μ := by
  have hq : Integrable q μ := q_integrable μ
  have hF : 0 ≤ ∫ x, q x ∂μ := integral_nonneg q_nonneg
  have m0 : mixed f μ 0 = 1 - ∫ x, q x ∂μ := by
    show ∫ x, f x 0 ∂μ = _
    have e : (fun x => f x 0) = fun x => 1 - q x := funext f_zero
    rw [e, integral_sub (integrable_const 1) hq]
    simp
  have m1 : mixed f μ 1 = ∫ x, q x ∂μ := by
    show ∫ x, f x 1 ∂μ = _
    have e : (fun x => f x 1) = q := funext f_one
    rw [e]
  have mn : ∀ n ∉ Finset.range 2, |g n - mixed f μ n| = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by have := Finset.mem_range.not.mp hn; omega
    have e : mixed f μ n = 0 := by
      show ∫ x, f x n ∂μ = 0
      have e : (fun x => f x n) = fun _ => (0 : ℝ) := funext fun x => f_big x hn2
      rw [e, integral_zero]
    have eg : g n = 0 := by
      unfold g
      rw [if_neg (by omega)]
    rw [e, eg, sub_zero, abs_zero]
  have g0 : g 0 = 1 := by
    unfold g
    rw [if_pos rfl]
  have g1 : g 1 = 0 := by
    unfold g
    rw [if_neg one_ne_zero]
  unfold cost
  rw [tsum_eq_sum mn, Finset.sum_range_succ, Finset.sum_range_one, m0, m1, g0, g1,
    sub_sub_cancel, zero_sub, abs_neg, abs_of_nonneg hF]
  ring

/-- The competitor: normalized Lebesgue measure on `[0, δ]`. -/
noncomputable def nu (δ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal δ)⁻¹ • volume.restrict (Set.Icc 0 δ)

theorem nu_prob {δ : ℝ} (hδ : 0 < δ) : IsProbabilityMeasure (nu δ) := by
  constructor
  show ((ENNReal.ofReal δ)⁻¹ • volume.restrict (Set.Icc 0 δ)) Set.univ = 1
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top

theorem nu_ac (δ : ℝ) : nu δ ≪ volume := by
  intro s hs
  show ((ENNReal.ofReal δ)⁻¹ • volume.restrict (Set.Icc 0 δ)) s = 0
  have h0 : volume.restrict (Set.Icc 0 δ) s = 0 :=
    le_antisymm ((Measure.le_iff'.mp Measure.restrict_le_self s).trans hs.le) bot_le
  rw [Measure.smul_apply, h0, smul_zero]

theorem nu_int {δ : ℝ} (hδ : 0 < δ) : ∫ x, q x ∂(nu δ) ≤ δ := by
  have _ : IsProbabilityMeasure (nu δ) := nu_prob hδ
  have hae : ∀ᵐ x ∂(nu δ), q x ≤ δ := by
    refine Measure.ae_smul_measure (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_) _
    refine (min_le_right _ _).trans ?_
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have h := integral_mono_ae (q_integrable (nu δ)) (integrable_const δ) hae
  have e : ∫ _x : ℝ, δ ∂(nu δ) = δ := by simp
  rw [e] at h
  exact h

end MO37363

open MO37363 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro H
  obtain ⟨μ, hμ, hac, hmin⟩ := H g f g_prob f_prob f_cont
  have _ : IsProbabilityMeasure μ := hμ
  have hq : Integrable q μ := q_integrable μ
  have hFpos : 0 < ∫ x, q x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg q_nonneg hq]
    have hsupp : Function.support q = {0}ᶜ := by
      ext x
      rw [Function.mem_support, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro h hx
        rw [hx] at h
        exact h q_zero
      · intro hx
        exact (q_pos hx).ne'
    rw [hsupp, measure_compl (measurableSet_singleton 0) (measure_ne_top μ _), measure_univ,
      hac Real.volume_singleton, tsub_zero]
    exact one_pos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (∫ x, q x ∂μ) / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    positivity
  have _ : IsProbabilityMeasure (nu δ) := nu_prob hδ
  have h1 := hmin (nu δ) (nu_prob hδ) (nu_ac δ)
  rw [cost_eq μ, cost_eq (nu δ)] at h1
  have h2 := nu_int hδ
  linarith

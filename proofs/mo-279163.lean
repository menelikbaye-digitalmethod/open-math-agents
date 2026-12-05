import OMAStatements.S_mo_279163

open Filter
open scoped OnePoint Topology

namespace NormingCounterexample

open OMA.S_mo_279163 (gauge)

private abbrev Head := BoundedContinuousFunction ℕ ℝ
private abbrev Tail := BoundedContinuousFunction (OnePoint ℕ × ℕ) ℝ
private abbrev F := Head × Tail

private noncomputable def weight : Head :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n : ℕ => 1 / ((n : ℝ) + 1)) 1
    (fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).2 (by simp))

private lemma weight_apply (n : ℕ) : weight n = 1 / ((n : ℝ) + 1) := rfl

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  rw [weight_apply]
  positivity

private lemma weight_le_one (n : ℕ) : weight n ≤ 1 := by
  rw [weight_apply, div_le_iff₀ (by positivity)]
  simp

-- The cutoff vanishes on the initial segment and still takes the value h at infinity.
private noncomputable def cutoff (k : ℕ) (h : Head) : Tail :=
  let mask : C(OnePoint ℕ, ℝ) := OnePoint.continuousMapMkNat (fun j => if k ≤ j then 1 else 0) 1 (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    simp [hj])
  (BoundedContinuousFunction.mkOfCompact mask).compContinuous ⟨Prod.fst, continuous_fst⟩ *
    h.compContinuous ⟨Prod.snd, continuous_snd⟩

private lemma cutoff_coe (k j n : ℕ) (h : Head) :
    cutoff k h ((j : OnePoint ℕ), n) = if k ≤ j then h n else 0 := by
  change (if k ≤ j then (1 : ℝ) else 0) * h n = _
  split_ifs <;> simp

private lemma cutoff_infty (k n : ℕ) (h : Head) : cutoff k h (∞, n) = h n :=
  one_mul (h n)

private lemma norm_cutoff_le (k : ℕ) (h : Head) : ‖cutoff k h‖ ≤ ‖h‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.2
  rintro ⟨j, n⟩
  induction j using OnePoint.rec with
  | infty => simpa only [cutoff_infty] using h.norm_coe_le_norm n
  | coe j =>
    rw [cutoff_coe]
    split_ifs
    · exact h.norm_coe_le_norm n
    · simpa only [norm_zero] using norm_nonneg h

-- A functional evaluates a head as it evaluates the corresponding weighted cutoff tails.
private noncomputable def E : Submodule ℝ (F →L[ℝ] ℝ) where
  carrier := {e | ∀ h : Head, ∀ᶠ k in atTop, e (h, 0) = e (0, cutoff k (weight * h))}
  zero_mem' := by simp
  add_mem' := by
    intro e f he hf h
    filter_upwards [he h, hf h] with k hk hl
    simp [hk, hl]
  smul_mem' := by
    intro c e he h
    filter_upwards [he h] with k hk
    simp [hk]

private noncomputable def probe (j : OnePoint ℕ) (n : ℕ) : F →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (j, n)).comp (ContinuousLinearMap.snd ℝ Head Tail)

private noncomputable def linked (n : ℕ) : F →L[ℝ] ℝ :=
  weight n • (BoundedContinuousFunction.evalCLM ℝ n).comp
    (ContinuousLinearMap.fst ℝ Head Tail) + probe ∞ n

private lemma probe_apply (j : OnePoint ℕ) (n : ℕ) (x : F) : probe j n x = x.2 (j, n) := rfl

private lemma linked_apply (n : ℕ) (x : F) :
    linked n x = (weight * x.1) n + x.2 (∞, n) := rfl

private lemma probe_mem (j n : ℕ) : probe (j : OnePoint ℕ) n ∈ E := by
  intro h
  filter_upwards [eventually_gt_atTop j] with k hk
  simp [probe_apply, cutoff_coe, not_le.mpr hk]

private lemma linked_mem (n : ℕ) : linked n ∈ E := by
  intro h
  exact Eventually.of_forall fun k => by simp [linked_apply, cutoff_infty]

private lemma norm_probe_le (j : OnePoint ℕ) (n : ℕ) : ‖probe j n‖ ≤ 1 := by
  refine (probe j n).opNorm_le_bound zero_le_one fun x => ?_
  rw [probe_apply, one_mul]
  exact (x.2.norm_coe_le_norm (j, n)).trans (norm_snd_le x)

private lemma norm_weighted_apply (h : Head) (n : ℕ) :
    ‖(weight * h) n‖ = weight n * ‖h n‖ := by
  rw [BoundedContinuousFunction.mul_apply, norm_mul, Real.norm_eq_abs (weight n),
    abs_of_pos (weight_pos n)]

private lemma norm_linked_le (n : ℕ) : ‖linked n‖ ≤ 2 := by
  refine (linked n).opNorm_le_bound zero_le_two fun x => ?_
  have hhead : ‖(weight * x.1) n‖ ≤ ‖x‖ := by
    rw [norm_weighted_apply]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one n)).trans
      ((x.1.norm_coe_le_norm n).trans (norm_fst_le x))
  have htail : ‖x.2 (∞, n)‖ ≤ ‖x‖ :=
    (x.2.norm_coe_le_norm (∞, n)).trans (norm_snd_le x)
  rw [linked_apply, two_mul]
  exact (norm_add_le _ _).trans (add_le_add hhead htail)

private lemma gauge_nonneg (x : F) : 0 ≤ gauge E x := by
  apply Real.sSup_nonneg
  rintro _ ⟨e, _, _, rfl⟩
  positivity

private lemma norm_apply_le_gauge {e : F →L[ℝ] ℝ} (he : e ∈ E) (x : F) :
    ‖e x‖ ≤ ‖e‖ * gauge E x := by
  by_cases hne : e = 0
  · simp [hne, ContinuousLinearMap.opNorm_zero]
  have hb : BddAbove {t : ℝ | ∃ f : F →L[ℝ] ℝ, f ∈ E ∧ f ≠ 0 ∧
      t = ‖f x‖ / ‖f‖} := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨f, _, hf, rfl⟩
    have hfpos : 0 < ‖f‖ := (norm_pos_iff (a := f)).2 hf
    exact (div_le_iff₀ hfpos).2 (by simpa only [mul_comm] using f.le_opNorm x)
  have hr : ‖e x‖ / ‖e‖ ≤ gauge E x := le_csSup hb ⟨e, he, hne, rfl⟩
  have hepos : 0 < ‖e‖ := (norm_pos_iff (a := e)).2 hne
  simpa only [mul_comm] using (div_le_iff₀ hepos).1 hr

-- The weighted cutoff bounds the contribution of the head to every normalized functional.
private lemma gauge_le (x : F) : gauge E x ≤ ‖weight * x.1‖ + ‖x.2‖ := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨e, he, hne, rfl⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (he x.1)
  have hhead : ‖e (x.1, 0)‖ ≤ ‖e‖ * ‖weight * x.1‖ := by
    rw [hk k le_rfl]
    exact (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by simpa using norm_cutoff_le k (weight * x.1)) (norm_nonneg _))
  have htail : ‖e (0, x.2)‖ ≤ ‖e‖ * ‖x.2‖ := by simpa using e.le_opNorm (0, x.2)
  apply (div_le_iff₀ (norm_pos_iff.mpr hne)).2
  calc
    ‖e x‖ = ‖e (x.1, 0) + e (0, x.2)‖ := by rw [← map_add]; simp
    _ ≤ ‖e (x.1, 0)‖ + ‖e (0, x.2)‖ := norm_add_le _ _
    _ ≤ ‖e‖ * ‖weight * x.1‖ + ‖e‖ * ‖x.2‖ := add_le_add hhead htail
    _ = (‖weight * x.1‖ + ‖x.2‖) * ‖e‖ := by rw [add_mul, mul_comm ‖e‖, mul_comm ‖e‖]

-- The finite tail evaluations control the whole tail by continuity at infinity.
private lemma norm_tail_le_gauge (x : F) : ‖x.2‖ ≤ gauge E x := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.2
  rintro ⟨j, n⟩
  refine OnePoint.denseRange_coe.induction_on (p := fun j => ‖x.2 (j, n)‖ ≤ gauge E x)
    j (isClosed_le (x.2.continuous.comp (continuous_id.prodMk continuous_const)).norm
      continuous_const) ?_
  intro k
  exact (norm_apply_le_gauge (probe_mem k n) x).trans
    (mul_le_of_le_one_left (gauge_nonneg x) (norm_probe_le k n))

private lemma norm_weighted_head_le_gauge (x : F) : ‖weight * x.1‖ ≤ 3 * gauge E x := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.2
  intro n
  have hlinked : ‖linked n x‖ ≤ 2 * gauge E x :=
    (norm_apply_le_gauge (linked_mem n) x).trans
      (mul_le_mul_of_nonneg_right (norm_linked_le n) (gauge_nonneg x))
  have htail : ‖x.2 (∞, n)‖ ≤ gauge E x :=
    (x.2.norm_coe_le_norm (∞, n)).trans (norm_tail_le_gauge x)
  calc
    ‖(weight * x.1) n‖ = ‖linked n x - x.2 (∞, n)‖ := by rw [linked_apply, add_sub_cancel_right]
    _ ≤ ‖linked n x‖ + ‖x.2 (∞, n)‖ := norm_sub_le _ _
    _ ≤ 2 * gauge E x + gauge E x := add_le_add hlinked htail
    _ = 3 * gauge E x := by ring

private noncomputable def weighted (x : F) : F := (weight * x.1, x.2)

private lemma weighted_sub (x y : F) : weighted (x - y) = weighted x - weighted y :=
  Prod.ext (mul_sub _ _ _) rfl

private lemma weighted_injective : Function.Injective weighted := by
  intro x y heq
  apply Prod.ext
  · ext n
    have hn := congrArg (fun z : F => z.1 n) heq
    change weight n * x.1 n = weight n * y.1 n at hn
    exact mul_left_cancel₀ (weight_pos n).ne' hn
  · have hs := congrArg (fun z : F => z.2) heq
    exact hs

private lemma norm_weighted_le (x : F) : ‖weighted x‖ ≤ 3 * gauge E x :=
  norm_prod_le_iff.2 ⟨norm_weighted_head_le_gauge x, (norm_tail_le_gauge x).trans (by
    linarith [gauge_nonneg x])⟩

private lemma gauge_le_norm_weighted (x : F) : gauge E x ≤ 2 * ‖weighted x‖ := by
  rw [two_mul]
  exact (gauge_le x).trans (add_le_add (norm_fst_le (weighted x)) (norm_snd_le (weighted x)))

private lemma separates (x : F) (h : ∀ e : F →L[ℝ] ℝ, e ∈ E → e x = 0) : x = 0 := by
  have hg : gauge E x ≤ 0 := by
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨e, he, _, rfl⟩
    simp [h e he]
  have hw : weighted x = 0 := norm_le_zero_iff.1 ((norm_weighted_le x).trans (by linarith))
  apply weighted_injective
  simpa [weighted] using hw

-- In the weighted coordinates the unit ball has the closed constraints |h n| ≤ weight n
-- and ‖t‖ ≤ 1, so a norm limit can be turned back into a vector of the original ball.
private lemma complete_ball (u : ℕ → F) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ,
      N ≤ i → N ≤ j → gauge E (u i - u j) < ε) :
    ∃ x : F, ‖x‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i : ℕ,
      N ≤ i → gauge E (u i - x) < ε := by
  have hc' : CauchySeq (fun i => weighted (u i)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ← weighted_sub]
    exact (norm_weighted_le (u i - u j)).trans_lt (by linarith [hN i j hi hj])
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc'
  have htail : ‖y.2‖ ≤ 1 := by
    have ht := (continuous_snd.tendsto y).comp hy
    exact le_of_tendsto' ht.norm fun i => (norm_snd_le (u i)).trans (hu i)
  have hhead (n : ℕ) : ‖y.1 n‖ ≤ weight n := by
    have hcont : Continuous fun z : F => z.1 n :=
      (BoundedContinuousFunction.evalCLM ℝ n).continuous.comp continuous_fst
    apply le_of_tendsto' ((hcont.tendsto y).comp hy).norm
    intro i
    change ‖(weight * (u i).1) n‖ ≤ weight n
    rw [norm_weighted_apply]
    exact mul_le_of_le_one_right (weight_pos n).le
      (((u i).1.norm_coe_le_norm n).trans ((norm_fst_le (u i)).trans (hu i)))
  have hh (n : ℕ) : ‖y.1 n / weight n‖ ≤ 1 := by
    rw [norm_div, Real.norm_eq_abs (weight n), abs_of_pos (weight_pos n),
      div_le_iff₀ (weight_pos n), one_mul]
    exact hhead n
  let h : Head := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => y.1 n / weight n) 1 hh
  let x : F := (h, y.2)
  have hx : weighted x = y := by
    apply Prod.ext
    · ext n
      change weight n * (y.1 n / weight n) = y.1 n
      rw [mul_comm, div_mul_cancel₀ _ (weight_pos n).ne']
    · rfl
  refine ⟨x, norm_prod_le_iff.2 ⟨BoundedContinuousFunction.norm_le_of_nonempty.2 hh, htail⟩, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (ε / 2) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have hdist := hN i hi
  rw [dist_eq_norm, ← hx, ← weighted_sub] at hdist
  exact (gauge_le_norm_weighted (u i - x)).trans_lt (by linarith)

private lemma not_norming : ¬ ∃ r : ℝ, 0 < r ∧ ∀ x : F, r * ‖x‖ ≤ gauge E x := by
  rintro ⟨r, hr, lower⟩
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (1 / r)
  have hweight : weight n < r := by
    rw [weight_apply, one_div_lt (by positivity) hr]
    linarith
  let h : Head := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => if j = n then 1 else 0) 1 (by intro j; split_ifs <;> simp)
  let x : F := (h, 0)
  have hn : h n = 1 := by simp [h]
  have hnorm : 1 ≤ ‖x‖ := by
    simpa [hn] using (h.norm_coe_le_norm n).trans (norm_fst_le x)
  have hweighted : ‖weight * h‖ ≤ weight n := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.2
    intro j
    rw [norm_weighted_apply]
    by_cases hj : j = n
    · subst j
      simp [hn]
    · simp [h, hj, (weight_pos n).le]
  apply (not_lt_of_ge ?_) hweight
  calc
    r ≤ r * ‖x‖ := le_mul_of_one_le_right hr.le hnorm
    _ ≤ gauge E x := lower x
    _ ≤ ‖weight * h‖ + ‖(0 : Tail)‖ := gauge_le x
    _ ≤ weight n := by simpa using hweighted

end NormingCounterexample

open NormingCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_279163.main := by
  intro h
  exact not_norming (h ℝ F E separates complete_ball)

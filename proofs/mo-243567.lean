import OMAStatements.S_mo_243567

-- Credit: @menelikbaye-digitalmethod

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  let B (R n : ℕ) : Set (ℕ → ℝ) :=
    {y | ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ)}
  have hm (R n : ℕ) : MeasurableSet (B R n) := by
    apply measurableSet_le _ measurable_const
    exact Finset.measurable_fun_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2)
  have hset : {y : ℕ → ℝ | Summable (fun i => (y i)^2)} =
      ⋃ R : ℕ, ⋂ n : ℕ, B R n := by
    ext y
    simp only [Set.mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hy
      obtain ⟨R, hR⟩ := exists_nat_ge (∑' i, (y i)^2)
      exact ⟨R, fun n => (hy.sum_le_tsum _ (fun i _ => sq_nonneg (y i))).trans hR⟩
    · rintro ⟨R, hR⟩
      exact summable_of_sum_range_le (fun i => sq_nonneg (y i)) hR
  let ν := μ.map Q
  have inc : Monotone (fun R : ℕ => ⋂ n : ℕ, B R n) := by
    intro R S hrs y hy
    exact mem_iInter.mpr (fun n => (show _ ≤ (R : ℝ) from mem_iInter.mp hy n).trans
      (Nat.cast_le.mpr hrs))
  have dec (R : ℕ) : Antitone (B R) := by
    intro n m hnm y hym
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
      (fun i _ _ => sq_nonneg (y i))).trans hym
  have key : ν (⋃ R : ℕ, ⋂ n : ℕ, B R n) =
      ⨆ R : ℕ, ⨅ n : ℕ, μ {x | ∑ i ∈ Finset.range n, (Q x i)^2 ≤ (R : ℝ)} := by
    rw [inc.measure_iUnion]
    congr 1
    funext R
    rw [(dec R).measure_iInter (fun n => (hm R n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    congr 1
    funext n
    exact Measure.map_apply Q.continuous.measurable (hm R n)
  rw [hset]
  change ν _ = 1 ↔ _
  rw [key]

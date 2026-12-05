import FormalConjectures.ErdosProblems.«501»

/-! Following @Genbox and Joshua Copeland, order the reals with countable initial segments.
An infinite independent set would yield a bad sequence in the product of two well-orders. -/

open Set MeasureTheory
open scoped Cardinal ENNReal

theorem OMA.solution : type_of% @Erdos501.erdos_501.variants.hechler_CH := by
  classical
  intro hCH
  let α := (ℵ₁ : Cardinal).ord.ToType
  have hcard : #ℝ = #α := by
    rw [Cardinal.mk_real, Cardinal.mk_toType, Cardinal.card_ord]
    exact (Cardinal.lift_inj.mp
      (by simpa only [Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lift_continuum] using hCH)).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let lvl (x : ℝ) : ℕ := ⌈|x|⌉₊
  refine ⟨fun x => {y | e y < e x ∧ lvl y ≤ lvl x}, fun x => ?_, fun x => ?_, fun ⟨X, hX, hInd⟩ => ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨(lvl x : ℝ), fun y hy => ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (Nat.le_ceil |y|).trans (by exact_mod_cast hy.2)
  · have hiio : (Iio (e x)).Countable :=
      Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1
        (by simpa [α, Cardinal.mk_toType] using Cardinal.mk_Iio_lt (e x) (by simp [α])))
    change volume _ < 1
    rw [((hiio.preimage e.injective).mono fun _ h => h.1).measure_zero volume]; norm_num
  · let f := hX.natEmbedding X
    obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (fun n => (e (f n), lvl (f n)))
    have hne : (f i : ℝ) ≠ f j := fun h => hij.ne (f.injective (Subtype.ext h))
    exact hInd (f i).2 (f j).2 hne ⟨lt_of_le_of_ne hle.1 (e.injective.ne hne), hle.2⟩

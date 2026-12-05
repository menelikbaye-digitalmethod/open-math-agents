import OMAStatements.S_mo_478357
/-! Counterexample: 1024 independent uniform coordinates on Fin 1024, X = 3 + number of zeros, c = r = 1, t = 800; the mean is 4 and the all-zero point violates the bound. -/
open OMA.S_mo_478357 MeasureTheory ProbabilityTheory

abbrev D := Fin 1024
noncomputable abbrev L : Measure D := uniformOn .univ
abbrev f (x : D → D) : ℝ := 3 + ∑ i, if x i = 0 then 1 else 0

theorem b : boundedChange f 1 := by
  intro x y j h
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Fintype.sum_eq_single j fun i hi => by rw [h i hi, sub_self]]
  split_ifs <;> norm_num

theorem c : certifiable f 1 := by
  intro x s hs hle
  simp only [f, Finset.sum_boole] at hle ⊢
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq (min_le_left (Finset.univ.filter (x · = 0)).card ⌊s⌋₊)
  refine ⟨J, by rw [hc, one_mul]; exact (Nat.cast_le.2 (min_le_right ..)).trans (Nat.floor_le hs), fun y hy => ?_⟩
  have := Finset.card_le_card (show J ⊆ Finset.univ.filter (y · = 0) from fun i hi => by simpa [hy i hi] using hJ hi)
  rw [hc, min_le_iff] at this
  rify at this
  rcases this with h | h <;> linarith [Nat.lt_floor_add_one s]

theorem m : ∫ x, f x ∂(.pi fun _ => L) = 4 := by
  rw [integral_add .of_finite .of_finite, integral_finsetSum _ fun _ _ => .of_finite]
  simp [integral_comp_eval (μ := fun _ : D => L) (f := fun y : D => if y = 0 then (1:ℝ) else 0) .of_discrete]
  norm_num [integral_fintype, Integrable.of_finite, Measure.real, uniformOn_univ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478357.main) := by
  intro h
  have l := (measureReal_mono (s₁ := {0}) (by norm_num [m]; simp [f]; norm_num)).trans (h 1024 (fun _ => D) (fun _ => L) f .of_discrete .of_finite
    (fun x => by positivity) ⟨0, by positivity⟩ 1 1 one_pos one_pos b c 800 (by simp))
  norm_num [m, Measure.real, uniformOn_univ] at l
  have l := Real.log_le_log (by positivity) l
  simp [Real.log_mul, Real.exp_ne_zero, show (1024:ℝ) = 2^10 by norm_num] at l
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos four_pos]

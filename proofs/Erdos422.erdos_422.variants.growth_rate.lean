import FormalConjectures.ErdosProblems.«422»

/-! The positivity conditions imply a pointwise linear bound from the second term onward. -/
open Filter
noncomputable def OMA.answer : ℕ+ → ℝ := fun n => n

theorem OMA.solution : Erdos422.erdos_422.variants.growth_rate.answer = OMA.answer →
    type_of% @Erdos422.erdos_422.variants.growth_rate := by
  intro hh f hf
  rw [hh]
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ+)] with n hn
  have h := (hf.2.2 (n + 1) (PNat.lt_add_one_iff.2 hn)).1
  rw [PNat.add_sub] at h
  simpa [OMA.answer] using (show (f n : ℝ) ≤ n by
    exact_mod_cast PNat.lt_add_one_iff.1 h)

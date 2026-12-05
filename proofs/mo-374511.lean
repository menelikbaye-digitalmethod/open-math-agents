import OMAStatements.S_mo_374511
import Mathlib

open Filter Topology

namespace OMA.S_mo_374511

lemma prod_one (n : ℕ) : (∏ i ∈ Finset.range n, ((1 : ℝ) + (i : ℝ))) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

lemma prod_two (n : ℕ) :
    (∏ i ∈ Finset.range n, ((2 : ℝ) + (i : ℝ))) = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

lemma M_eq (x : ℝ) (hx : x ≠ 0) : M 1 2 x = (Real.exp x - 1) / x := by
  have h1 : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => x ^ n / (n.factorial : ℝ)) 1).mpr h1
    simpa using this
  have h3 : HasSum (fun n : ℕ => x⁻¹ * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (x⁻¹ * (Real.exp x - 1)) := h2.mul_left _
  have h4 : M 1 2 x = ∑' n : ℕ, x⁻¹ * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    unfold M
    refine tsum_congr fun n => ?_
    rw [prod_one, prod_two]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [h4, h3.tsum_eq]
  field_simp

lemma quot_eq (x : ℝ) (hx : x ≠ 0) :
    M 1 2 x / (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))
      = 1 - Real.exp (-x) := by
  have h : ((1 : ℝ) - 2) = -1 := by norm_num
  rw [M_eq x hx, h, Real.rpow_neg_one, Real.Gamma_two, Real.Gamma_one, Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp

end OMA.S_mo_374511

open OMA.S_mo_374511 in
theorem OMA.solution : type_of% @OMA.S_mo_374511.main := by
  have hTop : Tendsto (fun x : ℝ => M 1 2 x /
      (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    exact (quot_eq x hx).symm
  have hBot : Tendsto (fun x : ℝ => M 1 2 x /
      (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) atBot atBot := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h1 : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atBot atBot := by
      have := tendsto_atBot_add_const_left atBot (1 : ℝ) (tendsto_neg_atTop_atBot.comp h0)
      refine this.congr fun x => ?_
      simp [sub_eq_add_neg]
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atBot (0 : ℝ)] with x hx
    exact (quot_eq x hx).symm
  refine ⟨hTop, hBot, ?_⟩
  intro h
  rw [cocompact_eq_atBot_atTop] at h
  exact not_tendsto_nhds_of_tendsto_atBot hBot 1 (h.mono_left le_sup_left)

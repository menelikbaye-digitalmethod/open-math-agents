import OMAStatements.S_oeis_a364415
import Mathlib

namespace A364415Proof

open OMA.S_oeis_a364415 Filter Topology

noncomputable def term (j : ℕ) : ℝ := 1 / (j : ℝ) ^ (1 + 1 / (j : ℝ))

noncomputable def c (j : ℕ) : ℝ := 1 / (j : ℝ) - term j

lemma term_eq (j : ℕ) (hj : 1 ≤ j) :
    term j = 1 / (j : ℝ) * Real.exp (-(Real.log j / j)) := by
  have hpos : (0 : ℝ) < j := by exact_mod_cast hj
  unfold term
  rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_def_of_pos hpos, Real.exp_neg,
    show Real.log j * (1 / (j : ℝ)) = Real.log j / j by ring]
  field_simp

lemma c_nonneg (j : ℕ) : 0 ≤ c j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [c, term]
  have hpos : (0 : ℝ) < j := by exact_mod_cast hj
  unfold c
  rw [term_eq j hj]
  have hlog : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj)
  have : Real.exp (-(Real.log j / j)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := div_nonneg hlog hpos.le
    linarith
  have h2 : 0 ≤ 1 / (j : ℝ) := by positivity
  nlinarith

lemma term_nonneg (j : ℕ) : 0 ≤ term j := by
  unfold term
  positivity

lemma c_le (j : ℕ) : c j ≤ 2 * (j : ℝ) ^ (-(3 / 2) : ℝ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [c, term]
  have hpos : (0 : ℝ) < j := by exact_mod_cast hj
  unfold c
  rw [term_eq j hj]
  have h1 : 1 - Real.log j / j ≤ Real.exp (-(Real.log j / j)) := by
    have := Real.add_one_le_exp (-(Real.log j / j))
    linarith
  have h2 : Real.log j ≤ (j : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hpos.le (by norm_num)
  have h3 : (j : ℝ) ^ (-(3 / 2) : ℝ) = (j : ℝ) ^ (1 / 2 : ℝ) / ((j : ℝ) * j) := by
    have : (-(3 / 2) : ℝ) = 1 / 2 - 2 := by norm_num
    rw [this, Real.rpow_sub hpos, Real.rpow_two, sq]
  rw [h3]
  have h4 : 1 / (j : ℝ) - 1 / (j : ℝ) * Real.exp (-(Real.log j / j))
      ≤ 1 / (j : ℝ) * (Real.log j / j) := by
    have h0 : 0 ≤ 1 / (j : ℝ) := by positivity
    nlinarith
  have h5 : 1 / (j : ℝ) * (Real.log j / j) ≤ 1 / (j : ℝ) * (((j : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / j) := by
    gcongr
  have h6 : 1 / (j : ℝ) * (((j : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / j)
      = 2 * ((j : ℝ) ^ (1 / 2 : ℝ) / ((j : ℝ) * j)) := by
    field_simp
  linarith

lemma c_summable : Summable c := by
  refine Summable.of_nonneg_of_le c_nonneg c_le ?_
  exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 2

lemma T_succ (k : ℕ) : T (k + 1) = T k + term (k + 1) := by
  unfold T term
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma T_eq (k : ℕ) : T k = (harmonic k : ℝ) - ∑ j ∈ Finset.range (k + 1), c j := by
  induction k with
  | zero => simp [T, c, term]
  | succ k ih =>
    rw [T_succ, ih, harmonic_succ, Finset.sum_range_succ _ (k + 1)]
    unfold c
    push_cast
    ring

lemma T_sub_log : ∃ L : ℝ, Tendsto (fun k : ℕ => T k - Real.log k) atTop (𝓝 L) := by
  refine ⟨Real.eulerMascheroniConstant - ∑' j, c j, ?_⟩
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), c j) atTop (𝓝 (∑' j, c j)) :=
    (c_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine (h1.sub h2).congr (fun k => ?_)
  rw [T_eq]
  ring

lemma term_le (j : ℕ) : term (j + 1) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
  have := c_nonneg (j + 1)
  unfold c at this
  linarith

lemma T_le (k : ℕ) : T k ≤ k := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    rw [T_succ]
    have h1 := term_le k
    have h2 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    push_cast at *
    linarith

lemma T_atTop : Tendsto T atTop atTop := by
  obtain ⟨L, hL⟩ := T_sub_log
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (hL.add_atTop hlog).congr (fun k => ?_)
  ring

lemma a_spec (n : ℕ) : (n : ℝ) ≤ T (a n) := by
  have hne : {k : ℕ | (n : ℝ) ≤ T k}.Nonempty := (T_atTop.eventually_ge_atTop (n : ℝ)).exists
  exact Nat.sInf_mem hne

lemma le_a (n : ℕ) : n ≤ a n := by
  have h1 := a_spec n
  have h2 := T_le (a n)
  exact_mod_cast h1.trans h2

lemma T_a_le (n : ℕ) (hn : 1 ≤ n) : T (a n) ≤ n + 1 / (a n : ℝ) := by
  have h1 : 1 ≤ a n := hn.trans (le_a n)
  obtain ⟨m, hm⟩ : ∃ m, a n = m + 1 := ⟨a n - 1, by omega⟩
  have h2 : m ∉ {k : ℕ | (n : ℝ) ≤ T k} := by
    apply Nat.notMem_of_lt_sInf
    change m < a n
    omega
  have h3 : T m < n := by simpa using h2
  rw [hm, T_succ]
  have := term_le m
  linarith

theorem result : Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) atTop (𝓝 (Real.exp 1)) := by
  obtain ⟨L, hL⟩ := T_sub_log
  have h1 : Tendsto a atTop atTop := tendsto_atTop_mono le_a tendsto_id
  have h2 : Tendsto (fun n => T (a n) - Real.log (a n)) atTop (𝓝 L) := hL.comp h1
  have h3 : Tendsto (fun n : ℕ => T (a n) - n) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => 1 / (a n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
    · exact Eventually.of_forall (fun n => by have := a_spec n; linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := T_a_le n hn
      linarith
  have h4 : Tendsto (fun n : ℕ => Real.log (a n) - n) atTop (𝓝 (0 - L)) := by
    refine (h3.sub h2).congr (fun n => ?_)
    ring
  have h6 : Tendsto (fun n : ℕ => Real.log (a (n + 1)) - Real.log (a n)) atTop (𝓝 1) := by
    have h5 := ((h4.comp (tendsto_add_atTop_nat 1)).sub h4).add_const 1
    simp only [sub_self, zero_add] at h5
    refine h5.congr (fun n => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  have h7 := (Real.continuous_exp.tendsto 1).comp h6
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine h7.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p1 : (0 : ℝ) < a n := by exact_mod_cast hn.trans (le_a n)
  have p2 : (0 : ℝ) < a (n + 1) := by exact_mod_cast (Nat.succ_pos n).trans_le (le_a (n + 1))
  simp only [Function.comp_apply, Nat.add_sub_cancel]
  rw [Real.exp_sub, Real.exp_log p1, Real.exp_log p2]

end A364415Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364415.main := A364415Proof.result

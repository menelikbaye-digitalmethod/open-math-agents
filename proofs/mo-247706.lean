import OMAStatements.S_mo_247706
import Mathlib

open Filter
open scoped Topology BigOperators
open OMA.S_mo_247706

private def a (n : ℕ) : ℝ := 1 + (2 * n + 1) * (-1 : ℝ)^n

private theorem hs (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasSum (fun n : ℕ => a n * x^n) ((1-x)⁻¹ + (2 * (-x / (1+x)^2) + (1+x)⁻¹)) := by
  have h₁ := hasSum_geometric_of_norm_lt_one (ξ := x) (by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  have h₂ := hasSum_geometric_of_norm_lt_one (ξ := -x) (by rw [norm_neg, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  have h₃ := hasSum_coe_mul_geometric_of_norm_lt_one (r := -x) (by rw [norm_neg, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  simp only [sub_neg_eq_add] at h₂ h₃
  apply (h₁.add ((h₃.mul_left 2).add h₂)).congr_fun
  intro n
  simp only [a, neg_eq_neg_one_mul x, mul_pow]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247706.main) := by
  intro h
  have hp : PowerHyp a := by
    refine ⟨fun x hx => (hs x hx).summable, ?_⟩
    have hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1-x) * (∑' n : ℕ, a n * x^n) = 1 + (1-x)^2 / (1+x)^2 := by
      intro x hx
      rw [(hs x hx).tsum_eq]
      field_simp [ne_of_gt (sub_pos.mpr hx.2), ne_of_gt (by linarith [hx.1] : 0 < 1+x)] <;> ring
    have ht : Tendsto (fun x : ℝ => 1 + (1-x)^2 / (1+x)^2) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ => 1 + (1-x)^2 / (1+x)^2) 1 := by fun_prop (disch := norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx using (hf x hx).symm
  have hz : ∀ m : ℕ, (∑ k ∈ Finset.range (2*m), a k) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have he : (-1 : ℝ)^(2*m) = 1 := by rw [pow_mul]; norm_num
      rw [show 2 * (m+1) = (2*m+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [a, pow_succ, he]
      ring
  have ht := (h.2.1 a hp).comp (show Tendsto (fun m : ℕ => 2*m+1) atTop atTop from tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩))
  have ht' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    apply ht.congr
    intro m
    change (∑ k ∈ Finset.range (2*m+1+1), a k) / ((2*m+1 : ℕ) : ℝ) = 0
    rw [show 2*m+1+1 = 2*(m+1) by omega, hz, zero_div]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht')

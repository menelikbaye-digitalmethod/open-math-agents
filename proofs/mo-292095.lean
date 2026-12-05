import OMAStatements.S_mo_292095
import Mathlib

/-!
Write `g n = (1/2^n) · 1/(e^{t/2^n} - 1)`. With `u = e^{t/2^(n+1)}` we have `e^{t/2^n} = u²` and
`1/(2^n (u² - 1)) + 1/(2^(n+1) (u + 1)) = 1/(2^(n+1) (u - 1))`, so the `n`-th term is
`g (n+1) - g n` and the sum telescopes to `g n - g 0`.

For `t > 0` the terms are positive. With `h = t/2^n → 0` we get
`g n = (t · (e^h - 1)/h)⁻¹ → 1/t`, since `(e^h - 1)/h → exp' 0 = 1`.
-/

namespace OMA.P292095

open Filter Topology

lemma half_split (t : ℝ) (n : ℕ) : t / 2 ^ n = t / 2 ^ (n + 1) + t / 2 ^ (n + 1) := by
  rw [pow_succ]; field_simp; ring

lemma telescope (t : ℝ) (ht : t ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) =
      (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1)) - 1 / (Real.exp t - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    set u := Real.exp (t / 2 ^ (n + 1)) with hu
    have hsq : Real.exp (t / 2 ^ n) = u * u := by rw [half_split t n, Real.exp_add]
    rw [hsq]
    have hs : t / 2 ^ (n + 1) ≠ 0 := div_ne_zero ht (by positivity)
    have hu1 : u - 1 ≠ 0 := by
      rw [hu, sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact hs
    have hu2 : u + 1 ≠ 0 := by have : 0 < u := Real.exp_pos _; linarith
    rw [show u * u - 1 = (u - 1) * (u + 1) by ring]
    have key : 1 / (2 : ℝ) ^ n * (1 / ((u - 1) * (u + 1))) + 1 / 2 ^ (n + 1) * (1 / (u + 1)) =
        1 / 2 ^ (n + 1) * (1 / (u - 1)) := by
      rw [pow_succ]; field_simp; ring
    linarith [key]

lemma limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1))) atTop (𝓝 (1 / t)) := by
  have hh : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul t
    rw [mul_zero] at this
    refine this.congr (fun n => ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hh' : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, Eventually.of_forall fun n => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
  have hslope := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at hslope
  have hq := hslope.comp hh'
  have hinv := (hq.const_mul t).inv₀ (by rw [mul_one]; exact ht.ne')
  rw [mul_one] at hinv
  rw [one_div]
  refine hinv.congr (fun n => ?_)
  simp only [Function.comp_apply]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hs : t / 2 ^ n ≠ 0 := by positivity
  have he : Real.exp (t / 2 ^ n) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact hs
  field_simp

end OMA.P292095

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_292095.main := by
  refine ⟨fun t ht n => OMA.P292095.telescope t ht n, fun t ht => ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have := (OMA.P292095.limit t ht).sub_const (1 / (Real.exp t - 1))
  refine this.congr (fun n => ?_)
  rw [OMA.P292095.telescope t ht.ne' n]

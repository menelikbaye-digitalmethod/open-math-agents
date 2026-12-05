import FormalConjectures.Paper.VoronovskajaTypeFormula

-- Problem: Voronovskaja-type Formula for the Bezier Variant of the Bernstein Operators (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/Paper/VoronovskajaTypeFormula.lean:448 (declaration VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @TheWaler)

/-!
# Voronovskaja's theorem for the Bernstein operators

Write `w k = (n choose k) x^k (1-x)^(n-k)`. With `α = 1` the Bézier weights are `w k`.

* `mom`: `∑ k (k-0)(k-1)⋯(k-j+1) w k = n(n-1)⋯(n-j+1) x^j` for every `j`, by induction on `j` using
  `(k+1) (n+1 choose k+1) = (n+1) (n choose k)`.
* `lin`: so the weighted sum of any combination of these falling factorials is computed exactly.
  This gives the first two moments of `k/n - x` and the fourth, `x(1-x)(1+3(n-2)x(1-x))/n^3`.
* With `r` the second-order Taylor remainder of `f` at `x`, `n (B_n f x - f x) - x(1-x) f''(x)/2`
  equals `n ∑ r(k/n) w k`. Near `x`, `|r t| ≤ ε/2 (t-x)^2` (Taylor's theorem as little-o); far
  from `x`, `|r t| ≤ M ≤ M/δ^4 (t-x)^4`. The second and fourth moments then bound the error by
  `ε/8 + (M/δ^4)/n`.
-/

open Finset Filter Topology unitInterval VoronovskajaTypeFormula

namespace OMA.Voron

lemma mom (x : ℝ) : ∀ j n : ℕ, ∑ k ∈ range (n + 1), (∏ i ∈ range j, ((k : ℝ) - i)) *
    (n.choose k * x ^ k * (1 - x) ^ (n - k)) = (∏ i ∈ range j, ((n : ℝ) - i)) * x ^ j
  | 0, n => by simpa [mul_assoc, mul_comm, mul_left_comm] using (add_pow x (1 - x) n).symm
  | j + 1, 0 => by simp [prod_range_succ']
  | j + 1, n + 1 => by
    have := mom x j n
    rw [sum_range_succ', add_eq_left.2 (by simp [prod_range_succ']), prod_range_succ', pow_succ]
    simp only [prod_range_succ', Nat.cast_succ, add_sub_add_right_eq_sub, Nat.succ_sub_succ] at *
    rw [mul_right_comm, ← mul_assoc, ← this, sum_mul, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq n k)
    push_cast at this ⊢
    linear_combination (∏ i ∈ range j, ((k : ℝ) - i)) * x ^ k * x * (1 - x) ^ (n - k) * this.symm

lemma lin (x : ℝ) (n : ℕ) (c : Fin 5 → ℝ) (g : ℕ → ℝ)
    (h : ∀ k : ℕ, g k = ∑ j : Fin 5, c j * ∏ i ∈ range j, ((k : ℝ) - i)) :
    ∑ k ∈ range (n + 1), g k * (n.choose k * x ^ k * (1 - x) ^ (n - k)) =
      ∑ j : Fin 5, c j * ((∏ i ∈ range j, ((n : ℝ) - i)) * x ^ (j : ℕ)) := by
  simp only [h, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mom, mul_sum]; exact sum_congr rfl fun k _ => by ring

end OMA.Voron

open OMA.Voron in
theorem OMA.solution : type_of% @VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators := by
  intro f x hx hf b
  set a := iteratedDerivWithin 1 f I x
  let r t := f t - (f x + a * (t - x) + b / 2 * (t - x) ^ 2)
  have ho : r =o[𝓝[I] x] (fun t => (t - x) ^ 2) := (taylor_isLittleO (convex_Icc 0 1) hx hf).congr_left fun t => by
    simp [r, a, b, taylor_within_apply]; ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn.sub (by fun_prop : Continuous fun t => f x + a * (t - x) + b / 2 * (t - x) ^ 2).continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (ho.bound (half_pos hε)))
  have hpt : ∀ t ∈ I, |r t| ≤ ε / 2 * (t - x) ^ 2 + M / δ ^ 4 * (t - x) ^ 4 := fun t ht => by
    have h1 : |r t| ≤ M := hM t ht
    by_cases hd : dist t x < δ
    · have : |r t| ≤ ε / 2 * |(t - x) ^ 2| := h hd ht
      rw [abs_sq] at this
      nlinarith [show 0 ≤ M / δ ^ 4 * (t - x) ^ 4 by positivity]
    · rw [Real.dist_eq, not_lt] at hd
      have h4 : δ ^ 4 ≤ (t - x) ^ 4 := by simpa [Even.pow_abs ⟨2, rfl⟩] using pow_le_pow_left₀ hδ.le hd 4
      have : M ≤ M / δ ^ 4 * (t - x) ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left h4 hM0
      nlinarith [show 0 ≤ ε / 2 * (t - x) ^ 2 by positivity]
  filter_upwards [eventually_ne_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (M / δ ^ 4)).eventually (gt_mem_nhds (half_pos hε))] with n hn hN
  have hn' : (0 : ℝ) < n := by positivity
  have W0 : ∀ k, 0 ≤ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := fun k => by
    have := hx.1; have := sub_nonneg.2 hx.2; positivity
  have hB : bezierBernstein n 1 f x = ∑ k ∈ range (n + 1), f (k / n) * (n.choose k * x ^ k * (1 - x) ^ (n - k)) := by
    simp only [bezierBernstein, bernsteinTail_eval_eq_binomial_tail, Real.rpow_one]
    exact sum_congr rfl fun k hk => by rw [← add_sum_Ioc_eq_sum_Icc (by simpa [Nat.lt_succ_iff] using hk), Icc_add_one_left_eq_Ioc, add_sub_cancel_right]
  have e : n * (bezierBernstein n 1 f x - f x) - 1 / 2 * x * (1 - x) * b = n * ∑ k ∈ range (n + 1), r (k / n) * (n.choose k * x ^ k * (1 - x) ^ (n - k)) := by
    have := lin x n ![f x - a * x + b * x ^ 2 / 2, a / n - b * x / n + b / (2 * n ^ 2), b / (2 * n ^ 2), 0, 0] (fun k => f x + a * (k / n - x) + b / 2 * (k / n - x) ^ 2) (fun k => by simp [Fin.sum_univ_five, prod_range_succ]; field_simp; ring)
    simp [Fin.sum_univ_five, prod_range_succ] at this
    simp only [hB, r, sub_mul, sum_sub_distrib, this]
    field_simp; ring
  have := lin x n (fun j => ε / 2 * ![x ^ 2, 1 / n ^ 2 - 2 * x / n, 1 / n ^ 2, 0, 0] j + M / δ ^ 4 * ![x ^ 4, (1 - 4 * n * x + 6 * (n * x) ^ 2 - 4 * (n * x) ^ 3) / n ^ 4, (7 - 12 * n * x + 6 * (n * x) ^ 2) / n ^ 4, (6 - 4 * n * x) / n ^ 4, 1 / n ^ 4] j) (fun k => ε / 2 * (k / n - x) ^ 2 + M / δ ^ 4 * (k / n - x) ^ 4) (fun k => by simp [Fin.sum_univ_five, prod_range_succ]; field_simp; ring)
  simp [Fin.sum_univ_five, prod_range_succ] at this
  have hs : |∑ k ∈ range (n + 1), r (k / n) * (n.choose k * x ^ k * (1 - x) ^ (n - k))| ≤ _ :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => ?_).trans_eq this)
  · have hv0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
    have hv : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hq : x * (1 - x) * (1 + 3 * (n - 2) * x * (1 - x)) / n ≤ 1 := (div_le_one hn').2 (by
      nlinarith [mul_nonneg hn'.le (by nlinarith : 0 ≤ 1 / 16 - (x * (1 - x)) ^ 2), (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn : (1:ℝ) ≤ n)])
    rw [Real.dist_eq, e, abs_mul, abs_of_pos hn']
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hs hn'.le
      _ = ε / 2 * (x * (1 - x)) + M / δ ^ 4 / n * (x * (1 - x) * (1 + 3 * (n - 2) * x * (1 - x)) / n) := by field_simp; ring
      _ < ε := by nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ M / δ ^ 4 / n) hq]
  rw [abs_mul, abs_of_nonneg (W0 k)]
  exact mul_le_mul_of_nonneg_right (hpt _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)) hn'.le⟩) (W0 k)

import OMAReductions.R_Bugeaud61_problem_10_61_R1_H1_R1

/-!
Trace splitting with signed error bounds. For `α^3 = m α^2 + 1` with `m ≥ 8` put `r = α⁻¹ ≤ 1/8`.
The power sums `T j = α^j + c_j` of the roots are integers, and the conjugate part `c_j` obeys
`c_(j+2) = -r^2 c_(j+1) - r c_j`, so `|c_j| ≤ 2 (37/100)^j`. Writing
`ξ α^n = (integer) + ∑_{j<n} w_j e_j + (shifted Cantor point)` with digits `w_j ∈ [0, 1]` and
`e_0 = r^2`, `e_j = c_j - c_(j+1)`, the first five `e_j` are explicit polynomials in `r` whose
positive and negative parts are summed separately; the rest is bounded geometrically. The shifted
Cantor point lies within `r` of `0` or of `1` according to its first digit.

The digit expansion, the shift identity and the trace recursion follow the approach of
`reductions/Bugeaud61.problem_10_61.R1.lean`; the signed estimate is new here.
-/

open Bugeaud61 Finset

namespace OMA.Q11B61

noncomputable def dig (ε : ℕ → Bool) (j : ℕ) : ℝ := if ε j then 1 else 0

theorem dig_nonneg (ε : ℕ → Bool) (j : ℕ) : 0 ≤ dig ε j := by
  unfold dig; split <;> norm_num

theorem dig_le_one (ε : ℕ → Bool) (j : ℕ) : dig ε j ≤ 1 := by
  unfold dig; split <;> norm_num

theorem dig_summable {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    Summable (fun k => dig ε k * α⁻¹ ^ (k + 1)) := by
  have hs : Summable (fun k : ℕ => α⁻¹ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hα))
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (dig_nonneg ε n) (by positivity))
    (fun n => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (dig_le_one ε n)
        (show (0 : ℝ) ≤ α⁻¹ ^ (n + 1) by positivity)) hs

theorem cantor_bounds {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    0 ≤ cantorPoint α ε ∧ cantorPoint α ε ≤ 1 := by
  have ha : 0 < α := by linarith
  have hr : 0 ≤ α⁻¹ := by positivity
  have hr' : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hs : Summable (fun k : ℕ => α⁻¹ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr hr')
  have htail : (∑' k : ℕ, α⁻¹ ^ (k + 1)) = (α - 1)⁻¹ := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hr hr']
    field_simp [ha.ne', show α - 1 ≠ 0 by linarith, show 1 - α⁻¹ ≠ 0 by linarith]
  have hsum := (dig_summable hα ε).tsum_le_tsum
    (fun n => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (dig_le_one ε n)
        (show (0 : ℝ) ≤ α⁻¹ ^ (n + 1) by positivity)) hs
  change 0 ≤ (α - 1) * (∑' k, dig ε k * α⁻¹ ^ (k + 1)) ∧
    (α - 1) * (∑' k, dig ε k * α⁻¹ ^ (k + 1)) ≤ 1
  refine ⟨mul_nonneg (sub_nonneg.mpr hα.le) (tsum_nonneg fun n =>
    mul_nonneg (dig_nonneg ε n) (by positivity)), ?_⟩
  rw [htail] at hsum
  simpa [mul_inv_cancel₀ (show α - 1 ≠ 0 by linarith)] using
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hα.le)

theorem cantor_shift {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    cantorPoint α ε * α = dig ε 0 * (α - 1) + cantorPoint α (fun j => ε (j + 1)) := by
  have ha : α ≠ 0 := by linarith
  let f (j : ℕ) := dig ε j * α⁻¹ ^ (j + 1)
  have hf : Summable f := dig_summable hα ε
  have hsplit : (∑' j, f j) = f 0 + (∑' j, f (j + 1)) := by
    simpa only [sum_range_one] using (hf.sum_add_tsum_nat_add 1).symm
  change (α - 1) * (∑' j, f j) * α = _
  rw [hsplit, mul_assoc, add_mul, mul_add, ← tsum_mul_right]
  have hterm (k : ℕ) : f (k + 1) * α = dig (fun j => ε (j + 1)) k * α⁻¹ ^ (k + 1) := by
    unfold f dig
    rw [pow_succ]
    calc
      _ = ((if ε (k + 1) then (1 : ℝ) else 0) * α⁻¹ ^ (k + 1)) * (α⁻¹ * α) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ha, mul_one]
  simp_rw [hterm]
  change (α - 1) * (f 0 * α) + cantorPoint α (fun j => ε (j + 1)) = _
  simp only [f, Nat.zero_add, pow_one, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  ring

/-- Exact digit expansion of an orbit point against integer approximations `c j` of
`(α - 1) α^j` with errors `e j`. -/
theorem expand {α : ℝ} (hα : 1 < α) (c : ℕ → ℤ) (e : ℕ → ℝ)
    (hce : ∀ j, (α - 1) * α ^ j = c j + e j) (n : ℕ) (ε : ℕ → Bool) :
    ∃ z : ℤ, ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
      cantorPoint α ε * α ^ n =
        z + ∑ j ∈ range n, w j * e j + cantorPoint α (fun j => ε (j + n)) := by
  induction n generalizing ε with
  | zero => exact ⟨0, fun _ => 0, fun _ => ⟨le_refl _, zero_le_one⟩, by simp⟩
  | succ n ih =>
    obtain ⟨z, w, hw, h⟩ := ih (fun j => ε (j + 1))
    refine ⟨z + (if ε 0 then c n else 0), fun j => if j = n then dig ε 0 else w j,
      fun j => ?_, ?_⟩
    · dsimp only
      split
      · exact ⟨dig_nonneg ε 0, dig_le_one ε 0⟩
      · exact hw j
    · have hsh : (fun j => (fun j => ε (j + 1)) (j + n)) = fun j => ε (j + (n + 1)) := by
        funext j; exact congrArg ε (by omega)
      rw [hsh] at h
      have hsum : ∑ j ∈ range (n + 1), (if j = n then dig ε 0 else w j) * e j =
          ∑ j ∈ range n, w j * e j + dig ε 0 * e n := by
        rw [sum_range_succ, if_pos rfl]
        congr 1
        refine sum_congr rfl fun j hj => ?_
        rw [if_neg (by simp at hj; omega)]
      have hd : ((if ε 0 then c n else 0 : ℤ) : ℝ) = dig ε 0 * (c n : ℝ) := by
        cases h0 : ε 0 <;> simp [dig, h0]
      calc cantorPoint α ε * α ^ (n + 1)
          = (cantorPoint α ε * α) * α ^ n := by rw [pow_succ]; ring
        _ = dig ε 0 * ((α - 1) * α ^ n) + cantorPoint α (fun j => ε (j + 1)) * α ^ n := by
          rw [cantor_shift hα ε]; ring
        _ = _ := by
          rw [h, hce n, hsum, Int.cast_add, hd]
          ring

/-- Integer power sums of the roots of `X^3 - m X^2 - 1`. -/
def traceInt (m : ℕ) : ℕ → ℤ
  | 0 => 3
  | 1 => m
  | 2 => (m : ℤ) ^ 2
  | n + 3 => (m : ℤ) * traceInt m (n + 2) + traceInt m n

/-- The conjugate part of the power sums. -/
noncomputable def corr (α : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => -(α⁻¹ ^ 2)
  | n + 2 => -(α⁻¹ ^ 2) * corr α (n + 1) - α⁻¹ * corr α n

theorem corr_add_two (α : ℝ) (n : ℕ) :
    corr α (n + 2) = -(α⁻¹ ^ 2) * corr α (n + 1) - α⁻¹ * corr α n := by
  rw [corr]

theorem root_diff {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) : α - (m : ℝ) = α⁻¹ ^ 2 := by
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero _ ha)]
  nlinarith only [hroot]

theorem corr_cubic {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hd : α - (m : ℝ) = α⁻¹ ^ 2) (n : ℕ) :
    corr α (n + 3) = (m : ℝ) * corr α (n + 2) + corr α n := by
  have hib : α * α⁻¹ = 1 := mul_inv_cancel₀ ha
  have hmul : α * corr α (n + 2) = -α⁻¹ * corr α (n + 1) - corr α n := by
    change α * (-(α⁻¹ ^ 2) * corr α (n + 1) - α⁻¹ * corr α n) = _
    linear_combination (-(α⁻¹) * corr α (n + 1) - corr α n) * hib
  change -(α⁻¹ ^ 2) * corr α (n + 2) - α⁻¹ * corr α (n + 1) = _
  rw [show (m : ℝ) = α - α⁻¹ ^ 2 by linarith only [hd]]
  linear_combination -hmul

theorem trace_identity {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (n : ℕ) :
    (traceInt m n : ℝ) = α ^ n + corr α n := by
  have hd := root_diff ha hroot
  have hib : α * α⁻¹ = 1 := mul_inv_cancel₀ ha
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [traceInt, corr]
    | 1 => simp only [traceInt, corr, Int.cast_natCast, pow_one]; linarith only [hd]
    | 2 =>
      simp only [traceInt, corr, Int.cast_pow, Int.cast_natCast]
      rw [show (m : ℝ) = α - α⁻¹ ^ 2 by linarith only [hd]]
      linear_combination (-2 * α⁻¹ + α⁻¹ ^ 2 * α⁻¹ * α - α⁻¹ ^ 3 * α + 2 * α⁻¹ - 2 * α⁻¹)
        * hib - 2 * α⁻¹ * hib + 2 * α⁻¹ * hib
    | n + 3 =>
      have hp : α ^ (n + 3) = (m : ℝ) * α ^ (n + 2) + α ^ n := by
        rw [pow_add α n 3, hroot, pow_add α n 2]
        ring
      rw [traceInt, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ih (n + 2) (by omega), ih n (by omega), hp, corr_cubic ha hd]
      ring

theorem corr_bound {α : ℝ} (ha : 8 ≤ α) (n : ℕ) :
    |corr α n| ≤ 2 * (37 / 100 : ℝ) ^ n := by
  have hr : 0 ≤ α⁻¹ := by positivity
  have hr' : α⁻¹ ≤ 1 / 8 := by rw [← one_div α]; exact one_div_le_one_div_of_le (by norm_num) ha
  have hr2 : α⁻¹ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hr hr' _
  have hcoef : α⁻¹ ^ 2 * (37 / 100 : ℝ) + α⁻¹ ≤ (37 / 100 : ℝ) ^ 2 := by
    nlinarith only [hr', hr2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [corr]
    | 1 =>
      simp only [corr, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)), pow_one]
      linarith only [hr2]
    | n + 2 =>
      change |-(α⁻¹ ^ 2) * corr α (n + 1) - α⁻¹ * corr α n| ≤ _
      calc
        _ ≤ |-(α⁻¹ ^ 2) * corr α (n + 1)| + |α⁻¹ * corr α n| := by
          simpa only [← sub_eq_add_neg, abs_neg] using
            abs_add_le (-(α⁻¹ ^ 2) * corr α (n + 1)) (-(α⁻¹ * corr α n))
        _ = α⁻¹ ^ 2 * |corr α (n + 1)| + α⁻¹ * |corr α n| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)),
            abs_mul, abs_of_nonneg hr]
        _ ≤ α⁻¹ ^ 2 * (2 * (37 / 100 : ℝ) ^ (n + 1)) + α⁻¹ * (2 * (37 / 100 : ℝ) ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (n + 1) (by omega)) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (ih n (by omega)) hr)
        _ = (2 * (37 / 100 : ℝ) ^ n) * (α⁻¹ ^ 2 * (37 / 100) + α⁻¹) := by rw [pow_succ]; ring
        _ ≤ (2 * (37 / 100 : ℝ) ^ n) * (37 / 100 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by rw [pow_add]; ring

def coef (m : ℕ) : ℕ → ℤ
  | 0 => (m : ℤ) - 1
  | n + 1 => traceInt m (n + 2) - traceInt m (n + 1)

noncomputable def err (m : ℕ) (α : ℝ) (j : ℕ) : ℝ := (α - 1) * α ^ j - coef m j

theorem err_succ {m : ℕ} {α : ℝ} (ha : α ≠ 0) (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (j : ℕ) :
    err m α (j + 1) = corr α (j + 1) - corr α (j + 2) := by
  simp only [err, coef, Int.cast_sub, trace_identity ha hroot]
  rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
  ring

theorem w_le_max (w e : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : w * e ≤ max e 0 := by
  rcases le_total 0 e with h | h
  · rw [max_eq_left h]; nlinarith
  · rw [max_eq_right h]; nlinarith

theorem min_le_w (w e : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : min e 0 ≤ w * e := by
  rcases le_total 0 e with h | h
  · rw [min_eq_right h]; nlinarith
  · rw [min_eq_left h]; nlinarith

theorem geom_tail (n : ℕ) :
    ∑ j ∈ range n, 2 * (1 + 37 / 100 : ℝ) * (37 / 100 : ℝ) ^ (5 + j) ≤ 31 / 1000 := by
  have hg : ∑ j ∈ range n, (37 / 100 : ℝ) ^ j ≤ 100 / 63 := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (x := (37 / 100 : ℝ))
      (by norm_num) (by norm_num)
    rw [← Finset.range_eq_Ico] at this
    norm_num at this ⊢
    linarith
  have he : ∑ j ∈ range n, 2 * (1 + 37 / 100 : ℝ) * (37 / 100 : ℝ) ^ (5 + j) =
      (2 * (1 + 37 / 100 : ℝ) * (37 / 100 : ℝ) ^ 5) * ∑ j ∈ range n, (37 / 100 : ℝ) ^ j := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [he]
  nlinarith [hg]

theorem tail_abs {m : ℕ} {α : ℝ} (ha : 8 ≤ α) (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (j : ℕ) :
    |err m α (5 + j)| ≤ 2 * (1 + 37 / 100 : ℝ) * (37 / 100 : ℝ) ^ (5 + j) := by
  rw [show 5 + j = (4 + j) + 1 by omega, err_succ (by linarith) hroot]
  refine (abs_sub _ _).trans ?_
  have h1 := corr_bound ha (4 + j + 1)
  have h2 := corr_bound ha (4 + j + 2)
  rw [show 4 + j + 2 = (4 + j + 1) + 1 by omega, pow_succ] at h2
  linarith

set_option maxHeartbeats 2000000 in
theorem signed_bounds {m : ℕ} {α : ℝ} (ha : 8 ≤ α) (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1)
    (n : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    -(313 / 1000 : ℝ) ≤ ∑ j ∈ range n, w j * err m α j ∧
      ∑ j ∈ range n, w j * err m α j ≤ 314 / 1000 := by
  have ha0 : α ≠ 0 := by linarith
  set r := α⁻¹ with hrdef
  have hr0 : 0 < r := by positivity
  have hr8 : r ≤ 1 / 8 := by rw [hrdef, ← one_div α]; exact one_div_le_one_div_of_le (by norm_num) ha
  have hd := root_diff ha0 hroot
  -- closed forms of the first five errors
  have e0 : err m α 0 = r ^ 2 := by
    simp only [err, coef, pow_zero, mul_one, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [← hd]; ring
  have c0 : corr α 0 = 2 := rfl
  have c1 : corr α 1 = -(r ^ 2) := rfl
  have c2 : corr α 2 = -(r ^ 2) * corr α 1 - r * corr α 0 := corr_add_two α 0
  have c3 : corr α 3 = -(r ^ 2) * corr α 2 - r * corr α 1 := corr_add_two α 1
  have c4 : corr α 4 = -(r ^ 2) * corr α 3 - r * corr α 2 := corr_add_two α 2
  have c5 : corr α 5 = -(r ^ 2) * corr α 4 - r * corr α 3 := corr_add_two α 3
  have e1 : err m α 1 = 2 * r - r ^ 2 - r ^ 4 := by
    have h : err m α 1 = corr α 1 - corr α 2 := err_succ ha0 hroot 0
    rw [h, c2, c1, c0]; ring
  have e2 : err m α 2 = r ^ 6 + r ^ 4 - 3 * r ^ 3 - 2 * r := by
    have h : err m α 2 = corr α 2 - corr α 3 := err_succ ha0 hroot 1
    rw [h, c3, c2, c1, c0]; ring
  have e3 : err m α 3 = -r ^ 8 - r ^ 6 + 4 * r ^ 5 + 3 * r ^ 3 - 2 * r ^ 2 := by
    have h : err m α 3 = corr α 3 - corr α 4 := err_succ ha0 hroot 2
    rw [h, c4, c3, c2, c1, c0]; ring
  have e4 : err m α 4 = r ^ 10 + r ^ 8 - 5 * r ^ 7 - 4 * r ^ 5 + 5 * r ^ 4 + 2 * r ^ 2 := by
    have h : err m α 4 = corr α 4 - corr α 5 := err_succ ha0 hroot 3
    rw [h, c5, c4, c3, c2, c1, c0]; ring
  -- monomial bounds
  have p2 : r ^ 2 ≤ r / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt hr0); rw [sq]; linarith
  have p3 : r ^ 3 ≤ r ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 2)); rw [pow_succ]; linarith
  have p4 : r ^ 4 ≤ r ^ 3 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 3)); rw [pow_succ]; linarith
  have p5 : r ^ 5 ≤ r ^ 4 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 4)); rw [pow_succ]; linarith
  have p6 : r ^ 6 ≤ r ^ 5 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 5)); rw [pow_succ]; linarith
  have p7 : r ^ 7 ≤ r ^ 6 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 6)); rw [pow_succ]; linarith
  have p8 : r ^ 8 ≤ r ^ 7 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 7)); rw [pow_succ]; linarith
  have p9 : r ^ 9 ≤ r ^ 8 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 8)); rw [pow_succ]; linarith
  have p10 : r ^ 10 ≤ r ^ 9 / 8 := by
    have := mul_le_mul_of_nonneg_left hr8 (le_of_lt (pow_pos hr0 9)); rw [pow_succ]; linarith
  have q2 := pow_pos hr0 2
  have q3 := pow_pos hr0 3
  have q4 := pow_pos hr0 4
  have q5 := pow_pos hr0 5
  have q6 := pow_pos hr0 6
  have q7 := pow_pos hr0 7
  have q8 := pow_pos hr0 8
  have q9 := pow_pos hr0 9
  have q10 := pow_pos hr0 10
  have s0 : 0 ≤ err m α 0 := by rw [e0]; linarith
  have s1 : 0 ≤ err m α 1 := by rw [e1]; linarith
  have s2 : err m α 2 ≤ 0 := by rw [e2]; linarith
  have s3 : err m α 3 ≤ 0 := by rw [e3]; linarith
  have s4 : 0 ≤ err m α 4 := by rw [e4]; linarith
  have hU5 : ∑ j ∈ range 5, max (err m α j) 0 ≤ 283 / 1000 := by
    simp only [sum_range_succ, sum_range_zero]
    rw [max_eq_left s0, max_eq_left s1, max_eq_right s2, max_eq_right s3, max_eq_left s4,
      e0, e1, e4]
    linarith
  have hL5 : -(282 / 1000 : ℝ) ≤ ∑ j ∈ range 5, min (err m α j) 0 := by
    simp only [sum_range_succ, sum_range_zero]
    rw [min_eq_right s0, min_eq_right s1, min_eq_left s2, min_eq_left s3, min_eq_right s4,
      e2, e3]
    linarith
  have hT : ∑ j ∈ range n, |err m α (5 + j)| ≤ 31 / 1000 :=
    (sum_le_sum fun j _ => tail_abs ha hroot j).trans (geom_tail n)
  constructor
  · have h1 : ∑ j ∈ range n, min (err m α j) 0 ≤ ∑ j ∈ range n, w j * err m α j :=
      sum_le_sum fun j _ => min_le_w _ _ (hw j).1 (hw j).2
    have h2 : ∑ j ∈ range (5 + n), min (err m α j) 0 ≤ ∑ j ∈ range n, min (err m α j) 0 := by
      have := sum_le_sum_of_subset_of_nonneg (f := fun j => -min (err m α j) 0)
        (range_subset_range.mpr (show n ≤ 5 + n by omega))
        (fun j _ _ => by simp only [neg_nonneg]; exact min_le_right _ _)
      simp only [sum_neg_distrib] at this
      linarith
    have h3 : ∑ j ∈ range (5 + n), min (err m α j) 0 =
        ∑ j ∈ range 5, min (err m α j) 0 + ∑ j ∈ range n, min (err m α (5 + j)) 0 :=
      sum_range_add _ 5 n
    have h4 : -(∑ j ∈ range n, |err m α (5 + j)|) ≤ ∑ j ∈ range n, min (err m α (5 + j)) 0 := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun j _ => le_min (neg_abs_le _) (by simp)
    linarith
  · have h1 : ∑ j ∈ range n, w j * err m α j ≤ ∑ j ∈ range n, max (err m α j) 0 :=
      sum_le_sum fun j _ => w_le_max _ _ (hw j).1 (hw j).2
    have h2 : ∑ j ∈ range n, max (err m α j) 0 ≤ ∑ j ∈ range (5 + n), max (err m α j) 0 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (show n ≤ 5 + n by omega))
        (fun j _ _ => le_max_right _ _)
    have h3 : ∑ j ∈ range (5 + n), max (err m α j) 0 =
        ∑ j ∈ range 5, max (err m α j) 0 + ∑ j ∈ range n, max (err m α (5 + j)) 0 :=
      sum_range_add _ 5 n
    have h4 : ∑ j ∈ range n, max (err m α (5 + j)) 0 ≤ ∑ j ∈ range n, |err m α (5 + j)| :=
      sum_le_sum fun j _ => max_le (le_abs_self _) (abs_nonneg _)
    linarith

end OMA.Q11B61

open OMA.Q11B61 in
theorem OMA.solution : OMA.R_Bugeaud61_problem_10_61_R1_H1_R1.H2 := by
  intro m a hm8 _ ha2 hroot x hx n
  obtain ⟨ε, rfl⟩ := hx
  have ha0 : a ≠ 0 := by linarith
  have hd := root_diff ha0 hroot
  have ha8 : 8 ≤ a := by
    have : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    nlinarith [sq_nonneg a⁻¹]
  have ha1 : 1 < a := by linarith
  have hr8 : a⁻¹ ≤ 1 / 8 := by rw [← one_div a]; exact one_div_le_one_div_of_le (by norm_num) ha8
  have hr0 : 0 < a⁻¹ := by positivity
  obtain ⟨z, w, hw, hexp⟩ := expand ha1 (coef m) (err m a)
    (fun j => by simp only [err]; ring) (n + 1) ε
  obtain ⟨hL, hU⟩ := signed_bounds ha8 hroot (n + 1) w hw
  set S := ∑ j ∈ range (n + 1), w j * err m a j
  set C := cantorPoint a (fun j => ε (j + (n + 1)))
  have hsh := cantor_shift ha1 (fun j => ε (j + (n + 1)))
  obtain ⟨hC0, hC1⟩ := cantor_bounds ha1 (fun j => ε (j + 1 + (n + 1)))
  obtain ⟨hB0, hB1⟩ := cantor_bounds ha1 (fun j => ε (j + (n + 1)))
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  change C * a = _ + cantorPoint a (fun j => ε (j + 1 + (n + 1))) at hsh
  set C' := cantorPoint a (fun j => ε (j + 1 + (n + 1)))
  cases hb : ε (n + 1) with
  | false =>
    have h0 : dig (fun j => ε (j + (n + 1))) 0 = 0 := by simp [dig, hb]
    rw [h0, zero_mul, zero_add] at hsh
    -- C = C' / a ≤ a⁻¹
    have hCle : C ≤ a⁻¹ := by
      have : C = C' * a⁻¹ := by
        calc C = C * (a * a⁻¹) := by rw [hinv, mul_one]
          _ = C' * a⁻¹ := by rw [← mul_assoc, hsh]
      rw [this]; nlinarith
    refine ⟨z, ?_⟩
    rw [hexp]
    rw [abs_le]; constructor <;> linarith
  | true =>
    have h0 : dig (fun j => ε (j + (n + 1))) 0 = 1 := by simp [dig, hb]
    rw [h0, one_mul] at hsh
    have hCge : 1 - a⁻¹ ≤ C := by
      have : C = (a - 1 + C') * a⁻¹ := by
        calc C = C * (a * a⁻¹) := by rw [hinv, mul_one]
          _ = (a - 1 + C') * a⁻¹ := by rw [← mul_assoc, hsh]
      rw [this]
      have : (a - 1) * a⁻¹ = 1 - a⁻¹ := by rw [sub_mul, hinv, one_mul]
      nlinarith
    refine ⟨z + 1, ?_⟩
    rw [hexp]
    push_cast
    rw [abs_le]; constructor <;> linarith

import FormalConjectures.ErdosProblems.«252»

-- Credit: @senamakel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Real.Irrational

/-
Adapted from github.com/tokengr1nder/Erdos252 (commit 46b9fd26361faf669bcd7e4495e63678bfa6a735), (c) Tokengrinder, GPL-3.0.
This file is a derivative work and is distributed under the GNU General Public License, version 3 or later
(https://www.gnu.org/licenses/gpl-3.0.html). Changes: namespace renamed to OMA.E252, the final theorem
specialised to the lefttosolve statements, print-axioms commands removed. The proof is otherwise the original.
-/

namespace OMA.E252

open Filter
open scoped Nat BigOperators Topology ArithmeticFunction.sigma

noncomputable section

/-!
# Elementary prerequisites and the factorial tail

Rationality forces late factorial multiples to be integers, the divisor-sum
factorial series converges, an eventually integral null sequence is eventually
zero, and divisor pairing bounds the divisor count by a square root. On that
basis the reciprocal descending product gets a Stirling expansion of any
order with a nonnegative error, which splits the scaled `q15 k` tail into a
finite main term and an exact error that is `o(1/n)`.
-/

/-- The Erdős 252 factorial series is summable for every exponent `k`. -/
theorem q1 (k : ℕ) : Summable (fun n : ℕ ↦ (σ k n : ℝ) / (n ! : ℝ)) := by
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ (k + 1)))
  gcongr
  exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ k n).trans
    ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le (k + 1)).trans_eq (pow_right_comm 2 n (k + 1)))

theorem q2 {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, ∃ z : ℤ, f n = z) : ∀ᶠ n in atTop, f n = 0 := by
  filter_upwards [hint, hf.eventually (Metric.ball_mem_nhds 0 one_pos)] with n ⟨z, hz⟩ hs
  rw [hz, dist_zero_right, Real.norm_eq_abs] at hs
  simp [hz, Int.abs_lt_one_iff.mp (by exact_mod_cast hs)]

private theorem q3 (n : ℕ) (hn : 0 < n) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  let S := Finset.Icc 1 (Nat.sqrt n)
  have hcover : n.divisors ⊆ S ∪ S.image (n / ·) := fun d hd => by
    have hdvd := Nat.dvd_of_mem_divisors hd
    rcases Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' hdvd).symm with hsmall | hsmall
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hsmall⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n / d,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd), hsmall⟩,
        Nat.div_div_self hdvd hn.ne'⟩)
  refine (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans ?_)
  simpa [S, two_mul] using Finset.card_image_le (s := S) (f := (n / ·))

/-- Bounding every divisor by `n` and their number by a square root. -/
theorem q4 (k n : ℕ) (hn : 0 < n) : (σ k n : ℝ) ≤ 64 * (n : ℝ) ^ k * √(n : ℝ) := by
  have hnat : σ k n ≤ n.divisors.card * n ^ k := by
    simpa only [ArithmeticFunction.sigma_apply, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
      Finset.sum_le_sum (s := n.divisors) (fun d hd => Nat.pow_le_pow_left (Nat.divisor_le hd) k)
  have hcard : (n.divisors.card : ℝ) ≤ 64 * √(n : ℝ) :=
    (by exact_mod_cast q3 n hn : (n.divisors.card : ℝ) ≤ 2 * Nat.sqrt n).trans
      (by nlinarith [Real.nat_sqrt_le_real_sqrt (a := n), Real.sqrt_nonneg (n : ℝ)])
  calc (σ k n : ℝ) ≤ n.divisors.card * (n : ℝ) ^ k := by exact_mod_cast hnat
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg n) k)]

/-- The square-root growth majorant is still sublinear. -/
theorem tendsto_sqrt_div_nat : Tendsto (fun n : ℕ => √(n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- The reciprocal product centered at its largest factor. -/
def q5 (h : ℕ) (x : ℝ) : ℝ := 1 / ∏ j ∈ Finset.range h, (x - (j : ℝ))

/-- The Stirling expansion of the `j+1` factor product through reciprocal degree `L`. -/
def q6 (j L : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range L, (Nat.stirlingSecond i j : ℝ) / x ^ (i + 1)

/-- The exact remainder after the finite Stirling expansion. -/
def q7 (j L : ℕ) (x : ℝ) : ℝ := q5 (j + 1) x - q6 j L x

theorem q8 (h : ℕ) (x : ℝ) : q5 (h + 1) x = q5 h x / (x - (h : ℝ)) := by
  simp only [q5, Finset.prod_range_succ, div_div]

theorem q9 (x : ℝ) : q5 1 x = 1 / x := by simp [q5]

/-- The finite coefficient recurrence holds at every truncation order. -/
theorem q10 (j L : ℕ) (x : ℝ) : q6 (j + 1) (L + 1) x =
      (q6 j L x + ((j : ℝ) + 1) * q6 (j + 1) L x) / x := by
  simp only [q6, Finset.sum_range_succ', Nat.stirlingSecond_zero_succ, Nat.cast_zero,
    zero_div, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast [Nat.stirlingSecond_succ_succ]
  ring

/-- Consequently the exact errors obey a positive finite recurrence. -/
theorem q11 (j L : ℕ) (x : ℝ) (hx : x ≠ 0) (hxj : x - ((j : ℝ) + 1) ≠ 0) :
    q7 (j + 1) (L + 1) x =
      (q7 j L x + ((j : ℝ) + 1) * q7 (j + 1) L x) / x := by
  simp only [q7, q10, q8 (j + 1), Nat.cast_succ]
  field_simp
  ring

/-- A centered descending product is positive and its reciprocal is at most
`1/x` once all its factors other than `x` are at least one. -/
theorem q12 (h H : ℕ) (x : ℝ) (hh : 1 ≤ h) (hH : h ≤ H) (hx : (H : ℝ) ≤ x) :
    0 < q5 h x ∧ q5 h x ≤ 1 / x := by
  induction h, hh using Nat.le_induction with
  | base => rw [q9]; exact
    ⟨one_div_pos.mpr (lt_of_lt_of_le one_pos ((Nat.one_le_cast.mpr hH).trans hx)), le_rfl⟩
  | succ h hh ih =>
    have hdiff : (1 : ℝ) ≤ x - h := by linarith [(by exact_mod_cast hH : (h : ℝ) + 1 ≤ H)]
    have hb := ih (by omega)
    rw [q8]
    exact ⟨div_pos hb.1 (by linarith), (div_le_self hb.1.le hdiff).trans hb.2⟩

/-- The finite error bound is uniform over all product lengths `1..H`.
No convergence theorem or unproved asymptotic hypothesis is used. -/
theorem q13 (H L : ℕ) (x : ℝ) (hx : (H : ℝ) ≤ x) (j : ℕ) (hH : j + 1 ≤ H) :
    0 ≤ q7 j L x ∧ q7 j L x ≤ (H : ℝ) ^ L / x ^ (L + 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le (by exact_mod_cast (show 0 < H by omega)) hx
  induction L generalizing j with
  | zero =>
    have h := q12 (j + 1) H x j.succ_pos hH hx
    simpa [q7, q6] using And.intro h.1.le h.2
  | succ L ih =>
    obtain _ | j := j
    · simp [q7, q9, q6, Finset.sum_range_succ', Nat.stirlingSecond]
      positivity
    have hjR : (j : ℝ) + 2 ≤ H := by exact_mod_cast hH
    have hprev := ih j (by omega)
    have hcurr := ih (j + 1) hH
    rw [q11 j L x hxpos.ne' (by linarith : x - ((j : ℝ) + 1) ≠ 0)]
    refine ⟨div_nonneg (add_nonneg hprev.1 (mul_nonneg (by positivity) hcurr.1)) hxpos.le, ?_⟩
    rw [div_le_iff₀ hxpos, show (H : ℝ) ^ (L + 1) / x ^ (L + 1 + 1) * x = H * (H ^ L / x ^ (L + 1))
      by field_simp; ring]
    nlinarith [hprev.2, mul_le_mul_of_nonneg_left hcurr.2 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1),
      mul_le_mul_of_nonneg_right hjR (by positivity : 0 ≤ (H : ℝ) ^ L / x ^ (L + 1))]

/-- The generic descending product is exactly the actual ascending-factorial
denominator when centered at its largest factor. -/
theorem q14 (n h : ℕ) :
    q5 h ((n + h : ℕ) : ℝ) = 1 / ((n + 1).ascFactorial h : ℝ) := by
  rw [q5, ← Nat.add_descFactorial_eq_ascFactorial,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact congrArg (fun y : ℝ => 1 / y) (Finset.prod_congr rfl fun j hj =>
    (Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)).symm)

/-- The factorial divisor-sum series.  Its `n = 0` term is zero. -/
def q15 (k : ℕ) : ℝ := ∑' n : ℕ, (σ k n : ℝ) / (n ! : ℝ)

/-- The actual factorial-series prefix, excluding the term at `n`. -/
def q16 (k n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (σ k m : ℝ) / (m.factorial : ℝ)

/-- The actual factorial tail starting at `n`, scaled by `(n-1)!`. -/
def q17 (k n : ℕ) : ℝ := ((n - 1).factorial : ℝ) * (q15 k - q16 k n)

/-- One actual ascending-factorial term in the scaled tail. -/
def q18 (k n j : ℕ) : ℝ := (σ k (n + j) : ℝ) / (n.ascFactorial (j + 1) : ℝ)

/-- The generic finite Stirling expansion, in the `n!` indexing convention. -/
def q19 (k n : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1),
    (σ k (n + (j + 1)) : ℝ) * q6 j (k + 1) ((n + (j + 1) : ℕ) : ℝ)

/-- The exact error between the actual generic tail and its finite expansion. -/
def q20 (k n : ℕ) : ℝ := q17 k (n + 1) - q19 k n

/-- The omitted actual tail after `H` ascending-factorial terms. -/
def q21 (k n H : ℕ) : ℝ := ∑' r : ℕ, q18 k (n + 1) (r + H)

/-- The finite part of the actual expansion error. -/
def q22 (k n : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1),
    (σ k (n + (j + 1)) : ℝ) * q7 j (k + 1) ((n + (j + 1) : ℕ) : ℝ)

/-- The factorial-scaled actual prefix is integral for every exponent. -/
theorem q23 (k n : ℕ) :
    ∃ z : ℤ, ((n - 1).factorial : ℝ) * q16 k n = z := by
  refine ⟨((∑ m ∈ Finset.range n, ((n - 1).factorial / m.factorial) * σ k m : ℕ) : ℤ), ?_⟩
  push_cast [q16, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  push_cast [Nat.factorial_dvd_factorial (Nat.le_sub_one_of_lt (Finset.mem_range.mp hm))]
  field

/-- Rationality makes every sufficiently late actual scaled tail integral. -/
theorem q24 (k : ℕ) (hx : ¬ Irrational (q15 k)) :
    ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, q17 k n = z := by
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hx
  filter_upwards [eventually_ge_atTop (r.den + 1)] with n hn
  obtain ⟨c, hc⟩ := Nat.dvd_factorial r.pos (by omega : r.den ≤ n - 1)
  obtain ⟨zp, hzp⟩ := q23 k n
  refine ⟨(c : ℤ) * r.num - zp, ?_⟩
  rw [q17, mul_sub, hzp, hr, Rat.cast_def, hc]
  push_cast
  field_simp

private theorem q25 (k n j : ℕ) (hn : 0 < n) :
    ((n - 1).factorial : ℝ) * ((σ k (j + n) : ℝ) / ((j + n).factorial : ℝ)) = q18 k n j := by
  rw [Nat.add_comm j n, q18, mul_div_left_comm, show n + j = n + (j + 1) - 1 by omega,
    ← Nat.factorial_mul_ascFactorial' n (j + 1) hn, Nat.cast_mul, div_mul_eq_div_div,
    div_self (by positivity), mul_one_div]

theorem q26 (k n : ℕ) (hn : 0 < n) : HasSum (q18 k n) (q17 k n) := by
  rw [q17, q15, q16, ← (q1 k).sum_add_tsum_nat_add n,
    add_sub_cancel_left]
  exact (((summable_nat_add_iff n).2 (q1 k)).hasSum.mul_left _).congr_fun
    fun j => (q25 k n j hn).symm

theorem q27 (k n j : ℕ) : 0 ≤ q18 k n j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem q28 (k n H : ℕ) : 0 ≤ q21 k n H :=
  tsum_nonneg (fun r => q27 k (n + 1) (r + H))

/-- Exact decomposition of the generic actual expansion error into the
omitted infinite tail and the finite denominator remainders. -/
theorem q29 (k n : ℕ) : q20 k n = q21 k n (k + 1) + q22 k n := by
  unfold q20 q19 q22 q21 q7
  rw [← (q26 k (n + 1) (by omega)).tsum_eq,
    ← (q26 k (n + 1) (by omega)).summable.sum_add_tsum_nat_add (k + 1)]
  simp_rw [q14, mul_sub, Finset.sum_sub_distrib]
  simp only [q18, Nat.add_right_comm n 1, Nat.add_assoc, mul_one_div]
  ring

theorem q30 (k n : ℕ) : q17 k (n + 1) = q19 k n + q20 k n :=
  (add_sub_cancel _ _).symm

/-- The finite main term with both indices in the zero-based convention. -/
theorem q31 (k n : ℕ) : q19 k n =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1), (Nat.stirlingSecond i j : ℝ) *
          (σ k (n + (j + 1)) : ℝ) / ((n + (j + 1) : ℕ) : ℝ) ^ (i + 1) := by
  simp only [q19, q6, Finset.mul_sum, div_eq_mul_inv, mul_comm, mul_assoc,
    mul_left_comm]

theorem q32 (d n r : ℕ) (hd : 0 < d) :
    (n + 1 + (r + d)) ^ d * (n + 1) ^ (r + 1) ≤ d ^ d * (n + 1).ascFactorial (r + d + 1) := by
  have hlin : n + 1 + (r + d) ≤ d * (n + 1 + (r + 1)) := by
    nlinarith [Nat.mul_le_mul_right (n + r + 1) hd]
  calc _ ≤ (d ^ d * (n + 1 + (r + 1)).ascFactorial d) * (n + 1).ascFactorial (r + 1) :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hlin d).trans ((Nat.mul_pow _ _ _).le.trans
          (Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _))))
          (Nat.pow_succ_le_ascFactorial _ _)
    _ = _ := by rw [mul_assoc, Nat.mul_comm ((n + 1 + (r + 1)).ascFactorial d),
        Nat.ascFactorial_mul_ascFactorial, Nat.add_right_comm r 1 d]

theorem q33 (d n r : ℕ) (hd : 0 < d) :
    ((n + 1 + (r + d) : ℕ) : ℝ) ^ d / ((n + 1).ascFactorial (r + d + 1) : ℝ) ≤
      (d : ℝ) ^ d / ((n : ℝ) + 1) ^ (r + 1) := by
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.ascFactorial_pos n (r + d + 1)) (by positivity)]
  exact_mod_cast q32 d n r hd

theorem q34 (k n m : ℕ) (hnm : n + 1 ≤ m) :
    (σ k m : ℝ) ≤ (64 / √((n : ℝ) + 1)) * (m : ℝ) ^ (k + 1) := by
  rw [div_mul_eq_mul_div]
  calc _ ≤ 64 * (m : ℝ) ^ k * √(m : ℝ) := q4 k m (by omega)
    _ = 64 * (m : ℝ) ^ (k + 1) / √(m : ℝ) := by
      simp only [pow_succ, mul_assoc, mul_div_assoc, Real.div_sqrt]
    _ ≤ _ := by gcongr; exact_mod_cast hnm

/-- Every omitted actual term obeys a fixed geometric majorant. -/
theorem q35 (k n r : ℕ) : q18 k (n + 1) (r + (k + 1)) ≤
      (64 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((n : ℝ) + 1) ^ (r + 1) := by
  unfold q18
  refine (div_le_div_of_nonneg_right
    (q34 k n _ (by omega)) (Nat.cast_nonneg _)).trans ?_
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (q33 (k + 1) n r (by omega))
      (show 0 ≤ (64 : ℝ) / √((n : ℝ) + 1) by positivity)

theorem q36 (C : ℝ) (n : ℕ) (hn : 0 < n) :
    HasSum (fun r : ℕ => C / ((n : ℝ) + 1) ^ (r + 1)) (C / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  convert! HasSum.mul_left (C / ((n : ℝ) + 1))
    (hasSum_geometric_of_lt_one (by positivity) hq) using 1
  · ext r; simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]; ring
  · field_simp [hnR.ne']; ring

theorem q37 (k n : ℕ) (hn : 0 < n) : q21 k n (k + 1) ≤
      ((64 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) / (n : ℝ) := by
  have hs : Summable (fun r : ℕ => q18 k (n + 1) (r + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).2 (q26 k (n + 1) (by omega)).summable
  simpa only [q21, (q36 _ n hn).tsum_eq] using
    hs.tsum_le_tsum (q35 k n) (q36 _ n hn).summable

/-- The actual omitted tail is negligible after scaling by the base index. -/
theorem q38 (k n : ℕ) (hn : 0 < n) : ((n : ℝ) + 1) * q21 k n (k + 1) ≤
      128 * ((k + 1 : ℕ) : ℝ) ^ (k + 1) / √((n : ℝ) + 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left (q37 k n hn) (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_div_right_comm, show (128 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) /
    √((n : ℝ) + 1) = 2 * (64 / √((n : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) by ring]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

/-- Each scaled finite remainder is bounded by the same vanishing square-root majorant. -/
theorem q39 (k n j : ℕ) (hn : k + 1 ≤ n) (hj : j < k + 1) :
    ‖((n : ℝ) + 1) * (σ k (n + (j + 1)) : ℝ) *
      q7 j (k + 1) ((n + (j + 1) : ℕ) : ℝ)‖ ≤
        (64 * ((k : ℝ) + 1) ^ (k + 1)) / √((n : ℝ) + 1) := by
  have hx : (0 : ℝ) < ((n + (j + 1) : ℕ) : ℝ) := by positivity
  have he := q13 (k + 1) (k + 1) ((n + (j + 1) : ℕ) : ℝ)
    (by exact_mod_cast (show k + 1 ≤ n + (j + 1) by omega)) j (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) he.1)]
  calc
    _ ≤ ((n + (j + 1) : ℕ) : ℝ) *
        ((64 / √((n : ℝ) + 1)) * ((n + (j + 1) : ℕ) : ℝ) ^ (k + 1)) *
        (((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((n + (j + 1) : ℕ) : ℝ) ^ (k + 1 + 1)) := by
      exact mul_le_mul (mul_le_mul (by norm_cast; omega)
        (q34 k n _ (by omega)) (by positivity) hx.le)
        he.2 he.1 (by positivity)
    _ = _ := by push_cast; field_simp; ring

/-- The finite sum of scaled remainders and the omitted tail both tend to zero. -/
theorem q40 (k : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * q20 k n) atTop (𝓝 0) := by
  have hlim (C : ℝ) :
      Tendsto (fun n : ℕ => C / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_apply, Real.sqrt_div_self',
      mul_one_div, mul_zero] using
        (tendsto_sqrt_div_nat.comp (tendsto_add_atTop_nat 1)).const_mul C
  have hf := tendsto_finsetSum (Finset.range (k + 1)) fun j hj =>
    squeeze_zero_norm' ((eventually_ge_atTop (k + 1)).mono fun n hn =>
      q39 k n j hn (Finset.mem_range.mp hj)) (hlim _)
  have ho := squeeze_zero'
    (Eventually.of_forall fun n : ℕ =>
      mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (q28 k n (k + 1)))
    ((eventually_ge_atTop 1).mono fun n hn => q38 k n hn) (hlim _)
  simpa only [q29, q22, Finset.mul_sum, mul_add, mul_assoc,
    Finset.sum_const_zero, add_zero] using ho.add hf

theorem q41 (k : ℕ) : Tendsto (q20 k) atTop (𝓝 0) := by
  simpa only [mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero (R := ℝ) _)] using
    (q40 k).div_atTop
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))

/-!
# Divisor-phase means along arithmetic progressions

Over one period the congruence `d | Q*j+A` has `gcd(d,Q)` solutions when that
gcd divides `A`, so each reciprocal-divisor term has mean `gcd(d,Q)/d^(k+1)`.
Refining by a fresh prime rescales the mean by an exact factor, and two
refinements separating one isolated shift forbid a zero limit of the weighted
phase sum, in every positive degree including degree one.
-/

/-- A coprime affine congruence has a normalized solution. -/
theorem q42 {d Q A : ℕ} (hd : 0 < d) (hcop : Nat.Coprime Q d) :
    ∃ v < d, d ∣ Q * v + A := by
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨(-(A : ZMod d) * (Q : ZMod d)⁻¹).val, ZMod.val_lt _, (ZMod.natCast_eq_zero_iff _ d).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, mul_left_comm, ZMod.coe_mul_inv_eq_one Q hcop, mul_one, neg_add_cancel]

/-- Once a coprime affine congruence has a solution, its whole solution set is one residue class. -/
theorem q43 {d Q A v : ℕ} (hcop : Nat.Coprime Q d) (hv : d ∣ Q * v + A) (j : ℕ) :
    d ∣ Q * j + A ↔ j ≡ v [MOD d] :=
  ⟨fun hj => Nat.ModEq.cancel_left_of_coprime hcop.symm.gcd_eq_one
      (Nat.ModEq.add_right_cancel' A (hj.modEq_zero_nat.trans hv.modEq_zero_nat.symm)),
    fun hj => Nat.modEq_zero_iff_dvd.mp (((hj.mul_left Q).add_right A).trans hv.modEq_zero_nat)⟩

def phase (k n : ℕ) : ℝ := (σ k n : ℝ) / (n : ℝ) ^ k

def q44 (k d n : ℕ) : ℝ := if d ∣ n then 1 / (d : ℝ) ^ k else 0

/-- The exact progression mean of one reciprocal-divisor term. -/
def q45 (k Q A d : ℕ) : ℝ :=
  if Nat.gcd d Q ∣ A then (Nat.gcd d Q : ℝ) / (d : ℝ) ^ (k + 1) else 0

def q46 (k Q A : ℕ) : ℝ := ∑' d : ℕ, q45 k Q A d

/-- The phase is the finite sum of its reciprocal divisor powers. -/
theorem q47 (k : ℕ) {n : ℕ} (hn : 0 < n) :
    HasSum (fun d => q44 k d n) (phase k n) := by
  have hsum : phase k n = ∑ d ∈ n.divisors, q44 k d n := by
    rw [phase, ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [q44, if_pos (Nat.dvd_of_mem_divisors hd), Nat.cast_pow,
      Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd), div_pow, div_right_comm,
      div_self (by positivity : (n : ℝ) ^ k ≠ 0)]
  rw [hsum]
  exact hasSum_sum_of_ne_finset_zero fun d hd =>
    if_neg fun h => hd (Nat.mem_divisors.mpr ⟨h, hn.ne'⟩)

/-- Partial sums along the progression just count the affine solutions. -/
theorem q48 (k Q A d N : ℕ) :
    (∑ n ∈ Finset.range N, q44 k d (Q * n + A)) / (N : ℝ) =
      (((Finset.range N).filter (fun n => d ∣ Q * n + A)).card : ℝ) / (N : ℝ) / (d : ℝ) ^ k := by
  simp only [q44, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- One residue class has exactly its reciprocal density. -/
private theorem q49 {r : ℕ} (hr : 0 < r) (v : ℕ) :
    Tendsto (fun N : ℕ => (Nat.count (· ≡ v [MOD r]) N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (r : ℝ))) := by
  have hε : Tendsto (fun N : ℕ => (if v % r < N % r then (1 : ℝ) else 0) / (N : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun N => by positivity) (fun N => by gcongr; split_ifs <;> norm_num)
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have key (N : ℕ) : (Nat.count (· ≡ v [MOD r]) N : ℝ) / (N : ℝ) =
      ((N / r : ℕ) : ℝ) / (N : ℝ) + (if v % r < N % r then (1 : ℝ) else 0) / (N : ℝ) := by
    rw [Nat.count_modEq_card N hr v]
    split_ifs <;> push_cast <;> ring
  simpa only [key, add_zero, Function.comp_def, one_div_mul_eq_div, Nat.floor_div_eq_div] using
    ((tendsto_nat_floor_mul_div_atTop (a := (1 : ℝ) / (r : ℝ))
      (div_pos zero_lt_one (Nat.cast_pos.mpr hr)).le).comp tendsto_natCast_atTop_atTop).add hε

/-- Each reciprocal-divisor term has the exact local gcd mean. -/
theorem q50 {k : ℕ} (hk : 0 < k) (Q A d : ℕ) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, q44 k d (Q * n + A)) / (N : ℝ)) atTop
      (𝓝 (q45 k Q A d)) := by
  simp_rw [q48, q45]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [zero_pow hk.ne', zero_pow (Nat.succ_ne_zero k)]
  by_cases hcompat : Nat.gcd d Q ∣ A
  · have hg : 0 < Nat.gcd d Q := Nat.gcd_pos_of_pos_left Q hd
    have hgd : Nat.gcd d Q ∣ d := Nat.gcd_dvd_left d Q
    have hr : 0 < d / Nat.gcd d Q := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
    have hcop : Nat.Coprime (Q / Nat.gcd d Q) (d / Nat.gcd d Q) :=
      (Nat.coprime_div_gcd_div_gcd hg).symm
    obtain ⟨v, -, hv⟩ := q42 (A := A / Nat.gcd d Q) hr hcop
    have hv' (j : ℕ) : d ∣ Q * j + A ↔ j ≡ v [MOD d / Nat.gcd d Q] := by
      rw [← q43 hcop hv j, Nat.div_dvd_iff_dvd_mul hgd hg, Nat.mul_add,
        ← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d Q), Nat.mul_div_cancel' hcompat]
    simp_rw [hv', ← Nat.count_eq_card_filter_range, if_pos hcompat]
    convert (q49 hr v).div_const ((d : ℝ) ^ k) using 2
    rw [Nat.cast_div hgd (Nat.cast_ne_zero.mpr hg.ne'), one_div_div, div_div, pow_succ,
      mul_comm ((d : ℝ) ^ k)]
  · have hzero (n : ℕ) : ¬ d ∣ Q * n + A := fun h => hcompat
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d Q) n)).mpr
        ((Nat.gcd_dvd_left d Q).trans h))
    simp [hzero, hcompat]

/-- Positive affine values that are divisible by `d` inject into the multiples
of `d` up to the largest value. -/
theorem q51 {Q A d : ℕ} (hQ : 0 < Q) (hA : 0 < A) (N : ℕ) :
    ((Finset.range N).filter (fun n => d ∣ Q * n + A)).card ≤ (Q * N + A) / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  refine Finset.card_le_card_of_injOn (fun n => Q * n + A) (fun n hn => ?_)
    (fun n _ m _ h => Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel h))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
  exact ⟨⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul_left Q hn.1.le) A⟩, hn.2⟩

theorem q52 {k Q A : ℕ} (hk : 0 < k) (hQ : 0 < Q) (hA : 0 < A) (d N : ℕ) :
    ‖(∑ n ∈ Finset.range N, q44 k d (Q * n + A)) / (N : ℝ)‖ ≤
      ((Q + A : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) := by
  rw [q48]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, div_zero, zero_div, norm_zero]; positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [zero_pow hk.ne', zero_pow (Nat.succ_ne_zero k)]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul : (((Finset.range N).filter (fun n => d ∣ Q * n + A)).card : ℝ) * d ≤
      ((Q + A : ℕ) : ℝ) * N := by
    have hcard := q51 hQ hA N (d := d)
    exact_mod_cast (Nat.mul_le_mul_right d hcard).trans
      ((Nat.div_mul_le_self _ _).trans (by nlinarith))
  rw [div_div, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hmul (pow_nonneg hdR.le k)]

theorem q53 {k Q : ℕ} (hQ : 0 < Q) (A d : ℕ) :
    0 ≤ q45 k Q A d ∧ q45 k Q A d ≤ (Q : ℝ) / (d : ℝ) ^ (k + 1) := by
  unfold q45
  split_ifs <;> refine ⟨by positivity, ?_⟩ <;>
    first | positivity | (gcongr; exact_mod_cast Nat.gcd_le_right d hQ)

theorem q54 {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) (A : ℕ) : Summable (q45 k Q A) :=
  .of_nonneg_of_le (fun d => (q53 hQ A d).1) (fun d => (q53 hQ A d).2)
    (by simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).mul_left (Q : ℝ))

/-- The actual phase averages along any positive arithmetic progression. -/
theorem q55 {k Q A : ℕ} (hk : 0 < k) (hQ : 0 < Q) (hA : 0 < A) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, phase k (Q * n + A)) / (N : ℝ)) atTop
      (𝓝 (q46 k Q A)) := by
  have hs : Summable (fun d : ℕ => ((Q + A : ℕ) : ℝ) / (d : ℝ) ^ (k + 1)) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).mul_left ((Q + A : ℕ) : ℝ)
  refine (tendsto_tsum_of_dominated_convergence hs (fun d => q50 hk Q A d)
    (Eventually.of_forall (fun N d => q52 hk hQ hA d N))).congr'
    (Eventually.of_forall fun N => ?_)
  rw [tsum_div_const, (hasSum_sum fun n _ => q47 k (by omega : 0 < Q * n + A)).tsum_eq]

theorem q56 {ι : Type*} [Fintype ι]
    (r : ι → ℕ) (i₀ : ι) (Q A : ℕ) (hQ : 0 < Q) (hrpos : ∀ i, 0 < r i) :
    ∃ L : ℕ, L.Prime ∧ Q.Coprime L ∧ ∃ v₀ v₁ : ℕ,
      (∀ i, ¬ L ∣ Q * v₀ + A + r i) ∧ (∀ i, L ∣ Q * v₁ + A + r i ↔ r i = r i₀) := by
  classical
  obtain ⟨L, hbound, hp⟩ := Nat.exists_infinite_primes (Q + Finset.univ.sup r + 1)
  have hrL (i : ι) : r i < L := by have := Finset.le_sup (f := r) (Finset.mem_univ i); omega
  have hcop : Q.Coprime L := (Nat.coprime_of_lt_prime hQ.ne' (by omega) hp).symm
  obtain ⟨v₀, -, hv₀⟩ := q42 (A := A) hp.pos hcop
  obtain ⟨v₁, -, hv₁⟩ := q42 (A := A + r i₀) hp.pos hcop
  rw [← Nat.add_assoc] at hv₁
  refine ⟨L, hp, hcop, v₀, v₁, fun i hi => ?_, fun i => ⟨fun hi => ?_, fun h => by rwa [h]⟩⟩
  · exact Nat.not_dvd_of_pos_of_lt (hrpos i) (hrL i) ((Nat.dvd_add_iff_right hv₀).mpr hi)
  · exact (Nat.ModEq.add_left_cancel' _
      (hi.modEq_zero_nat.trans hv₁.modEq_zero_nat.symm)).eq_of_lt_of_lt (hrL i) (hrL i₀)

/-- Finite weighted sums commute with limits of their Cesaro averages. -/
theorem q57 {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) (c μ : ι → ℝ)
    (hμ : ∀ i, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f i n) / (N : ℝ)) atTop (𝓝 (μ i))) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, ∑ i, c i * f i n) / (N : ℝ)) atTop
      (𝓝 (∑ i, c i * μ i)) := by
  simpa only [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul, ← Finset.mul_sum, mul_assoc] using
    tendsto_finsetSum Finset.univ (fun i _ => (hμ i).const_mul (c i))

/-- The prime's local gcd is either the prime or one. -/
theorem q58 {ell : ℕ} (hp : ell.Prime) (d : ℕ) :
    Nat.gcd d ell = if ell ∣ d then ell else 1 := by
  by_cases h : ell ∣ d
  · simp [h, Nat.gcd_eq_right h]
  · simpa [h] using (hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one

theorem q59 (k : ℕ) {Q ell : ℕ} (hell : 0 < ell) (hc : ell.Coprime Q) (A : ℕ) :
    (∑' d : ℕ, if ell ∣ d then q45 k Q A d else 0) = q46 k Q A / (ell : ℝ) ^ (k + 1) := by
  have hs : Function.support (fun d : ℕ => if ell ∣ d then q45 k Q A d else 0) ⊆
      Set.range (ell * ·) := by simp [Set.mem_range, dvd_def, eq_comm]
  simpa [q45, hc.gcd_mul_left_cancel, mul_pow, ite_div, div_div, mul_comm, q46,
    ← tsum_div_const] using ((mul_right_injective₀ hell.ne').tsum_eq hs).symm

theorem q60 (k : ℕ) {Q ell : ℕ} (hp : ell.Prime) (hc : ell.Coprime Q) (B d : ℕ) :
    q45 k (Q * ell) B d = q45 k Q B d +
        (if ell ∣ B then (ell : ℝ) - 1 else -1) * (if ell ∣ d then q45 k Q B d else 0) := by
  simp only [q45, hc.symm.gcd_mul, q58 hp]
  have hprod : Nat.gcd d Q * ell ∣ B ↔ Nat.gcd d Q ∣ B ∧ ell ∣ B :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => (hc.symm.gcd_left d).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  split_ifs <;> simp_all; ring

/-- The exact fresh-prime refinement factor holds in every positive degree. -/
theorem q61 {k Q A B ell : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hp : ell.Prime) (hc : ell.Coprime Q) (hAB : Nat.ModEq Q B A) :
    q46 k (Q * ell) B = q46 k Q A *
        (1 - 1 / (ell : ℝ) ^ (k + 1) + if ell ∣ B then 1 / (ell : ℝ) ^ k else 0) := by
  have hs := q54 hk hQ B
  have hm : Summable (fun d => if ell ∣ d then q45 k Q B d else 0) :=
    hs.summable_of_eq_zero_or_self (fun d => by by_cases h : ell ∣ d <;> simp [h])
  rw [← (show q46 k Q B = q46 k Q A from
    tsum_congr fun d => by simp only [q45, hAB.dvd_iff (Nat.gcd_dvd_right d Q)])]
  change (∑' d, q45 k (Q * ell) B d) = _
  simp_rw [q60 k hp hc B]
  rw [hs.tsum_add (hm.mul_left _), tsum_mul_left, q59 k hp.pos hc]
  change q46 k Q B + _ = _
  have he : (ell : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  split_ifs <;> simp only [pow_succ] <;> field_simp <;> ring

/-- Every positive degree has the unconditional isolated-shift obstruction.
A fresh prime supplies two refined subprogressions, one missing every shift
and one hitting exactly the distinguished shift. Their weighted phase means
differ by a nonzero amount, so both cannot be the same zero limit. -/
theorem q62 {k : ℕ} (hk : 0 < k)
    {ι : Type*} [Fintype ι] (r : ι → ℕ) (c : ι → ℝ) (i₀ : ι) (Q A : ℕ)
    (hQ : 0 < Q) (hrpos : ∀ i, 0 < r i)
    (hunique : ∀ i, r i = r i₀ → i = i₀) (hc : c i₀ ≠ 0) :
    ¬ Tendsto (fun n : ℕ => ∑ i, c i * phase k (Q * n + A + r i)) atTop (𝓝 0) := by
  classical
  obtain ⟨L, hp, hcop, v₀, v₁, hmiss, hhit⟩ := q56 r i₀ Q A hQ hrpos
  have hLR : (0 : ℝ) < L := by exact_mod_cast hp.pos
  intro hz
  have hmean (v : ℕ) (i : ι) : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, phase k (Q * (L * n + v) + A + r i)) / (N : ℝ)) atTop
      (𝓝 (q46 k Q (A + r i) *
        (1 - 1 / (L : ℝ) ^ (k + 1) + if L ∣ Q * v + A + r i then 1 / (L : ℝ) ^ k else 0))) := by
    have hh := q55 hk (Nat.mul_pos hQ hp.pos)
      (by have := hrpos i; omega : 0 < Q * v + (A + r i))
    rw [q61 (A := A + r i) hk hQ hp hcop.symm (by simp [Nat.ModEq])] at hh
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hh
  have heq (v : ℕ) := tendsto_nhds_unique (q57 _ c _ (hmean v))
    (by simpa only [div_eq_mul_inv, mul_comm, Function.comp_def, id_eq] using
      (hz.comp ((tendsto_add_atTop_nat v).comp (tendsto_id.const_mul_atTop' hp.pos))).cesaro)
  have h₀ := heq v₀
  have h₁ := heq v₁
  simp only [hmiss, hhit, ↓reduceIte, add_zero] at h₀ h₁
  have hr (i : ι) : r i = r i₀ ↔ i = i₀ := ⟨hunique i, fun h => h ▸ rfl⟩
  simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, hr, h₀] at h₁
  have hdiff : c i₀ * q46 k Q (A + r i₀) * (1 / (L : ℝ) ^ k) = 0 := by
    simpa [mul_assoc] using h₁
  refine (mul_ne_zero (mul_ne_zero hc (lt_of_lt_of_le one_pos ?_).ne') (by positivity)) hdiff
  simpa [q46, q45] using
    (q54 hk hQ (A + r i₀)).le_tsum 1 fun d _ => (q53 hQ _ d).1

/-!
# The dilation grid, the final-order q97, and the forced zero limit

The dimension `k`, radix `k+2`, factorial spacing and all grid coordinates
remain symbolic; the grid has pairwise coprime multipliers, positive shifts,
an isolated final shift at the zero vertex and compatible squared-modulus
congruences. Signed binomial cube weights cancel every shifted core of degree
at most `k`, leaving a weighted reciprocal-shift sum of the normalized divisor
phase. Eventual integrality of the weighted tail then forces that q97 to
tend to zero along one CRT progression.
-/

/-- The signed binomial row for a forward difference of arbitrary order. -/
def q63 (order : ℕ) (i : Fin (order + 1)) : ℤ :=
  (-1) ^ (order - (i : ℕ)) * Nat.choose order (i : ℕ)

/-- All polynomial moments below the difference order vanish. -/
theorem q64 {order ell : ℕ} (hell : ell < order) (z d : ℝ) :
    (∑ i : Fin (order + 1), (q63 order i : ℝ) * (z + d * (i : ℕ)) ^ ell) = 0 := by
  have hh := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := (Polynomial.C d * Polynomial.X + Polynomial.C z) ^ ell) (n := order)
    ((Polynomial.natDegree_pow_le_of_le ell Polynomial.natDegree_linear_le).trans_lt (by omega))) 0
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range] at hh
  simpa [q63, add_comm] using hh

/-- The product weight of one cube vertex. -/
def q65 (order : ℕ) {n : ℕ} (e : Fin n → Fin (order + 1)) : ℤ :=
  ∏ j : Fin n, q63 order (e j)

/-- A coordinate absent from the test argument kills every core of degree
below the difference order. -/
theorem q66 {order ell : ℕ} (hell : ell < order) {n : ℕ}
    (d c : Fin n → ℝ) (i : Fin n) (hc : c i = 0) (g : ℝ → ℝ) (p q : ℝ) :
    (∑ e : Fin n → Fin (order + 1), (q65 order e : ℝ) *
      ((p + ∑ a, d a * (e a : ℕ)) ^ ell * g (q + ∑ a, c a * (e a : ℕ)))) = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [← (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin (order + 1)) i).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.insertNthEquiv, Equiv.coe_fn_mk, q65,
      Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Int.cast_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hm := congrArg (fun x : ℝ => x * ((q65 order e : ℝ) *
        g (q + ∑ b : Fin n, c (i.succAbove b) * (e b : ℕ))))
      (q64 hell (p + ∑ b : Fin n, d (i.succAbove b) * (e b : ℕ)) (d i))
    simp only [hc, zero_mul, zero_add, Finset.sum_mul, q65] at hm ⊢
    exact (Finset.sum_congr rfl fun a _ => by ring).trans hm

abbrev q67 (k : ℕ) := Fin k → Fin (k + 2)

def q68 (k : ℕ) : ℕ := (k + 2) ^ k - 1

def q69 (k : ℕ) : ℕ := (q68 k).factorial

def q70 (k : ℕ) : ℕ := 1 + k * q69 k * q68 k

def q71 (k : ℕ) (e : q67 k) : ℕ := ∑ j : Fin k, (e j).val * (k + 2) ^ j.val

def q72 (k : ℕ) (e : q67 k) : ℕ :=
  ∑ j : Fin k, (j.val + 1) * (e j).val * (k + 2) ^ j.val

def q73 (k : ℕ) (e : q67 k) : ℕ := q70 k + q69 k * q71 k e

def q74 (k : ℕ) (e : q67 k) : ℕ := q69 k * q72 k e

def q75 (k : ℕ) (e : q67 k) (j : ℕ) : ℕ := (j + 1) * q73 k e - q74 k e

def q76 (k : ℕ) : q67 k := fun _ => 0

def q77 (k : ℕ) : ℕ := ∏ e : q67 k, (q73 k e) ^ 2

/-- Every symbolic radix index lies in the prescribed finite interval. -/
theorem q78 (k : ℕ) (e : q67 k) : q71 k e ≤ q68 k :=
  Nat.le_sub_one_of_lt (finFunctionFinEquiv e).isLt

/-- Fixed-length radix encodings distinguish all vertices. -/
theorem q79 (k : ℕ) : Function.Injective (q71 k) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

theorem q80 (k : ℕ) : q71 k (q76 k) = 0 := by simp [q71, q76]

/-- The coordinate-weighted index is at most the dimension times the index. -/
theorem q81 (k : ℕ) (e : q67 k) :
    q72 k e ≤ k * q71 k e := by
  simp only [q72, q71, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [mul_assoc] using Nat.mul_le_mul_right ((e j).val * (k + 2) ^ j.val) j.isLt

theorem q82 (k : ℕ) (e : q67 k) : 0 < q73 k e :=
  Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _

/-- Each multiplier is one modulo the factorial spacing. -/
theorem q83 (k : ℕ) (e : q67 k) :
    Nat.Coprime (q73 k e) (q69 k) := by
  simp only [q73, q70, Nat.coprime_add_mul_left_left, Nat.coprime_add_mul_right_left,
    Nat.mul_right_comm k (q69 k) (q68 k), Nat.coprime_one_left_eq_true]

private theorem q84 {k : ℕ} {e f : q67 k}
    (hef : q71 k e < q71 k f) : Nat.Coprime (q73 k e) (q73 k f) := by
  apply Nat.coprime_of_dvd
  intro l hl hle hlf
  have hlD : Nat.Coprime l (q69 k) := (q83 k e).coprime_dvd_left hle
  have hd := Nat.dvd_sub hlf hle
  simp only [q73, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at hd
  have hdiff : l ∣ q71 k f - q71 k e := hlD.dvd_mul_left.mp hd
  have hlF : l ≤ q68 k := (Nat.le_of_dvd (Nat.sub_pos_of_lt hef) hdiff).trans
      ((Nat.sub_le _ _).trans (q78 k f))
  exact (hl.coprime_iff_not_dvd.mp hlD) (Nat.dvd_factorial hl.pos hlF)

/-- The complete symbolic-dimensional grid has pairwise coprime multipliers. -/
theorem q85 (k : ℕ) :
    Pairwise (fun e f : q67 k => Nat.Coprime (q73 k e) (q73 k f)) :=
  fun _ _ hef => (lt_or_gt_of_ne fun h => hef (q79 k h)).elim
    q84 fun h => (q84 h).symm

/-- Every offset is smaller than the base multiplier. -/
theorem q86 (k : ℕ) (e : q67 k) : q74 k e < q70 k := by
  have hDW := Nat.mul_le_mul_left (q69 k) (q81 k e)
  have hDI := Nat.mul_le_mul_left (q69 k * k) (q78 k e)
  unfold q74 q70
  nlinarith

theorem q87 (k : ℕ) (e : q67 k) (j : ℕ) : 0 < q75 k e j :=
  Nat.sub_pos_of_lt ((q86 k e).trans_le
    ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ j.succ_pos)))

/-- Natural subtraction in the shift expression is exact. -/
theorem q88 (k : ℕ) (e : q67 k) (j : ℕ) :
    q75 k e j + q74 k e = (j + 1) * q73 k e :=
  Nat.sub_add_cancel (Nat.lt_of_sub_pos (q87 k e j)).le

/-- Among all vertices and all orders at most `k`, the distinguished shift
`(k+1) * base` occurs exactly once: at the zero vertex and the final order. -/
theorem q89 {k : ℕ} (e : q67 k) {j : ℕ} (hj : j ≤ k) :
    q75 k e j = (k + 1) * q70 k ↔ e = q76 k ∧ j = k := by
  have hs := q88 k e j
  have hW := Nat.mul_le_mul_left (q69 k) (q81 k e)
  have hI := Nat.mul_le_mul_left (q69 k * k) (q78 k e)
  constructor
  · intro he
    rw [he] at hs
    unfold q74 q73 q70 at hs
    have hjk : j = k := by
      by_contra hne
      nlinarith [Nat.mul_le_mul_right
        (1 + k * q69 k * q68 k + q69 k * q71 k e)
        (by omega : j + 1 ≤ k)]
    rw [hjk] at hs
    refine ⟨q79 k (.trans ?_ (q80 k).symm), hjk⟩
    exact (Nat.mul_eq_zero.mp
      (by nlinarith : q69 k * q71 k e = 0)).resolve_left (Nat.factorial_ne_zero _)
  · rintro ⟨rfl, rfl⟩
    simp [q75, q73, q74, q71, q72, q76]

theorem q90 (k : ℕ) : 0 < q77 k :=
  Finset.prod_pos (fun e _ => pow_pos (q82 k e) 2)

def q91 (k : ℕ) (e : q67 k) : ℤ := q65 (k + 1) e

theorem q92 (k : ℕ) (e : q67 k) : (q73 k e : ℝ) = (q70 k : ℝ) +
      ∑ i : Fin k, (q69 k : ℝ) * ((k : ℝ) + 2) ^ i.val * (e i).val := by
  simp only [q73, q71, Finset.mul_sum, mul_comm, mul_left_comm]
  push_cast
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  ring

theorem q93 (k : ℕ) (e : q67 k) (j : ℕ) :
    (q75 k e j : ℝ) = ((j : ℝ) + 1) * q70 k + ∑ i : Fin k, ((j : ℝ) - i.val) *
        ((q69 k : ℝ) * ((k : ℝ) + 2) ^ i.val) * (e i).val := by
  rw [show (q75 k e j : ℝ) = ((j : ℝ) + 1) * q73 k e - q74 k e from
    eq_sub_of_add_eq (by exact_mod_cast q88 k e j), q92]
  unfold q74 q72
  push_cast
  simp only [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Actual integer weights cancel every real-valued shifted core through degree `k`. -/
theorem q94 {k j ell : ℕ} (hj : j < k) (hell : ell ≤ k) (g : ℕ → ℝ) :
    (∑ e : q67 k, (q91 k e : ℝ) *
      ((q73 k e : ℝ) ^ ell * g (q75 k e j))) = 0 := by
  simpa only [← q92, ← q93, Nat.floor_natCast,
    q91] using
    q66 (Nat.lt_succ_of_le hell)
      (fun i : Fin k => (q69 k : ℝ) * ((k : ℝ) + 2) ^ i.val)
      (fun i : Fin k => ((j : ℝ) - i.val) *
        ((q69 k : ℝ) * ((k : ℝ) + 2) ^ i.val))
      ⟨j, hj⟩ (by simp) (fun z => g ⌊z⌋₊) (q70 k) (((j : ℝ) + 1) * q70 k)

def q95 (k : ℕ) (e : q67 k) (j : ℕ) : ℝ :=
  (q91 k e : ℝ) * (q73 k e : ℝ) ^ (k + 1) * (Nat.stirlingSecond k j : ℝ)

def q96 (k N : ℕ) : ℝ := ∑ e : q67 k, ∑ j ∈ Finset.range (k + 1),
    q95 k e j * phase k (N + q75 k e j) / ((N + q75 k e j : ℕ) : ℝ)

def q97 (k N : ℕ) : ℝ :=
  ∑ e : q67 k, ∑ j ∈ Finset.range (k + 1), q95 k e j * phase k (N + q75 k e j)

/-- Direct cancellation of the expanded vertex sum leaves only the top denominator order. -/
theorem q98 (k N : ℕ) :
    (∑ e : q67 k, (q91 k e : ℝ) *
      (∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
        (Nat.stirlingSecond i j : ℝ) * (q73 k e : ℝ) ^ (i + 1) *
          (σ k (N + q75 k e j) : ℝ) / ((N + q75 k e j : ℕ) : ℝ) ^ (i + 1))) =
      q96 k N := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (by simp)]
  · rw [Finset.sum_comm]
    simp only [q96, q95, phase, pow_succ, div_eq_mul_inv,
      mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  · intro i hi hne
    refine Finset.sum_eq_zero fun j hj => ?_
    have hik := Finset.mem_range.mp hi
    have hjk := Finset.mem_range.mp hj
    by_cases hlt : j < k
    · have hc := congrArg ((Nat.stirlingSecond i j : ℝ) * ·)
        (q94 hlt (by omega : i + 1 ≤ k)
          (fun s => (σ k (N + s) : ℝ) / ((N + s : ℕ) : ℝ) ^ (i + 1)))
      simpa only [mul_zero, Finset.mul_sum, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm] using hc
    · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : i < j)]

/-- The raw divisor phase is sublinear even in degrees zero and one. -/
theorem q99 (k : ℕ) :
    Tendsto (fun n : ℕ => phase k n / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold phase; positivity) ?_
    (by simpa only [mul_zero] using tendsto_sqrt_div_nat.const_mul (64 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : (σ k n : ℝ) / (n : ℝ) ^ k ≤ 64 * √(n : ℝ) := (div_le_iff₀ (by positivity)).mpr
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using q4 k n (by omega))
  simpa only [phase, mul_div_assoc] using
    div_le_div_of_nonneg_right hs (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

/-- Every fixed coefficient and shift preserves the vanishing ratio limit. -/
theorem q100 (k : ℕ) (e : q67 k) (h : ℕ) :
    Tendsto (fun N : ℕ => q95 k e h * phase k (N + q75 k e h) /
        ((N + q75 k e h : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_div_assoc, Function.comp_apply] using ((q99 k).comp
      (tendsto_add_atTop_nat (q75 k e h))).const_mul (q95 k e h)

/-- The complete actual surviving main term tends to zero. -/
theorem q101 (k : ℕ) : Tendsto (q96 k) atTop (𝓝 0) := by
  unfold q96
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun e _ =>
    tendsto_finsetSum (Finset.range (k + 1)) fun h _ => q100 k e h

/-- Multiplying the main expression by `N` differs from the q97 by a
finite sum of vanishing terms. -/
theorem q102 (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) * q96 k N - q97 k N) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum Finset.univ fun e _ => tendsto_finsetSum (Finset.range (k + 1))
    fun h _ => (q100 k e h).neg.mul_const (q75 k e h : ℝ)
  simp only [neg_zero, zero_mul, Finset.sum_const_zero] at hh
  refine hh.congr fun N => ?_
  unfold q96 q97
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h hh => ?_
  have hx : ((N + q75 k e h : ℕ) : ℝ) ≠ 0 := by have := q87 k e h; positivity
  field_simp
  push_cast
  ring

theorem q103 (Q A : ℕ) (hQ : 0 < Q) :
    Tendsto (fun t : ℕ => A + Q * t) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) (tendsto_id.const_mul_atTop' hQ)

def q104 (k N : ℕ) (e : q67 k) : ℕ := (N - q74 k e) / q73 k e

def q105 (k N : ℕ) : Prop :=
  ∀ e : q67 k, N ≡ q74 k e [MOD (q73 k e) ^ 2]

/-- Exact conversion of a shifted quotient into the common shifted argument. -/
theorem q106 (k N : ℕ) (e : q67 k) (hN : q74 k e ≤ N)
    (hcong : N ≡ q74 k e [MOD (q73 k e) ^ 2]) (j : ℕ) :
    q73 k e * (q104 k N e + (j + 1)) = N + q75 k e j := by
  have hindex : q73 k e * q104 k N e + q74 k e = N := by
    rw [q104, Nat.mul_comm, Nat.div_mul_cancel ((dvd_pow_self _ two_ne_zero).trans
      hcong.symm.dvd'), Nat.sub_add_cancel hN]
  have hshift := q88 k e j
  nlinarith

/-- Exact numerator and denominator rescaling for every denominator exponent. -/
theorem q107 {k : ℕ} (hk : 0 < k) (N : ℕ) (e : q67 k)
    (hN : q74 k e ≤ N) (hcong : N ≡ q74 k e [MOD (q73 k e) ^ 2])
    {j : ℕ} (hj : j ≤ k) (i : ℕ) :
    (σ k (q73 k e) : ℝ) * ((σ k (q104 k N e + (j + 1)) : ℝ) /
          ((q104 k N e + (j + 1) : ℕ) : ℝ) ^ (i + 1)) =
      (q73 k e : ℝ) ^ (i + 1) * (σ k (N + q75 k e j) : ℝ) /
          ((N + q75 k e j : ℕ) : ℝ) ^ (i + 1) := by
  have hp : (q73 k e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q82 k e).ne'
  have hcop : Nat.Coprime (q73 k e) (q104 k N e + (j + 1)) := by
    rw [Nat.coprime_add_iff_right (show q73 k e ∣ q104 k N e from
      Nat.dvd_div_of_mul_dvd (by simpa only [pow_two] using hcong.symm.dvd'))]
    exact (q83 k e).coprime_dvd_right (Nat.dvd_factorial j.succ_pos
      ((by omega : j + 1 ≤ k + 1).trans (Nat.le_sub_one_of_lt
        (le_self_pow (by omega : 1 ≤ k + 2) (by omega : k ≠ 0)))))
  rw [← q106 k N e hN hcong j,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  push_cast
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero (i + 1) hp), mul_div_assoc]

/-- The congruences persist along the entire CRT progression. -/
theorem q108 (k N0 t : ℕ) (hN0 : q105 k N0) :
    q105 k (N0 + q77 k * t) := by
  intro e
  simpa only [Nat.add_zero] using (hN0 e).add
      ((dvd_mul_of_dvd_left (show (q73 k e) ^ 2 ∣ q77 k from
        Finset.dvd_prod_of_mem (fun f : q67 k => (q73 k f) ^ 2)
          (Finset.mem_univ e)) t).modEq_zero_nat)

def q109 (k N : ℕ) : ℝ := ∑ e : q67 k, (q91 k e : ℝ) *
    (σ k (q73 k e) : ℝ) * q17 k (q104 k N e + 1)

def q110 (k N : ℕ) : ℝ := ∑ e : q67 k, (q91 k e : ℝ) *
    (σ k (q73 k e) : ℝ) * q19 k (q104 k N e)

def q111 (k N : ℕ) : ℝ := ∑ e : q67 k, (q91 k e : ℝ) *
    (σ k (q73 k e) : ℝ) * q20 k (q104 k N e)

theorem q112 (k N : ℕ) : q109 k N = q110 k N + q111 k N := by
  unfold q109 q110 q111
  simp_rw [q30, mul_add, Finset.sum_add_distrib]

/-- Every actual quotient index tends to infinity on a positive-step progression. -/
theorem q113 (k Q A : ℕ) (hQ : 0 < Q) (e : q67 k) :
    Tendsto (fun t : ℕ => q104 k (A + Q * t) e) atTop atTop :=
  (Nat.tendsto_div_const_atTop (q82 k e).ne').comp
    ((tendsto_sub_atTop_nat (q74 k e)).comp (q103 Q A hQ))

theorem q114 (k : ℕ) (hx : ¬ Irrational (q15 k)) (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℤ, q109 k (A + q77 k * t) = z := by
  classical
  have hint := eventually_all.mpr fun e : q67 k =>
    ((tendsto_add_atTop_nat 1).comp (q113 k _ A (q90 k) e)).eventually
      (q24 k hx)
  filter_upwards [hint] with t ht
  choose z hz using ht
  simp only [Function.comp_apply] at hz
  exact ⟨∑ e : q67 k, q91 k e * (σ k (q73 k e) : ℤ) * z e,
    by simp only [q109, hz, Int.cast_sum, Int.cast_mul, Int.cast_natCast]⟩

/-- Cancellation identifies the actual weighted main term with the actual q97 main term. -/
theorem q115 {k : ℕ} (hk : 0 < k) (N : ℕ)
    (hN : q70 k ≤ N) (hcong : q105 k N) :
    q110 k N = q96 k N := by
  rw [← q98]
  unfold q110
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_assoc, q31]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
  simpa only [mul_assoc, mul_left_comm, mul_div_assoc] using
    congrArg ((Nat.stirlingSecond i j : ℝ) * ·) (q107 hk N e
      ((q86 k e).le.trans hN) (hcong e) (by have := Finset.mem_range.mp hj; omega) i)

/-- The actual error at one CRT index stays negligible after multiplication
by the common progression argument. -/
theorem q116 (k A : ℕ) (hA : q105 k A) (e : q67 k) :
    Tendsto (fun t : ℕ => ((A + q77 k * t : ℕ) : ℝ) *
      q20 k (q104 k (A + q77 k * t) e)) atTop (𝓝 0) := by
  have hindex := q113 k (q77 k) A (q90 k) e
  have hlim := (((q40 k).comp hindex).const_mul (q73 k e : ℝ)).sub
    (((q41 k).comp hindex).const_mul (q75 k e 0 : ℝ))
  simp only [mul_zero, sub_zero, Function.comp_apply] at hlim
  refine hlim.congr' ?_
  filter_upwards [(q103 _ A (q90 k)).eventually
    (eventually_ge_atTop (q74 k e))] with t hN
  have h : (q73 k e : ℝ) * ((q104 k (A + q77 k * t) e : ℝ) + 1) =
      ((A + q77 k * t : ℕ) : ℝ) + q75 k e 0 := by
    exact_mod_cast q106 k _ e hN (q108 k A t hA e) 0
  rw [← mul_assoc, h]; ring

/-- Fixed signed weights preserve the vanishing scaled-error limit. -/
theorem q117 (k A : ℕ) (hA : q105 k A) :
    Tendsto (fun t : ℕ => ((A + q77 k * t : ℕ) : ℝ) *
      q111 k (A + q77 k * t)) atTop (𝓝 0) := by
  simpa only [q111, Finset.mul_sum,
    mul_left_comm, mul_assoc, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun e _ => (q116 k A hA e).const_mul
      ((q91 k e : ℝ) * (σ k (q73 k e) : ℝ))

/-- Rationality forces a zero limit for the actual q97 on a CRT progression. -/
theorem q118 {k : ℕ} (hk : 0 < k)
    (hx : ¬ Irrational (q15 k)) (A : ℕ) (hA : q105 k A) :
    Tendsto (fun t : ℕ => q97 k (A + q77 k * t)) atTop (𝓝 0) := by
  have hP := q103 _ A (q90 k)
  have heq := (hP.eventually (eventually_ge_atTop (q70 k))).mono fun t ht =>
    q115 hk _ ht (q108 k A t hA)
  have hE : Tendsto (fun t : ℕ => q111 k (A + q77 k * t)) atTop (𝓝 0) := by
    simpa only [q111, Function.comp_apply, mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun e _ =>
        ((q41 k).comp (q113 k _ A (q90 k) e)).const_mul
          ((q91 k e : ℝ) * (σ k (q73 k e) : ℝ)))
  have hT : Tendsto (fun t : ℕ => q109 k (A + q77 k * t)) atTop (𝓝 0) := by
    simpa only [← q112, add_zero] using
      (((q101 k).comp hP).congr' (EventuallyEq.symm heq)).add hE
  have hz := q2 hT (q114 k hx A)
  have hmain : Tendsto (fun t : ℕ => ((A + q77 k * t : ℕ) : ℝ) *
      q96 k (A + q77 k * t)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine (q117 k A hA).neg.congr' ?_
    filter_upwards [hz, heq] with t ht heq
    rw [← heq, eq_neg_of_add_eq_zero_left ((q112 k _).symm.trans ht), mul_neg]
  simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
    hmain.sub ((q102 k).comp hP)

/-!
# Irrationality of the divisor-sum factorial series in every positive degree

The final shift at the zero vertex is unique and its coefficient is nonzero,
so rationality would force the actual fixed-grid q97 to tend to zero.
The unconditional arithmetic-progression mean theorem forbids that limit.
-/

abbrev q119 (k : ℕ) := q67 k × Fin (k + 1)

/-- The exact final-order q97 has no zero limit along any positive-step
arithmetic progression in any positive divisor-power degree. -/
theorem q120 {k : ℕ} (hk : 0 < k) (Q A : ℕ) (hQ : 0 < Q) :
    ¬ Tendsto (fun n : ℕ => q97 k (Q * n + A)) atTop (𝓝 0) := by
  let i₀ : q119 k := ⟨q76 k, Fin.last k⟩
  have hunique (i : q119 k) (hi : q75 k i.1 i.2 = q75 k i₀.1 i₀.2) : i = i₀ := by
    obtain ⟨he, hj⟩ := (q89 i.1 (Nat.lt_succ_iff.mp i.2.isLt)).mp
      (hi.trans ((q89 i₀.1 le_rfl).mpr ⟨rfl, rfl⟩))
    exact Prod.ext he (Fin.ext hj)
  simpa only [Fintype.sum_prod_type, q97, ← Fin.sum_univ_eq_sum_range] using
    q62 hk
    (fun i : q119 k => q75 k i.1 i.2) (fun i : q119 k => q95 k i.1 i.2)
    i₀ Q A hQ (fun i => q87 k i.1 i.2) hunique (by
      simp [i₀, q95, q91, q76, q65, q63,
        Nat.stirlingSecond_self, (q82 k (q76 k)).ne'])

theorem q121 {k : ℕ} (hk : 0 < k) : Irrational (q15 k) := by
  classical
  by_contra hx
  obtain ⟨A, hA⟩ : ∃ N0, q105 k N0 := ⟨_, fun e =>
    (Nat.chineseRemainderOfFinset (q74 k) (fun e => (q73 k e) ^ 2) Finset.univ
      (fun e _ => (pow_pos (q82 k e) 2).ne')
      (fun e _ f _ hef => ((q85 k hef).pow_left 2).pow_right 2)).property e
      (Finset.mem_univ e)⟩
  exact q120 hk _ A (q90 k)
    (by simpa only [Nat.add_comm] using q118 hk hx A hA)

/-!
# The zero-degree factorial divisor series

Degree zero is treated using positivity and decay of the actual scaled
factorial tail. No progression-mean assertion at degree zero is used.
-/

/-- Every positive-index actual scaled tail has a positive first term. -/
theorem q122 (k n : ℕ) (hn : 0 < n) : 0 < q17 k n :=
  hasSum_lt (f := fun _ => 0) (q27 k n) (i := 0) (by
    simp only [q18, Nat.ascFactorial_zero, Nat.ascFactorial_succ, Nat.add_zero, Nat.mul_one]
    exact div_pos (Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos k n hn.ne')) (by positivity))
    hasSum_zero (q26 k n hn)

/-- The actual zero-degree scaled factorial tail tends to zero. -/
theorem q123 : Tendsto (q17 0) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hmain : Tendsto (fun n => q19 0 n) atTop (𝓝 0) := by
    simpa [q31, phase, Function.comp_def] using
      (q99 0).comp (tendsto_add_atTop_nat 1)
  simpa only [q30, add_zero] using hmain.add (q41 0)

/-- The factorial divisor-count series is irrational. -/
theorem q124 : Irrational (q15 0) := by
  by_contra hx
  have hz := q2 q123 (q24 0 hx)
  obtain ⟨n, hn, hnpos⟩ := (hz.and (eventually_ge_atTop 1)).exists
  exact (q122 0 n (by omega)).ne' hn

/-!
# Erdős problem 252: every natural divisor-sum exponent

The positive degrees use the fixed coprime dilation grid and its isolated
shift. Degree zero uses a direct positive factorial-tail estimate.
Both arguments concern the original infinite divisor-sum series.
-/

/-- The complete factorial divisor-sum irrationality statement. -/
theorem erdos_252_all (k : ℕ) :
    Irrational (∑' n : ℕ, (ArithmeticFunction.sigma k n : ℝ) / (n.factorial : ℝ)) :=
  (Nat.eq_zero_or_pos k).elim (fun h => h ▸ q124) q121



end

end OMA.E252

theorem OMA.solution : type_of% @Erdos252.erdos_252 := by
  intro k _
  exact OMA.E252.erdos_252_all k

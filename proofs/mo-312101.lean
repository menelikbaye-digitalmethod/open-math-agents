import OMAStatements.S_mo_312101
import Mathlib
open MeasureTheory OMA.S_mo_312101
open scoped NNReal ENNReal
private lemma pg (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) : (∑' k, mass r k * ENNReal.ofReal (s^k)) = ENNReal.ofReal (Real.exp (r*(s-1))) := by
  have he : ∑' k : ℕ, (r*s)^k / (k.factorial : ℝ) = Real.exp (r*s) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h (k : ℕ) : mass r k * ENNReal.ofReal (s ^ k) = ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal ((r*s)^k / k.factorial) := by
    unfold mass; rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow]; congr 1; ring
  simp_rw [h]; rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.summable_pow_div_factorial _), he, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
private lemma factor (a b c d s t : ℝ) (x : Pop) : Real.exp ((x.1*a+x.2*c)*(s-1)) * Real.exp ((x.1*b+x.2*d)*(t-1)) = Real.exp (a*(s-1)+b*(t-1))^x.1 * Real.exp (c*(s-1)+d*(t-1))^x.2 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
private lemma outer (f g : ℕ → ℝ≥0∞) : (∑' y : Pop, f y.1 * g y.2) = (∑' i, f i) * ∑' j, g j := by rw [ENNReal.tsum_prod (f := fun i j => f i * g j)]; simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
theorem OMA.solution : type_of% @OMA.S_mo_312101.main := by
  intro Ω m μ inst a b c d Z h0 hm step
  have pos (n : ℕ) : 0 ≤ (iter a b c d n).1 ∧ 0 ≤ (iter a b c d n).2 := by cases n <;> simp [iter, (Real.exp_pos _).le]
  have extin (n : ℕ) (x : Pop) : μ {w | Z x n w = (0,0)} = ENNReal.ofReal ((iter a b c d n).1 ^ x.1 * (iter a b c d n).2 ^ x.2) := by
    induction n generalizing x with
    | zero => rcases x with ⟨i,j⟩; cases i <;> cases j <;> simp [iter,h0]
    | succ n ih =>
      let s := (iter a b c d n).1
      let t := (iter a b c d n).2
      have hs : 0 ≤ s := (pos n).1
      have ht : 0 ≤ t := (pos n).2
      rw [step]
      have h (y : Pop) : mass (rate a c x) y.1 * mass (rate b d x) y.2 * μ {w | Z y n w = (0,0)} = (mass (rate a c x) y.1 * ENNReal.ofReal (s^y.1)) * (mass (rate b d x) y.2 * ENNReal.ofReal (t^y.2)) := by
        rw [ih]; change _ * ENNReal.ofReal (s ^ y.1 * t ^ y.2) = _; rw [ENNReal.ofReal_mul (pow_nonneg hs _)]; exact mul_mul_mul_comm _ _ _ _
      simp_rw [h]; rw [outer (fun i => mass (rate a c x) i * ENNReal.ofReal (s^i)) (fun j => mass (rate b d x) j * ENNReal.ofReal (t^j)), pg _ _ (by unfold rate; positivity) hs, pg _ _ (by unfold rate; positivity) ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; exact congrArg ENNReal.ofReal (factor _ _ _ _ _ _ x)
  intro x; rw [lintegral_tsum]
  · apply tsum_congr; intro n
    have h : {v | Z x n v ≠ (0,0)} = ({v | Z x n v = (0,0)})ᶜ := by ext v; simp
    rw [h, lintegral_indicator_one (hm x n).compl, measure_compl (hm x n) (measure_ne_top _ _), measure_univ, extin]
  · intro n; exact (measurable_const.indicator (hm x n).compl).aemeasurable

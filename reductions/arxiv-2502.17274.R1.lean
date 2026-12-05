import OMAStatements.S_arxiv_2502_17274

/-!
The polynomials are positive on the nonnegative real axis. Their common nonzero
value at zero also gives a uniform zero-free interval for every finite family.
The remaining steps are real-rootedness and simplicity.
-/

namespace OMA.R_arxiv_2502_17274_R1

open OMA.S_arxiv_2502_17274 Polynomial
open scoped Topology

private lemma eval_scaled (k : ℕ) (a x : ℝ) :
    ((scaledPower k (a : ℂ)).eval (x : ℂ)).re = a ^ k / (k.factorial : ℝ) * x ^ k := by
  simp only [scaledPower, eval_mul, eval_C, eval_pow, eval_X]
  norm_cast

private lemma positive_eval (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    0 < ((negativeUnitPolynomial n).eval (x : ℂ)).re := by
  simp only [negativeUnitPolynomial, eval_sub, eval_add, eval_finsetSum, Complex.sub_re,
    Complex.add_re, Complex.re_sum]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.cast_zero, zero_add]
  have hlead : ((scaledPower n (-1)).eval (x : ℂ)).re ≤
      ((scaledPower n 1).eval (x : ℂ)).re := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, eval_scaled, eval_scaled]
    have hpow : (-1 : ℝ) ^ n ≤ 1 := by
      simpa using (le_abs_self ((-1 : ℝ) ^ n))
    rw [one_pow]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity))
      (pow_nonneg hx n)
  have htail : 1 ≤ ∑ j ∈ Finset.range n,
      ((scaledPower (n - (j + 1)) (((j + 1 : ℕ) : ℂ) + 1)).eval (x : ℂ)).re := by
    have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hnonneg (j : ℕ) (_ : j ∈ Finset.range n) :
        0 ≤ ((scaledPower (n - (j + 1)) (((j + 1 : ℕ) : ℂ) + 1)).eval (x : ℂ)).re := by
      rw [show (((j + 1 : ℕ) : ℂ) + 1) = ((((j + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        eval_scaled]
      positivity
    have hterm := Finset.single_le_sum hnonneg hmem
    simpa [show n - (n - 1 + 1) = 0 by omega, scaledPower] using hterm
  have hsecond : 0 ≤ ∑ j ∈ Finset.range n,
      ((scaledPower (n - 1 - j) ((j : ℂ) + 1)).eval (x : ℂ)).re := by
    apply Finset.sum_nonneg
    intro j _
    rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, eval_scaled]
    positivity
  linarith

private lemma nearby_nonroot (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, -r < x → x ≤ 0 →
      ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ) := by
  have h0 : (negativeUnitPolynomial n).eval (0 : ℂ) ≠ 0 := by
    have hpos : 0 < ((negativeUnitPolynomial n).eval (0 : ℂ)).re := by
      simpa only [Complex.ofReal_zero] using positive_eval n hn 0 le_rfl
    intro h
    simp [h] at hpos
  have hcont : ContinuousAt (negativeUnitPolynomial n).eval (0 : ℂ) :=
    (negativeUnitPolynomial n).continuous.continuousAt
  have hgood : ∀ᶠ z : ℂ in 𝓝 0, (negativeUnitPolynomial n).eval z ≠ 0 :=
    hcont.eventually (eventually_ne_nhds h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨r, hr, fun x hx hzero hroot => ?_⟩
  apply hball (y := (x : ℂ)) _ hroot
  simpa [dist_zero_right, Complex.norm_real, abs_of_nonpos hzero] using
    (show -x < r by linarith)

private lemma finite_zero_free (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, 1 ≤ n → n < N →
      ∀ x : ℝ, -r < x → x ≤ 0 → ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ) := by
  induction N with
  | zero => exact ⟨1, by norm_num, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨r, hr, hall⟩ := ih
    by_cases hn : 1 ≤ N
    · obtain ⟨s, hs, hnew⟩ := nearby_nonroot N hn
      refine ⟨min r s, lt_min hr hs, ?_⟩
      intro n hn1 hnN x hx hz
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hnN) with hlt | rfl
      · exact hall n hn1 hlt x (by linarith [min_le_left r s]) hz
      · exact hnew x (by linarith [min_le_right r s]) hz
    · exact ⟨r, hr, fun n hlo hhi => hall n hlo (by omega)⟩

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
  z.im = 0

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
  (negativeUnitPolynomial n).derivative.eval z ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_17274.main := by
  intro hre hsimple
  refine ⟨?_, finite_zero_free⟩
  intro n hn z hz
  have him := hre n hn z hz
  refine ⟨him, ?_, hsimple n hn z hz⟩
  by_contra! hnonneg
  have heq : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  have hp := positive_eval n hn z.re hnonneg
  rw [heq] at hp
  change (negativeUnitPolynomial n).eval z = 0 at hz
  simp [hz] at hp

end OMA.R_arxiv_2502_17274_R1

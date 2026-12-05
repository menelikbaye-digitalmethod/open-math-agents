import OMAStatements.S_oeis_a152650

open Polynomial Complex Finset Filter
open scoped Topology
namespace OMA.A152650


/-! The recurrence for `rods` gives a discrete approximation to the reversed
polynomials. For a point in the upper half-plane, ratios of evaluations at
nearby indices lie in a sector and have a uniform lower bound in norm.
Taking the coefficient limit preserves a positive lower bound. -/
private noncomputable def rods (d : ℕ) : ℕ → ℂ[X]
  | 0 => 1
  | m+1 => rods d m + X * rods d (m-d)
termination_by m => m
decreasing_by all_goals omega

private theorem rods_coeff (d m k : ℕ) :
    (rods d m).coeff k = ((m - d*(k-1)).choose k : ℂ) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    cases m with
    | zero => cases k <;> simp [rods, coeff_one]
    | succ m =>
      cases k with
      | zero => simp [rods, coeff_add, ih m (by omega)]
      | succ k =>
        rw [rods, coeff_add, coeff_X_mul, ih m (by omega), ih (m-d) (by omega)]
        simp only [Nat.add_sub_cancel]
        by_cases h : d*k ≤ m
        · have he : m-d*(k-1)-d = m-d*k ∨ k = 0 := by
            cases k with
            | zero => exact Or.inr rfl
            | succ k =>
              left
              rw [Nat.succ_sub_one, Nat.mul_succ]
              omega
          have eq : (m+1)-d*k = (m-d*k)+1 := by omega
          rw [eq, Nat.choose_succ_succ, Nat.cast_add]; rw [add_comm (↑((m - d * k).choose k) : ℂ)]
          congr 1
          rcases he with he | rfl
          · rw [Nat.sub_right_comm, he]
          · simp
        · have hk : 0 < k := by cases k <;> simp_all
          have hm : m+1-d*k = 0 := by omega
          have hm' : m-d*k = 0 := by omega
          have hm'' : m-d-d*(k-1) = 0 := by
            have he : d*k = d*(k-1)+d := by
              conv_lhs => rw [show k = (k-1)+1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          rw [hm, hm', hm'', Nat.choose_eq_zero_of_lt hk]
          simp

/-- The two half-plane inequalities used for ratios at nearby indices. -/
private def wedge (y w : ℂ) : Prop :=
  0 ≤ w.im ∧ y.im ≤ (y * star w).im

private theorem wedge_ne {y w : ℂ} (hy : 0 < y.im) (hw : wedge y w) : w ≠ 0 := by
  rintro rfl
  have := hw.2
  simp at this
  linarith

private theorem wedge_step {y u v : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hu : wedge y u) (hv : wedge y v) (hy : 0 < y.im) :
    wedge y (u + (s : ℂ) * (y / v)) := by
  have hn := Complex.normSq_pos.mpr (wedge_ne hy hv)
  have h₁ : 0 ≤ (y / v).im := by
    rw [Complex.div_im, ← sub_div]
    apply div_nonneg _ hn.le
    have := hv.2
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at this
    nlinarith
  have h₂ : 0 ≤ (y * star (y / v)).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_im, Complex.conj_re,
      Complex.div_im, Complex.div_re]
    field_simp
    rw [show -(y.re * (y.im * v.re - y.re * v.im)) +
        y.im * (y.re * v.re + y.im * v.im) =
        (y.re ^ 2 + y.im ^ 2) * v.im by ring]
    simpa using mul_nonneg (by positivity : 0 ≤ y.re ^ 2 + y.im ^ 2) hv.1
  constructor
  · simpa [Complex.add_im, Complex.mul_im] using add_nonneg hu.1 (mul_nonneg hs h₁)
  · have h : (y * star ((s : ℂ) * (y / v))).im = s * (y * star (y / v)).im := by
      rw [star_mul, mul_left_comm y, ← mul_assoc, mul_comm (star (y / v)) y, mul_comm _ (star (s : ℂ))]
      simp [Complex.mul_im]
    rw [star_add, mul_add, Complex.add_im, h]
    linarith [hu.2, mul_nonneg hs h₂]

private theorem rods_wedge (d : ℕ) (y : ℂ) (hy : 0 < y.im) (s : ℝ) (hs : 0 ≤ s) :
    ∀ m, (rods d m).eval ((s : ℂ)*y) ≠ 0 ∧
      ∀ j ≤ m, m ≤ j+d+1 →
        wedge y ((rods d m).eval ((s : ℂ)*y) / (rods d j).eval ((s : ℂ)*y)) := by
  let F := fun m => (rods d m).eval ((s : ℂ)*y)
  have hF : ∀ m, F (m+1) = F m + ((s : ℂ)*y) * F (m-d) := by
    intro m
    simp [F, rods, eval_add, eval_mul]
  change ∀ m, F m ≠ 0 ∧ ∀ j ≤ m, m ≤ j+d+1 → wedge y (F m / F j)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have h0 : F 0 = 1 := by simp [F, rods]
      constructor
      · simp [h0]
      · intro j hj _
        have : j = 0 := by omega
        subst j
        simp [h0, wedge]
    | succ m =>
      have step : ∀ j ≤ m, m+1 ≤ j+d+1 → wedge y (F (m+1) / F j) := by
        intro j hj hdist
        have hj0 := (ih j (by omega)).1
        have hk0 := (ih (m-d) (by omega)).1
        have h₁ := (ih m (by omega)).2 j hj (by omega)
        have h₂ := (ih j (by omega)).2 (m-d) (by omega) (by omega)
        rw [hF, add_div]
        convert wedge_step hs h₁ h₂ hy using 2
        field_simp
      have hn : F (m+1) ≠ 0 := by
        intro hz
        exact wedge_ne hy (step m le_rfl (by omega)) (by rw [hz, zero_div])
      refine ⟨hn, fun j hj hd => ?_⟩
      by_cases h : j ≤ m
      · exact step j h hd
      · have : j = m+1 := by omega
        subst j
        simp [hn, wedge]

-- Use one ratio per block of length `d+1` to get a bound independent of `d`.
private theorem rods_norm (d n : ℕ) (y : ℂ) (hy : 0 < y.im) (s : ℝ) (hs : 0 ≤ s) :
    (y.im / ‖y‖)^n ≤ ‖(rods d (n*(d+1))).eval ((s : ℂ)*y)‖ := by
  let F := fun m => (rods d m).eval ((s : ℂ)*y)
  have hyn : 0 < ‖y‖ := by
    apply norm_pos_iff.mpr
    intro hz
    simp [hz] at hy
  change _ ≤ ‖F (n*(d+1))‖
  induction n with
  | zero => simp [F, rods]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    have hw := (rods_wedge d y hy s hs (n*(d+1)+(d+1))).2 (n*(d+1)) (by omega) (by omega)
    have hn := (rods_wedge d y hy s hs (n*(d+1))).1
    have hb := hw.2.trans (Complex.im_le_norm _)
    rw [norm_mul, norm_star, norm_div] at hb
    have hb' : y.im / ‖y‖ ≤ ‖F (n*(d+1)+(d+1))‖ / ‖F (n*(d+1))‖ := by
      apply (div_le_iff₀ hyn).2
      simpa [mul_comm, F] using hb
    have hc := (le_div_iff₀ (norm_pos_iff.mpr hn)).1 hb'
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hc


-- Expand each scaled binomial coefficient as a finite product before taking its limit.
private theorem rods_limit (n : ℕ) (y : ℂ) :
    Tendsto (fun d : ℕ => (rods d (n*(d+1))).eval (((d : ℂ)⁻¹)*y)) atTop
      (𝓝 (∑ j ∈ range (n+1), ((n+1-j : ℕ) : ℂ)^j / (j.factorial : ℂ) * y^j)) := by
  have hdegree : ∀ d, (rods d (n*(d+1))).natDegree ≤ n := by
    intro d
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [rods_coeff, Nat.choose_eq_zero_of_lt, Nat.cast_zero]
    have h : n*d ≤ d*(k-1) := by
      rw [Nat.mul_comm n]
      exact Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  simp_rw [fun d => eval_eq_sum_range' (Nat.lt_succ_of_le (hdegree d)), rods_coeff]
  apply tendsto_finsetSum
  intro j hj
  have hjn : j ≤ n := by simpa using hj
  cases j with
  | zero =>
    simpa only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.factorial_zero,
      div_one, mul_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  | succ k =>
    let a := n+1-(k+1)
    have ha : a+k = n := by dsimp [a]; omega
    have ht (d : ℕ) : n*(d+1)-d*(k+1-1) = d*a+n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, Nat.mul_comm n d, ← ha, Nat.mul_add]
      omega
    simp_rw [ht, mul_pow, ← mul_assoc]
    apply Tendsto.mul_const
    have hv : Tendsto (fun d : ℕ => (d : ℂ)⁻¹) atTop (𝓝 0) := by
      have hr := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def, Complex.ofReal_inv] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have hprod : Tendsto (fun d : ℕ => ∏ i ∈ range (k+1),
        ((a : ℂ) + ((n-i : ℕ) : ℂ) * (d : ℂ)⁻¹)) atTop (𝓝 ((a : ℂ)^(k+1))) := by
      have h (i : ℕ) : Tendsto (fun d : ℕ => (a : ℂ) + ((n-i : ℕ) : ℂ) * (d : ℂ)⁻¹)
          atTop (𝓝 (a : ℂ)) := by
        simpa using (hv.const_mul ((n-i : ℕ) : ℂ)).const_add (a : ℂ)
      simpa using (tendsto_finsetProd (range (k+1)) (fun i _ => h i))
    apply (hprod.div_const ((k+1).factorial : ℂ)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hf : (((k+1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k+1)
    have hf' : ((d*a+n).choose (k+1) : ℂ) =
        (∏ i ∈ range (k+1), ((d*a+n-i : ℕ) : ℂ)) / ((k+1).factorial : ℂ) := by
      apply (eq_div_iff hf).2
      rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
    rw [hf', div_mul_eq_mul_div,
      show (d : ℂ)⁻¹ ^ (k+1) = ∏ _ ∈ range (k+1), (d : ℂ)⁻¹ by simp,
      ← Finset.prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hin : i ≤ n := by have := mem_range.mp hi; omega
    rw [show d*a+n-i = d*a+(n-i) by omega]
    push_cast
    field_simp

private theorem factorial_binomial (a : ℚ) (r : ℕ) :
    (∑ i ∈ range (r+1), (1 / (i.factorial : ℚ)) *
      (a^(r-i) / ((r-i).factorial : ℚ))) = (a+1)^r / (r.factorial : ℚ) := by
  rw [add_comm a 1, add_pow, sum_div]
  apply sum_congr rfl
  intro i hi
  have hc : (r.choose i : ℚ) * (i.factorial : ℚ) * ((r-i).factorial : ℚ) =
      (r.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by simpa using hi : i ≤ r)
  have h₁ : (i.factorial : ℚ) ≠ 0 := by positivity
  have h₂ : ((r-i).factorial : ℚ) ≠ 0 := by positivity
  have h₃ : (r.factorial : ℚ) ≠ 0 := by positivity
  have hchoose : (r.choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by simpa using hi : i ≤ r)).ne'
  rw [one_pow, one_mul, ← hc]
  field_simp

open OMA.S_oeis_a152650 in
private theorem P_coeff (n k : ℕ) :
    (P n).coeff k = if k ≤ n then (k+1 : ℚ)^(n-k) / ((n-k).factorial : ℚ) else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => cases k <;> simp [P, coeff_one]
    | succ n =>
      cases k with
      | zero => simp [P, coeff_add]
      | succ k =>
        rw [P, coeff_add, coeff_X_mul, coeff_C]
        simp only [Nat.succ_ne_zero, if_false, zero_add, finsetSum_coeff, coeff_C_mul]
        simp_rw [fun i : Fin (n+1) => ih (n-i) (by omega) k]
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 / (i.factorial : ℚ)) *
          (if k ≤ n-i then (k+1 : ℚ)^(n-i-k) / ((n-i-k).factorial : ℚ) else 0))]
        by_cases hk : k ≤ n
        · rw [if_pos (by omega : k+1 ≤ n+1)]
          simp only [Nat.add_sub_add_right]
          push_cast
          rw [← factorial_binomial (k+1 : ℚ) (n-k)]
          refine (sum_subset (range_mono (by omega : n-k+1 ≤ n+1)) ?_).symm.trans ?_
          · intro i hi hir
            have hi' := mem_range.mp hi
            have hir' : ¬ i < n-k+1 := fun h => hir (mem_range.mpr h)
            simp [if_neg (by omega : ¬ k ≤ n-i)]
          · apply sum_congr rfl
            intro i hi
            have hi' := mem_range.mp hi
            rw [if_pos (by omega : k ≤ n-i), show n-i-k = n-k-i by omega]
        · rw [if_neg (by omega : ¬ k+1 ≤ n+1)]
          apply sum_eq_zero
          intro i _
          simp [if_neg (by omega : ¬ k ≤ n-i)]


private theorem reversed_ne (n : ℕ) (y : ℂ) (hy : 0 < y.im) :
    (∑ j ∈ range (n+1), ((n+1-j : ℕ) : ℂ)^j / (j.factorial : ℂ) * y^j) ≠ 0 := by
  have h := ge_of_tendsto' (rods_limit n y).norm (fun d => by
    simpa using rods_norm d n y hy ((d : ℝ)⁻¹) (by positivity))
  have hp : 0 < (y.im / ‖y‖)^n := by
    apply pow_pos
    apply div_pos hy
    apply norm_pos_iff.mpr
    intro hz
    simp [hz] at hy
  intro hz
  simp [hz, not_le.mpr hp] at h

open OMA.S_oeis_a152650 in
private theorem P_eval (n : ℕ) (z : ℂ) :
    aeval z (P n) =
      ∑ k ∈ range (n+1), (((k+1 : ℕ) : ℂ)^(n-k) / ((n-k).factorial : ℂ)) * z^k := by
  have hdeg : (P n).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [P_coeff, if_neg (by omega)]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  apply sum_congr rfl
  intro k hk
  rw [P_coeff, if_pos (by simpa using hk : k ≤ n), Algebra.smul_def]
  change ((↑(((k : ℚ) + 1)^(n-k) / ((n-k).factorial : ℚ)) : ℂ) * z^k) = _
  push_cast
  rfl

open OMA.S_oeis_a152650 in
private theorem no_lower_root (n : ℕ) (z : ℂ) (hz : z.im < 0) :
    aeval z (P n) ≠ 0 := by
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hy : 0 < z⁻¹.im := by
    rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr hz0)
  have he : aeval z (P n) = z^n *
      ∑ j ∈ range (n+1), ((n+1-j : ℕ) : ℂ)^j / (j.factorial : ℂ) * z⁻¹^j := by
    rw [P_eval, mul_sum, ← sum_range_reflect _ (n+1)]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by simpa using hj
    rw [Nat.add_sub_cancel, show n-(n-j) = j by omega,
      show n-j+1 = n+1-j by omega]
    have hh : z^n * z⁻¹^j = z^(n-j) := by
      conv_lhs => rw [show n = (n-j)+j by omega, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
    rw [← hh]
    ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hz0) (reversed_ne n z⁻¹ hy)

end OMA.A152650

open OMA.A152650 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152650.main := by
  intro n z hr
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact (no_lower_root n z h hr).elim
  · exact h
  · have hconj : aeval (star z) (OMA.S_oeis_a152650.P n) = 0 := by
      simpa [P_eval, star_sum, star_mul, star_pow, star_div, mul_comm] using congrArg star hr
    exact (no_lower_root n (star z) (by simpa using h) hconj).elim

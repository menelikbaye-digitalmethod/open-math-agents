import OMAStatements.S_mo_140151

-- Problem: Conjectured bound on Kummer's function (confluent hypergeometric function)
-- Upstream: formal-conjectures statements/mo-140151.lean:0 (declaration OMA.S_mo_140151.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.KummerBound

open Finset

noncomputable def coeff (c b : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval b

lemma coeff_zero (c b : ℝ) : coeff c b 0 = 1 := by
  simp [coeff]

lemma coeff_succ (c b : ℝ) (n : ℕ) :
    coeff c b (n + 1) = coeff c b n * ((c + n) / (b + n)) := by
  simp only [coeff, ascPochhammer_succ_eval]
  exact mul_div_mul_comm ..

lemma pochhammer_succ_left (c : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval c = c * (ascPochhammer ℝ n).eval (c + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp]
  simp

lemma coeff_succ_left (c b : ℝ) (n : ℕ) :
    coeff c b (n + 1) = (c / b) * coeff (c + 1) (b + 1) n := by
  simp only [coeff, pochhammer_succ_left]
  exact mul_div_mul_comm ..

lemma coeff_shift_den (c b : ℝ) (hb : 0 < b) (n : ℕ) :
    coeff c (b + 1) n = coeff c b n * (b / (b + n)) := by
  have hp := ascPochhammer_pos n b hb
  have hb' : 0 < b + (n : ℝ) := by positivity
  have he := (pochhammer_succ_left b n).symm.trans (ascPochhammer_succ_eval n b)
  have he' : (ascPochhammer ℝ n).eval (b + 1) =
      (ascPochhammer ℝ n).eval b * (b + n) / b := (eq_div_iff hb.ne').2 (by simpa [mul_comm] using he)
  simp only [coeff, he']
  field_simp

lemma coeff_pos (c b : ℝ) (hc : 0 < c) (hb : 0 < b) (n : ℕ) : 0 < coeff c b n :=
  div_pos (ascPochhammer_pos _ _ hc) (ascPochhammer_pos _ _ hb)

noncomputable def binomialConvolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * (f ij.1 * g ij.2)

lemma binomialConvolution_succ (f g : ℕ → ℝ) (n : ℕ) :
    binomialConvolution f g (n + 1) =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
        (f ij.1 * g (ij.2 + 1) + f (ij.1 + 1) * g ij.2) := by
  unfold binomialConvolution
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j ↦ f i * g j) n, ← sum_add_distrib]
  refine sum_congr rfl fun ij hij ↦ ?_
  have h : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  have hs : n.choose ij.2 = n.choose ij.1 := by
    exact (Nat.choose_symm_of_eq_add h.symm).symm
  rw [hs, mul_add]

-- The coefficients of the product with the exponential satisfy the Kummer transformation.
lemma binomial_transform (c b : ℝ) (hb : 0 < b) (n : ℕ) :
    binomialConvolution (fun k ↦ (-1 : ℝ)^k * coeff c b k) (fun _ ↦ 1) n =
      coeff (b - c) b n := by
  induction n generalizing c b with
  | zero => simp [binomialConvolution, coeff_zero]
  | succ n ih =>
    rw [binomialConvolution_succ]
    calc
      _ = binomialConvolution (fun k ↦ (-1 : ℝ)^k * coeff c b k) (fun _ ↦ 1) n -
          (c / b) * binomialConvolution
            (fun k ↦ (-1 : ℝ)^k * coeff (c + 1) (b + 1) k) (fun _ ↦ 1) n := by
        simp only [binomialConvolution, mul_one, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun ij _ ↦ ?_
        rw [pow_succ, coeff_succ_left]
        ring
      _ = coeff (b - c) b (n + 1) := by
        rw [ih c b hb, ih (c + 1) (b + 1) (by positivity)]
        rw [show b + 1 - (c + 1) = b - c by ring, coeff_shift_den _ _ hb, coeff_succ]
        have hb' : 0 < b + (n : ℝ) := by positivity
        field_simp
        ring

lemma binomial_bound (a b : ℝ) (ha : 0 ≤ a) (hb : a < b) (n : ℕ) :
    binomialConvolution (coeff (b + a) b) (coeff (b - a) b) n ≤ (2 : ℝ)^n := by
  have hb0 : 0 < b := ha.trans_lt hb
  let f := coeff (b + a) b
  let g := coeff (b - a) b
  have hf (i : ℕ) : 0 < f i := coeff_pos _ _ (by linarith) hb0 _
  have hg (i : ℕ) : 0 < g i := coeff_pos _ _ (by linarith) hb0 _
  have hf_succ (i : ℕ) : f (i + 1) = f i * (1 + a / (b + i)) := by
    have hi : 0 < b + (i : ℝ) := by positivity
    dsimp [f]
    rw [coeff_succ]
    congr 1
    field_simp
    ring
  have hg_succ (i : ℕ) : g (i + 1) = g i * (1 - a / (b + i)) := by
    have hi : 0 < b + (i : ℝ) := by positivity
    dsimp [g]
    rw [coeff_succ]
    congr 1
    field_simp
    ring
  have hm : Monotone f := monotone_nat_of_le_succ fun i ↦ by
    have hi : 0 ≤ a / (b + i) := by positivity
    rw [hf_succ]
    nlinarith [(hf i).le]
  have hn : Antitone g := antitone_nat_of_succ_le fun i ↦ by
    have hi : 0 ≤ a / (b + i) := by positivity
    rw [hg_succ]
    nlinarith [(hg i).le]
  -- Pair the change at (i, j) with the change at (j, i).
  let correction (i j : ℕ) : ℝ := f i * g j * a * ((b + i)⁻¹ - (b + j)⁻¹)
  have hpair (i j : ℕ) : correction i j + correction j i ≤ 0 := by
    have hi : 0 < b + (i : ℝ) := by positivity
    have hj : 0 < b + (j : ℝ) := by positivity
    have he : correction i j + correction j i =
        (f i * g j - f j * g i) * a * ((b + i)⁻¹ - (b + j)⁻¹) := by
      dsimp [correction]
      ring
    rw [he]
    rcases le_total i j with h | h
    · have h₁ : f i * g j ≤ f j * g i :=
        mul_le_mul (hm h) (hn h) (hg j).le (hf j).le
      have h₂ : (b + (j : ℝ))⁻¹ ≤ (b + (i : ℝ))⁻¹ :=
        inv_le_inv₀ hj hi |>.2 (add_le_add_right (Nat.cast_le.mpr h) b)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) ha)
        (sub_nonneg.mpr h₂)
    · have h₁ : f j * g i ≤ f i * g j :=
        mul_le_mul (hm h) (hn h) (hg i).le (hf i).le
      have h₂ : (b + (i : ℝ))⁻¹ ≤ (b + (j : ℝ))⁻¹ :=
        inv_le_inv₀ hi hj |>.2 (add_le_add_right (Nat.cast_le.mpr h) b)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr h₁) ha) (sub_nonpos.mpr h₂)
  change binomialConvolution f g n ≤ _
  induction n with
  | zero => simp [binomialConvolution, f, g, coeff_zero]
  | succ n ih =>
    have hswap : (∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.2 ij.1) =
        ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.1 ij.2 := by
      rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ij ↦
        (n.choose ij.1 : ℝ) * correction ij.1 ij.2)]
      refine sum_congr rfl fun ij hij ↦ ?_
      have h : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
      change (n.choose ij.1 : ℝ) * correction ij.2 ij.1 =
        (n.choose ij.2 : ℝ) * correction ij.2 ij.1
      rw [Nat.choose_symm_of_eq_add h.symm]
    have hnonpos : (∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.1 ij.2) ≤ 0 := by
      have h := sum_nonpos (s := antidiagonal n) fun ij _ ↦
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (n.choose ij.1)) (hpair ij.1 ij.2)
      simp only [mul_add, sum_add_distrib, hswap] at h
      linarith
    have hstep : binomialConvolution f g (n + 1) = 2 * binomialConvolution f g n +
        ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * correction ij.1 ij.2 := by
      rw [binomialConvolution_succ]
      simp only [binomialConvolution, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ij _ ↦ ?_
      rw [hf_succ, hg_succ]
      dsimp [correction]
      simp only [div_eq_mul_inv]
      ring
    rw [hstep, pow_succ]
    linarith

open Finset OMA.S_mo_140151

noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

noncomputable def weightedTerm (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ := f n * expTerm x n

lemma exp_series (x : ℝ) : HasSum (expTerm x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma hyp_sum (c b x : ℝ) : hyp1F1 c b x = ∑' n, weightedTerm (coeff c b) x n := by
  simp only [hyp1F1, weightedTerm, coeff, expTerm, mul_div_assoc]

lemma weighted_summable (c b x : ℝ) (hb : 0 < b) :
    Summable fun n ↦ ‖weightedTerm (coeff c b) x n‖ := by
  let C := 1 + |c| / b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr (n : ℕ) : |(c + n) / (b + n)| ≤ C := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hb' : 0 < b + (n : ℝ) := by positivity
    rw [abs_div, abs_of_pos hb', div_le_iff₀ hb']
    calc
      |c + (n : ℝ)| ≤ |c| + (n : ℝ) := by simpa [abs_of_nonneg hn] using abs_add_le c (n : ℝ)
      _ ≤ C * (b + (n : ℝ)) := by
        dsimp [C]
        have h₁ : 0 ≤ |c| / b * (n : ℝ) := by positivity
        have h₂ : |c| / b * b = |c| := div_mul_cancel₀ _ hb.ne'
        linarith [show (1 + |c| / b) * (b + (n : ℝ)) =
          b + (n : ℝ) + |c| / b * b + |c| / b * (n : ℝ) by ring]
  have hcoeff (n : ℕ) : |coeff c b n| ≤ C ^ n := by
    induction n with
    | zero => simp [coeff_zero]
    | succ n ih =>
      rw [coeff_succ, abs_mul, pow_succ]
      exact mul_le_mul ih (hr n) (abs_nonneg _) (pow_nonneg hC _)
  refine (exp_series (C * |x|)).summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, weightedTerm, expTerm, expTerm, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial), mul_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoeff n) (by positivity)) (by positivity)

lemma expTerm_mul (x : ℝ) {i j n : ℕ} (h : i + j = n) :
    expTerm x i * expTerm x j = (n.choose i : ℝ) * expTerm x n := by
  have hi : i ≤ n := by omega
  have hj : n - i = j := by omega
  have he := Nat.choose_mul_factorial_mul_factorial hi
  rw [hj] at he
  have he' : (n.choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast he
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hi' : (i.factorial : ℝ) ≠ 0 := by positivity
  have hj' : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [expTerm, expTerm, expTerm, ← mul_div_mul_comm, ← pow_add, h]
  field_simp
  linear_combination -(x ^ n) * he'

lemma cauchy_coefficient (f g : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, weightedTerm f x ij.1 * weightedTerm g x ij.2) =
      weightedTerm (binomialConvolution f g) x n := by
  simp only [weightedTerm, binomialConvolution, sum_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  calc
    _ = f ij.1 * g ij.2 * (expTerm x ij.1 * expTerm x ij.2) := by ring
    _ = _ := by rw [expTerm_mul x (mem_antidiagonal.mp hij)]; ring

lemma cauchy_product (f g : ℕ → ℝ) (x : ℝ)
    (hf : Summable fun n ↦ ‖weightedTerm f x n‖)
    (hg : Summable fun n ↦ ‖weightedTerm g x n‖) :
    ((∑' n, weightedTerm f x n) * ∑' n, weightedTerm g x n) =
      ∑' n, weightedTerm (binomialConvolution f g) x n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact tsum_congr (cauchy_coefficient f g x)

lemma kummer_transform (c b x : ℝ) (hb : 0 < b) :
    hyp1F1 c b (-x) * Real.exp x = hyp1F1 (b - c) b x := by
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ)^n * coeff c b n
  have hf (n : ℕ) : weightedTerm f x n = weightedTerm (coeff c b) (-x) n := by
    simp only [f, weightedTerm, expTerm, show -x = -1 * x by ring, mul_pow]
    ring
  have h1 (n : ℕ) : weightedTerm (fun _ ↦ 1) x n = expTerm x n := by simp [weightedTerm]
  have hf' : Summable fun n ↦ ‖weightedTerm f x n‖ := by
    simpa only [hf] using weighted_summable c b (-x) hb
  have hg' : Summable fun n ↦ ‖weightedTerm (fun _ ↦ 1) x n‖ := by
    simpa only [h1] using (exp_series x).summable.norm
  rw [hyp_sum, hyp_sum, ← (exp_series x).tsum_eq]
  calc
    _ = ((∑' n, weightedTerm f x n) * ∑' n, weightedTerm (fun _ ↦ 1) x n) := by
      simp only [hf, h1]
    _ = ∑' n, weightedTerm (coeff (b - c) b) x n := by
      rw [cauchy_product f (fun _ ↦ 1) x hf' hg']
      exact tsum_congr fun n ↦ by rw [weightedTerm, weightedTerm, binomial_transform c b hb]

lemma positive_product (a b x : ℝ) (ha : 0 ≤ a) (hb : a < b) (hx : 0 ≤ x) :
    hyp1F1 (b + a) b x * hyp1F1 (b - a) b x ≤ Real.exp (2 * x) := by
  have hb' : 0 < b := ha.trans_lt hb
  have hf := weighted_summable (b + a) b x hb'
  have hg := weighted_summable (b - a) b x hb'
  rw [hyp_sum, hyp_sum, cauchy_product _ _ _ hf hg, ← (exp_series (2 * x)).tsum_eq]
  have hterm (n : ℕ) : weightedTerm (binomialConvolution (coeff (b + a) b) (coeff (b - a) b)) x n ≤
      expTerm (2 * x) n := by
    have hx' : 0 ≤ expTerm x n := by unfold expTerm; positivity
    calc
      _ ≤ (2 : ℝ)^n * expTerm x n := mul_le_mul_of_nonneg_right (binomial_bound a b ha hb n) hx'
      _ = _ := by simp only [expTerm, mul_pow, mul_div_assoc]
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
  exact (hs.congr (cauchy_coefficient _ _ x)).tsum_le_tsum hterm (exp_series (2 * x)).summable

open OMA.S_mo_140151 MeasureTheory Set Filter

-- Expand the exponential and integrate against the power weight.
lemma gamma_hasSum (a z : ℝ) (ha : 0 < a) (hz : 0 < z) :
    HasSum (fun n ↦ ∫ t in (0 : ℝ)..z, expTerm (-t) n * t ^ (a - 1)) (lowerGamma a z) := by
  unfold lowerGamma
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t ↦ expTerm z n * t ^ (a - 1)) ?_ ?_ ?_ ?_ ?_
  · intro n
    apply Measurable.aestronglyMeasurable
    dsimp [expTerm]
    exact ((measurable_id.neg.pow_const n).div_const _).mul (measurable_id.pow_const (a - 1))
  · intro n
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hz.le] at ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _), expTerm, expTerm,
      abs_div, abs_pow, abs_neg, abs_of_nonneg ht0.le, abs_of_nonneg (Nat.cast_nonneg n.factorial)]
    gcongr
    exact ht.2
  · exact Eventually.of_forall fun t _ ↦ ((exp_series z).mul_right (t ^ (a - 1))).summable
  · simp only [tsum_mul_right, (exp_series z).tsum_eq]
    exact (intervalIntegral.intervalIntegrable_rpow' (show -1 < a - 1 by linarith)).const_mul _
  · exact Eventually.of_forall fun t _ ↦ by
      simpa only [mul_comm (Real.exp (-t))] using (exp_series (-t)).mul_right (t ^ (a - 1))

lemma gamma_moment (a z : ℝ) (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    (∫ t in (0 : ℝ)..z, expTerm (-t) n * t ^ (a - 1)) =
      ((-1 : ℝ)^n / (n.factorial : ℝ)) * (z ^ (a + (n : ℝ)) / (a + n)) := by
  calc
    _ = ∫ t in (0 : ℝ)..z,
        ((-1 : ℝ)^n / (n.factorial : ℝ)) * t ^ (a - 1 + (n : ℝ)) := by
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hz.le] at ht
      rw [Real.rpow_add ht.1, Real.rpow_natCast, expTerm, show -t = -1 * t by ring, mul_pow]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < a - 1 + (n : ℝ)))]
      have he : a - 1 + (n : ℝ) + 1 = a + (n : ℝ) := by ring
      rw [he, Real.zero_rpow (by positivity : a + (n : ℝ) ≠ 0), sub_zero]

lemma coeff_gamma (a : ℝ) (ha : 0 < a) (n : ℕ) : coeff a (1 + a) n = a / (a + n) := by
  rw [add_comm, coeff_shift_den a a ha]
  have h : coeff a a n = 1 := div_self (ascPochhammer_pos n a ha).ne'
  rw [h, one_mul]

lemma gamma_hyp (a z : ℝ) (ha : 0 < a) (hz : 0 < z) :
    a * z ^ (-a) * lowerGamma a z = hyp1F1 a (1 + a) (-z) := by
  rw [hyp_sum]
  symm
  apply HasSum.tsum_eq
  refine ((gamma_hasSum a z ha hz).mul_left (a * z ^ (-a))).congr_fun fun n ↦ ?_
  rw [weightedTerm, coeff_gamma a ha, gamma_moment a z ha hz, Real.rpow_add hz a (n : ℝ),
    Real.rpow_natCast, Real.rpow_neg hz.le, expTerm, show -z = -1 * z by ring, mul_pow]
  have hza : 0 < z ^ a := Real.rpow_pos_of_pos hz _
  have han : 0 < a + (n : ℝ) := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end OMA.KummerBound

open OMA.S_mo_140151 OMA.KummerBound

theorem OMA.solution : type_of% @OMA.S_mo_140151.main := by
  intro a z ha hz
  rcases lt_or_eq_of_le hz with hz | hz
  · rw [gamma_hyp a z ha hz]
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (2 * z))).1
    rw [one_mul, two_mul z, Real.exp_add]
    calc
      _ = (hyp1F1 (-a) (1 + a) (-z) * Real.exp z) *
          (hyp1F1 a (1 + a) (-z) * Real.exp z) := by ring
      _ ≤ _ := by
        rw [kummer_transform (-a) (1 + a) z (by positivity),
          kummer_transform a (1 + a) z (by positivity), ← Real.exp_add, ← two_mul,
          sub_neg_eq_add]
        exact positive_product a (1 + a) z ha.le (by linarith) hz.le
  · subst z
    simp [lowerGamma]

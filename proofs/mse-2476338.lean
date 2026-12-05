import OMAStatements.S_mse_2476338

namespace OMA.P_mse_2476338

open OMA.S_mse_2476338 Filter Topology

private def q7 (a q : ℂ) : ℕ → ℂ
  | 0 => -1
  | n + 1 =>
    let j := n / 2 + 1
    if n % 2 = 0 then a * q ^ j else -(q ^ j)

private lemma q30 (a q : ℂ) (m : ℕ) :
    hNum a q (2 * m + 2) = q7 a q (m + 1) := by
  simp only [hNum, q7]
  have hdiv : (2 * m) / 4 = m / 2 := by omega
  rw [hdiv]
  by_cases hm : m % 2 = 0
  · have h4 : (2 * m) % 4 = 0 := by omega
    simp [hm, h4]
  · have h1 : m % 2 = 1 := by omega
    have h4 : (2 * m) % 4 = 2 := by omega
    simp [hm, h4]

private lemma q44 (a q : ℂ) (m : ℕ) :
    hNum a q (2 * m + 3) = -(q7 a q (m + 1)) := by
  rw [show 2 * m + 3 = (2 * m + 1) + 2 from rfl]
  simp only [hNum, q7]
  have hdiv : (2 * m + 1) / 4 = m / 2 := by omega
  rw [hdiv]
  by_cases hm : m % 2 = 0
  · have h4 : (2 * m + 1) % 4 = 1 := by omega
    simp [hm, h4]
  · have h4 : (2 * m + 1) % 4 = 3 := by omega
    simp [hm, h4]

private lemma q14 (a q : ℂ) (m : ℕ) :
    q7 a q m * q7 a q (m + 1) = fNum a q (m + 1) := by
  cases m with
  | zero =>
    simp [q7, fNum]
  | succ k =>
    simp only [q7, fNum]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      have hd : (k + 1) / 2 = k / 2 := by omega
      have he : (k / 2 + 1) + (k / 2 + 1) = k + 2 := by omega
      simp only [hk, ↓reduceIte, hk1, hd]
      calc a * q ^ (k / 2 + 1) * -(q ^ (k / 2 + 1))
          = -a * (q ^ (k / 2 + 1) * q ^ (k / 2 + 1)) := by ring
        _ = -a * q ^ (k + 2) := by rw [← pow_add, he]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hd : (k + 1) / 2 = k / 2 + 1 := by omega
      have he : (k / 2 + 1) + (k / 2 + 1 + 1) = k + 2 := by omega
      simp only [hk, ↓reduceIte, hk1, hd]
      calc -(q ^ (k / 2 + 1)) * (a * q ^ (k / 2 + 1 + 1))
          = -a * (q ^ (k / 2 + 1) * q ^ (k / 2 + 1 + 1)) := by ring
        _ = -a * q ^ (k + 2) := by rw [← pow_add, he]

private lemma q12 (a q : ℂ) (m : ℕ) :
    cfPair 0 (hNum a q) (2 * m + 1) =
      let ((pF, qF), (pF1, qF1)) := cfPair 1 (fNum a q) m
      ((pF, qF), (pF + q7 a q m * pF1, qF + q7 a q m * qF1)) := by
  induction m with
  | zero =>
    simp [cfPair, hNum, q7]
  | succ m ih =>
    rcases hF : cfPair 1 (fNum a q) m with ⟨⟨pF, qF⟩, ⟨pF1, qF1⟩⟩
    rw [hF] at ih
    dsimp only at ih
    have q47 : cfPair 0 (hNum a q) (2 * m + 2) =
        ((pF + fNum a q (m + 1) * pF1 + q7 a q (m + 1) * pF,
          qF + fNum a q (m + 1) * qF1 + q7 a q (m + 1) * qF),
         (pF, qF)) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, cfPair, ih, q30]
      have hmul := q14 a q m
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · linear_combination pF1 * hmul
      · linear_combination qF1 * hmul
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 from by omega, cfPair, q47, q44]
    rw [cfPair, hF]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ring

private lemma q17 (a q : ℂ) (m : ℕ) :
    (cfPair 0 (hNum a q) (2 * m + 2)).1 =
      ((cfPair 1 (fNum a q) (m + 1)).1.1 + q7 a q (m + 1) * (cfPair 1 (fNum a q) m).1.1,
       (cfPair 1 (fNum a q) (m + 1)).1.2 + q7 a q (m + 1) * (cfPair 1 (fNum a q) m).1.2) := by
  have hodd := q12 a q m
  rcases hF : cfPair 1 (fNum a q) m with ⟨⟨pF, qF⟩, ⟨pF1, qF1⟩⟩
  rw [hF] at hodd
  dsimp only at hodd
  rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, cfPair, hodd, q30]
  rw [cfPair, hF]
  have hmul := q14 a q m
  refine Prod.ext ?_ ?_
  · linear_combination pF1 * hmul
  · linear_combination qF1 * hmul

/-- The unified Rogers-Ramanujan numerator/denominator recurrence:
`q0 a q 0 = 1`, `q0 a q 1 = 1`, `q0 a q (n+2) = q0 a q (n+1) - a * q^(n+1) * q0 a q n`. -/
private def q0 (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | n + 2 => q0 a q (n + 1) - a * q ^ (n + 1) * q0 a q n

private lemma q11 (a q : ℂ) (m : ℕ) :
    cfPair 1 (fNum a q) m =
      ((q0 a q (m + 1), q0 (a * q) q m),
       (q0 a q m, if m = 0 then 0 else q0 (a * q) q (m - 1))) := by
  induction m with
  | zero =>
    simp [cfPair, q0]
  | succ m ih =>
    rw [cfPair, ih]
    dsimp only
    cases m with
    | zero =>
      simp [q0, fNum]
      ring
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, fNum]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · conv_rhs => rw [q0]
        ring
      · have hr : q0 (a * q) q (k + 2) =
            q0 (a * q) q (k + 1) - (a * q) * q ^ (k + 1) * q0 (a * q) q k := rfl
        have hpow : q ^ (k + 2) = q * q ^ (k + 1) := by rw [pow_succ']
        rw [hr, hpow]; ring

private lemma q32 (a q : ℂ) (n : ℕ) :
    q0 a q (n + 2) = q0 (a * q) q (n + 1) - a * q * q0 (a * q ^ 2) q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [q0]
    | 1 => simp [q0]; ring
    | k + 2 =>
      have hL : q0 a q (k + 4) = q0 a q (k + 3) - a * q ^ (k + 3) * q0 a q (k + 2) := rfl
      have hR1 : q0 (a * q) q (k + 3) =
          q0 (a * q) q (k + 2) - (a * q) * q ^ (k + 2) * q0 (a * q) q (k + 1) := rfl
      have hR2 : q0 (a * q ^ 2) q (k + 2) =
          q0 (a * q ^ 2) q (k + 1) - (a * q ^ 2) * q ^ (k + 1) * q0 (a * q ^ 2) q k := rfl
      rw [hL, ih (k + 1) (by omega), ih k (by omega), hR1, hR2]
      have hp3 : q ^ (k + 3) = q ^ 3 * q ^ k := by
        rw [show k + 3 = 3 + k from by omega, pow_add]
      have hp2 : q ^ (k + 2) = q ^ 2 * q ^ k := by
        rw [show k + 2 = 2 + k from by omega, pow_add]
      have hp1 : q ^ (k + 1) = q * q ^ k := by
        rw [show k + 1 = 1 + k from by omega, pow_add, pow_one]
      rw [hp3, hp2, hp1]
      ring

private lemma q10 {n : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∏ k ∈ Finset.range n, (1 + f k) ≤ Real.exp (∑ k ∈ Finset.range n, f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have h1 : 0 ≤ ∏ k ∈ Finset.range n, (1 + f k) :=
      Finset.prod_nonneg (fun k _ => by linarith [hf k])
    have h2 : 1 + f n ≤ Real.exp (f n) := by
      have := Real.add_one_le_exp (f n); linarith
    have h3 : 0 ≤ Real.exp (f n) := le_of_lt (Real.exp_pos _)
    exact mul_le_mul ih h2 (by linarith [hf n]) (le_of_lt (Real.exp_pos _))

private lemma q19 (a q : ℂ) (n : ℕ) :
    ‖q0 a q n‖ ≤ ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖q‖ ^ k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [q0]
    | 1 =>
      simp only [q0, norm_one, Finset.prod_range_one, pow_zero, mul_one]
      linarith [norm_nonneg a]
    | k + 2 =>
      rw [q0]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have q35 : ∏ i ∈ Finset.range k, (1 + ‖a‖ * ‖q‖ ^ i) ≤
          ∏ i ∈ Finset.range (k + 1), (1 + ‖a‖ * ‖q‖ ^ i) := by
        rw [Finset.prod_range_succ]
        have hp0 : 0 ≤ ∏ i ∈ Finset.range k, (1 + ‖a‖ * ‖q‖ ^ i) :=
          Finset.prod_nonneg (fun i _ => by positivity)
        have hfac : 1 ≤ 1 + ‖a‖ * ‖q‖ ^ k := by linarith [mul_nonneg (norm_nonneg a) (pow_nonneg (norm_nonneg q) k)]
        nlinarith
      have h0' : ‖q0 a q k‖ ≤ ∏ i ∈ Finset.range (k + 1), (1 + ‖a‖ * ‖q‖ ^ i) :=
        le_trans h0 q35
      calc ‖q0 a q (k + 1) - a * q ^ (k + 1) * q0 a q k‖
          ≤ ‖q0 a q (k + 1)‖ + ‖a * q ^ (k + 1) * q0 a q k‖ := norm_sub_le _ _
        _ = ‖q0 a q (k + 1)‖ + ‖a‖ * ‖q‖ ^ (k + 1) * ‖q0 a q k‖ := by
            simp only [norm_mul, norm_pow]
        _ ≤ (∏ i ∈ Finset.range (k + 1), (1 + ‖a‖ * ‖q‖ ^ i)) +
              ‖a‖ * ‖q‖ ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), (1 + ‖a‖ * ‖q‖ ^ i)) := by
            gcongr
        _ = (∏ i ∈ Finset.range (k + 1), (1 + ‖a‖ * ‖q‖ ^ i)) * (1 + ‖a‖ * ‖q‖ ^ (k + 1)) := by ring
        _ = ∏ i ∈ Finset.range (k + 2), (1 + ‖a‖ * ‖q‖ ^ i) := (Finset.prod_range_succ _ _).symm

private lemma q5 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have h1 : 0 < 1 - r := by linarith
  have hsum := geom_sum_eq (ne_of_lt hr1) n
  rw [hsum]
  have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    have : r - 1 ≠ 0 := by linarith
    have : 1 - r ≠ 0 := by linarith
    field_simp; ring]
  rw [div_eq_mul_inv]
  nlinarith [inv_pos.mpr h1]

private lemma q20 (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖q0 a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  calc ‖q0 a q n‖
      ≤ ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖q‖ ^ k) := q19 a q n
    _ ≤ Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k) :=
        q10 _ (fun k => by positivity)
    _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (q5 (norm_nonneg q) hq n) (norm_nonneg a)

private lemma q16 (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖q0 a q (n + 1) - q0 a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖ * ‖q‖ ^ n := by
  cases n with
  | zero =>
    simp only [q0, sub_self, norm_zero, pow_zero, mul_one]
    positivity
  | succ k =>
    rw [q0]
    have hsub : q0 a q (k + 1) - a * q ^ (k + 1) * q0 a q k - q0 a q (k + 1) =
        -(a * q ^ (k + 1) * q0 a q k) := by ring
    rw [hsub, norm_neg, norm_mul, norm_mul, norm_pow]
    have hbd := q20 a q hq k
    have h1 : 0 ≤ ‖a‖ * ‖q‖ ^ (k + 1) := by positivity
    calc ‖a‖ * ‖q‖ ^ (k + 1) * ‖q0 a q k‖
        ≤ ‖a‖ * ‖q‖ ^ (k + 1) * Real.exp (‖a‖ / (1 - ‖q‖)) :=
          mul_le_mul_of_nonneg_left hbd h1
      _ = Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖ * ‖q‖ ^ (k + 1) := by ring

private lemma q31 (a q : ℂ) (hq : ‖q‖ < 1) : CauchySeq (q0 a q) := by
  apply cauchySeq_of_le_geometric ‖q‖ (Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖) hq
  intro n
  rw [dist_eq_norm, norm_sub_rev]
  exact q16 a q hq n

private noncomputable def q9 (a q : ℂ) : ℂ :=
  limUnder atTop (q0 a q)

private lemma q3 (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (q0 a q) atTop (nhds (q9 a q)) := by
  have hconv : ∃ L, Tendsto (q0 a q) atTop (nhds L) :=
    cauchySeq_tendsto_of_complete (q31 a q hq)
  exact tendsto_nhds_limUnder hconv

private lemma q33 (a q : ℂ) (hq : ‖q‖ < 1) :
    q9 a q = q9 (a * q) q - a * q * q9 (a * q ^ 2) q := by
  have hL : Tendsto (fun n => q0 a q (n + 2)) atTop (nhds (q9 a q)) :=
    (q3 a q hq).comp (tendsto_add_atTop_nat 2)
  have hR1 : Tendsto (fun n => q0 (a * q) q (n + 1)) atTop (nhds (q9 (a * q) q)) :=
    (q3 (a * q) q hq).comp (tendsto_add_atTop_nat 1)
  have hR2 : Tendsto (fun n => a * q * q0 (a * q ^ 2) q n) atTop
      (nhds (a * q * q9 (a * q ^ 2) q)) :=
    tendsto_const_nhds.mul (q3 (a * q ^ 2) q hq)
  have hR : Tendsto (fun n => q0 a q (n + 2)) atTop
      (nhds (q9 (a * q) q - a * q * q9 (a * q ^ 2) q)) := by
    have := hR1.sub hR2
    simpa only [← q32 a q] using this
  exact tendsto_nhds_unique hL hR

private lemma q22 (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖q0 a q n - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖ / (1 - ‖q‖) := by
  have htel : q0 a q n - 1 = ∑ k ∈ Finset.range n, (q0 a q (k + 1) - q0 a q k) := by
    rw [Finset.sum_range_sub (q0 a q) n, q0]
  rw [htel]
  calc ‖∑ k ∈ Finset.range n, (q0 a q (k + 1) - q0 a q k)‖
      ≤ ∑ k ∈ Finset.range n, ‖q0 a q (k + 1) - q0 a q k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖ * ‖q‖ ^ k) :=
        Finset.sum_le_sum (fun k _ => q16 a q hq k)
    _ = (Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖) * ∑ k ∈ Finset.range n, ‖q‖ ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖) * (1 - ‖q‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (q5 (norm_nonneg q) hq n) (by positivity)
    _ = Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖ / (1 - ‖q‖) := by ring

private lemma q23 (a q : ℂ) (hq : ‖q‖ < 1) :
    ‖q9 a q - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * ‖a‖ / (1 - ‖q‖) := by
  have h := ((q3 a q hq).sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
  exact le_of_tendsto h (Eventually.of_forall (q22 a q hq))

-- Lower bound on ‖qPoch q n‖ for all n : ℕ when ‖q‖ < 1
private lemma q25 {n : ℕ} (f : ℕ → ℝ) (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1) :
    1 - ∑ k ∈ Finset.range n, f k ≤ ∏ k ∈ Finset.range n, (1 - f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 : 0 ≤ 1 - f n := by linarith [hf1 n]
    have h2 : (1 - ∑ k ∈ Finset.range n, f k) * (1 - f n) ≤
        (∏ k ∈ Finset.range n, (1 - f k)) * (1 - f n) :=
      mul_le_mul_of_nonneg_right ih h1
    have q34 : 0 ≤ ∑ k ∈ Finset.range n, f k := Finset.sum_nonneg (fun k _ => hf0 k)
    have q21 : 0 ≤ (∑ k ∈ Finset.range n, f k) * f n := mul_nonneg q34 (hf0 n)
    linarith

private lemma q2 (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ‖qPoch q n‖ := by
  set r : ℝ := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have h1r : 0 < 1 - r := by linarith
  have q24 : Tendsto (fun N : ℕ => r ^ (N + 1) / (1 - r)) atTop (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hq).comp (tendsto_add_atTop_nat 1)).div_const (1 - r)
    simpa using this
  obtain ⟨N, hN⟩ := (tendsto_order.mp q24).2 (1 / 2) (by norm_num) |>.exists
  set cN : ℝ := ∏ k ∈ Finset.range N, (1 - r ^ (k + 1))
  have hcN_pos : 0 < cN := by
    apply Finset.prod_pos
    intro k _
    have : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hq (Nat.succ_ne_zero k)
    linarith
  refine ⟨cN / 2, by linarith, fun n => ?_⟩
  have q41 : ∏ k ∈ Finset.range n, (1 - r ^ (k + 1)) ≤ ‖qPoch q n‖ := by
    unfold qPoch
    rw [norm_prod]
    apply Finset.prod_le_prod
    · intro k _
      have : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 (le_of_lt hq)
      linarith
    · intro k _
      have htri := norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
      simpa only [norm_one, norm_pow] using htri
  refine le_trans ?_ q41
  by_cases hn : n ≤ N
  · have hsub : cN ≤ ∏ k ∈ Finset.range n, (1 - r ^ (k + 1)) := by
      have q27 : ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) =
          (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) *
            (∏ k ∈ Finset.Ico n N, (1 - r ^ (k + 1))) := by
        rw [← Finset.prod_union (Finset.disjoint_left.mpr (fun x hx1 hx2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega))]
        congr 1
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      rw [show cN = ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) from rfl, q27]
      have htail_le : ∏ k ∈ Finset.Ico n N, (1 - r ^ (k + 1)) ≤ 1 :=
        Finset.prod_le_one (fun k _ => by have := pow_le_one₀ hr0 (le_of_lt hq) (n := k + 1); linarith)
          (fun k _ => by have : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _; linarith)
      have hhead_pos : 0 ≤ ∏ k ∈ Finset.range n, (1 - r ^ (k + 1)) :=
        Finset.prod_nonneg (fun k _ => by have := pow_le_one₀ hr0 (le_of_lt hq) (n := k + 1); linarith)
      nlinarith
    linarith
  · push Not at hn
    have q27 : ∏ k ∈ Finset.range n, (1 - r ^ (k + 1)) =
        cN * ∏ k ∈ Finset.range (n - N), (1 - r ^ (N + k + 1)) := by
      have h1 : n = N + (n - N) := by omega
      conv_lhs => rw [h1, Finset.prod_range_add]
    rw [q27]
    have htail : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range (n - N), (1 - r ^ (N + k + 1)) := by
      have hweier := q25 (n := n - N) (fun k => r ^ (N + k + 1))
        (fun k => pow_nonneg hr0 _) (fun k => pow_le_one₀ hr0 (le_of_lt hq))
      have hsum_le : ∑ k ∈ Finset.range (n - N), r ^ (N + k + 1) ≤ r ^ (N + 1) / (1 - r) := by
        have hfac : ∑ k ∈ Finset.range (n - N), r ^ (N + k + 1) =
            r ^ (N + 1) * ∑ k ∈ Finset.range (n - N), r ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [← pow_add]
          congr 1; omega
        rw [hfac, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (q5 hr0 hq (n - N)) (pow_nonneg hr0 _)
      linarith
    nlinarith

private lemma q28 (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : qPoch q n ≠ 0 := by
  obtain ⟨c, hc, hle⟩ := q2 q hq
  intro h0
  have := hle n
  rw [h0, norm_zero] at this
  linarith

private lemma q4 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-a) ^ n * q ^ (n ^ 2) / qPoch q n) := by
  obtain ⟨c, hc, hle⟩ := q2 q hq
  have q24 : Tendsto (fun n : ℕ => ‖a‖ * ‖q‖ ^ n) atTop (nhds 0) := by
    have := (tendsto_const_nhds (x := ‖a‖)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    simpa using this
  obtain ⟨N, hN⟩ := (tendsto_order.mp q24).2 (1 / 2) (by norm_num) |>.exists_forall_of_atTop
  apply Summable.of_norm_bounded_eventually (g := fun n : ℕ => (1 / c) * (1 / 2 : ℝ) ^ n)
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / c)
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_pow]
    have hqn : c ≤ ‖qPoch q n‖ := hle n
    have hdiv : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) / ‖qPoch q n‖ ≤ ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) / c :=
      div_le_div_of_nonneg_left (by positivity) hc hqn
    have hnum : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
      rw [sq, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt (hN n hn)) n
    calc ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) / ‖qPoch q n‖
        ≤ ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) / c := hdiv
      _ ≤ (1 / 2 : ℝ) ^ n / c := div_le_div_of_nonneg_right hnum (le_of_lt hc)
      _ = (1 / c) * (1 / 2 : ℝ) ^ n := by ring

private noncomputable def q1 (a q : ℂ) : ℂ :=
  ∑' n : ℕ, (-a) ^ n * q ^ (n ^ 2) / qPoch q n

private lemma q26 (a q : ℂ) (hq : ‖q‖ < 1) :
    q1 a q = q1 (a * q) q - a * q * q1 (a * q ^ 2) q := by
  have hs0 := q4 a q hq
  have hs1 := q4 (a * q) q hq
  have hs2 := q4 (a * q ^ 2) q hq
  have hsub : q1 a q - q1 (a * q) q =
      ∑' n : ℕ, ((-a) ^ n * q ^ (n ^ 2) / qPoch q n -
        (-(a * q)) ^ n * q ^ (n ^ 2) / qPoch q n) :=
    (hs0.tsum_sub hs1).symm
  have q49 : (∑' n : ℕ, ((-a) ^ n * q ^ (n ^ 2) / qPoch q n -
        (-(a * q)) ^ n * q ^ (n ^ 2) / qPoch q n)) =
      ∑' k : ℕ, ((-a) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1) -
        (-(a * q)) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1)) := by
    rw [(hs0.sub hs1).tsum_eq_zero_add]
    simp [qPoch]
  have hterm : ∀ k : ℕ,
      (-a) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1) -
        (-(a * q)) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1) =
      -(a * q) * ((-(a * q ^ 2)) ^ k * q ^ (k ^ 2) / qPoch q k) := by
    intro k
    have hpoch : qPoch q (k + 1) = qPoch q k * (1 - q ^ (k + 1)) :=
      Finset.prod_range_succ (fun i => 1 - q ^ (i + 1)) k
    have h1q : 1 - q ^ (k + 1) ≠ 0 := by
      intro h0
      have : ‖q ^ (k + 1)‖ = 1 := by
        have heq : q ^ (k + 1) = 1 := (sub_eq_zero.mp h0).symm
        rw [heq, norm_one]
      rw [norm_pow] at this
      have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
      linarith
    have hpk : qPoch q k ≠ 0 := q28 q hq k
    rw [hpoch]
    have hpow1 : (-(a * q)) ^ (k + 1) = (-a) ^ (k + 1) * q ^ (k + 1) := by
      rw [show -(a * q) = (-a) * q by ring, mul_pow]
    have hpow2 : (-(a * q ^ 2)) ^ k = (-a) ^ k * q ^ (2 * k) := by
      rw [show -(a * q ^ 2) = (-a) * q ^ 2 by ring, mul_pow, ← pow_mul]
    have hpow3 : q ^ ((k + 1) ^ 2) = q * q ^ (2 * k) * q ^ (k ^ 2) := by
      rw [show (k + 1) ^ 2 = 1 + 2 * k + k ^ 2 by ring, pow_add, pow_add, pow_one]
    calc (-a) ^ (k + 1) * q ^ ((k + 1) ^ 2) / (qPoch q k * (1 - q ^ (k + 1))) -
          (-(a * q)) ^ (k + 1) * q ^ ((k + 1) ^ 2) / (qPoch q k * (1 - q ^ (k + 1)))
        = ((-a) ^ (k + 1) * q ^ ((k + 1) ^ 2) * (1 - q ^ (k + 1))) /
            (qPoch q k * (1 - q ^ (k + 1))) := by rw [hpow1]; ring
      _ = (-a) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q k :=
            mul_div_mul_right _ _ h1q
      _ = -(a * q) * ((-(a * q ^ 2)) ^ k * q ^ (k ^ 2) / qPoch q k) := by
            rw [hpow2, hpow3, pow_succ']; ring
  rw [q49] at hsub
  simp_rw [hterm] at hsub
  rw [tsum_mul_left] at hsub
  change q1 a q - q1 (a * q) q = -(a * q) * q1 (a * q ^ 2) q at hsub
  linear_combination hsub

private lemma q15 (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖q1 z q - 1‖ ≤ C * ‖z‖ := by
  obtain ⟨c, hc, hle⟩ := q2 q hq
  refine ⟨2 / c, by positivity, fun z hz => ?_⟩
  have hs := q4 z q hq
  have q27 : q1 z q - 1 =
      ∑' k : ℕ, (-z) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1) := by
    unfold q1
    rw [hs.tsum_eq_zero_add]
    have h0 : (-z) ^ 0 * q ^ (0 ^ 2) / qPoch q 0 = 1 := by simp [qPoch]
    rw [h0, add_sub_cancel_left]
  rw [q27]
  have q37 : Summable (fun k : ℕ => (‖z‖ / c) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (‖z‖ / c)
  have hbd : ∀ k : ℕ,
      ‖(-z) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1)‖ ≤ (‖z‖ / c) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_pow, pow_succ']
    have hqn : c ≤ ‖qPoch q (k + 1)‖ := hle (k + 1)
    have hq1 : ‖q‖ ^ ((k + 1) ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) (le_of_lt hq)
    have hzpow : ‖z‖ ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
    have hnn1 : 0 ≤ ‖z‖ * ‖z‖ ^ k := mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg z) k)
    have hnn2 : 0 ≤ ‖z‖ * ‖z‖ ^ k * ‖q‖ ^ ((k + 1) ^ 2) :=
      mul_nonneg hnn1 (pow_nonneg (norm_nonneg q) _)
    have q48 : ‖z‖ * ‖z‖ ^ k * ‖q‖ ^ ((k + 1) ^ 2) ≤ ‖z‖ * (1 / 2 : ℝ) ^ k := by
      have h1 : ‖z‖ * ‖z‖ ^ k * ‖q‖ ^ ((k + 1) ^ 2) ≤ ‖z‖ * ‖z‖ ^ k * 1 :=
        mul_le_mul_of_nonneg_left hq1 hnn1
      have h2 : ‖z‖ * ‖z‖ ^ k ≤ ‖z‖ * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hzpow (norm_nonneg z)
      linarith
    calc ‖z‖ * ‖z‖ ^ k * ‖q‖ ^ ((k + 1) ^ 2) / ‖qPoch q (k + 1)‖
        ≤ ‖z‖ * ‖z‖ ^ k * ‖q‖ ^ ((k + 1) ^ 2) / c :=
          div_le_div_of_nonneg_left hnn2 hc hqn
      _ ≤ (‖z‖ * (1 / 2 : ℝ) ^ k) / c :=
          div_le_div_of_nonneg_right q48 (le_of_lt hc)
      _ = (‖z‖ / c) * (1 / 2 : ℝ) ^ k := by ring
  have q36 : Summable (fun k : ℕ => ‖(-z) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd q37
  calc ‖∑' k : ℕ, (-z) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1)‖
      ≤ ∑' k : ℕ, ‖(-z) ^ (k + 1) * q ^ ((k + 1) ^ 2) / qPoch q (k + 1)‖ :=
        norm_tsum_le_tsum_norm q36
    _ ≤ ∑' k : ℕ, (‖z‖ / c) * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum hbd q36 q37
    _ = (‖z‖ / c) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = (‖z‖ / c) * (1 - (1 / 2 : ℝ))⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (2 / c) * ‖z‖ := by
        have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [h2]; ring

private lemma q6 (a q : ℂ) (hq : ‖q‖ < 1) :
    q9 a q = q1 a q := by
  let Δ : ℂ → ℂ := fun z => q9 z q - q1 z q
  have hrec : ∀ z : ℂ, Δ z = Δ (z * q) - z * q * Δ (z * q ^ 2) := by
    intro z
    simp only [Δ]
    rw [q33 z q hq, q26 z q hq]
    ring
  have q39 : ∀ z : ℂ,
      max ‖Δ z‖ ‖Δ (z * q)‖ ≤ (1 + ‖z‖ * ‖q‖) * max ‖Δ (z * q)‖ ‖Δ (z * q ^ 2)‖ := by
    intro z
    apply max_le
    · rw [hrec z]
      calc ‖Δ (z * q) - z * q * Δ (z * q ^ 2)‖
          ≤ ‖Δ (z * q)‖ + ‖z * q * Δ (z * q ^ 2)‖ := norm_sub_le _ _
        _ = ‖Δ (z * q)‖ + ‖z‖ * ‖q‖ * ‖Δ (z * q ^ 2)‖ := by rw [norm_mul, norm_mul]
        _ ≤ max ‖Δ (z * q)‖ ‖Δ (z * q ^ 2)‖ + ‖z‖ * ‖q‖ * max ‖Δ (z * q)‖ ‖Δ (z * q ^ 2)‖ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (1 + ‖z‖ * ‖q‖) * max ‖Δ (z * q)‖ ‖Δ (z * q ^ 2)‖ := by ring
    · have h1 : (1 : ℝ) ≤ 1 + ‖z‖ * ‖q‖ := by
        linarith [mul_nonneg (norm_nonneg z) (norm_nonneg q)]
      have h2 : 0 ≤ max ‖Δ (z * q)‖ ‖Δ (z * q ^ 2)‖ := le_trans (norm_nonneg _) (le_max_left _ _)
      calc ‖Δ (z * q)‖
          ≤ 1 * max ‖Δ (z * q)‖ ‖Δ (z * q ^ 2)‖ := by rw [one_mul]; exact le_max_left _ _
        _ ≤ (1 + ‖z‖ * ‖q‖) * max ‖Δ (z * q)‖ ‖Δ (z * q ^ 2)‖ :=
            mul_le_mul_of_nonneg_right h1 h2
  have hiter : ∀ N : ℕ,
      max ‖Δ a‖ ‖Δ (a * q)‖ ≤
        (∏ k ∈ Finset.range N, (1 + ‖a‖ * ‖q‖ ^ (k + 1))) *
          max ‖Δ (a * q ^ N)‖ ‖Δ (a * q ^ (N + 1))‖ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := q39 (a * q ^ N)
      have hnorm : ‖a * q ^ N‖ * ‖q‖ = ‖a‖ * ‖q‖ ^ (N + 1) := by
        rw [norm_mul, norm_pow, pow_succ]; ring
      rw [hnorm] at hs
      have hq1 : a * q ^ N * q = a * q ^ (N + 1) := by rw [mul_assoc, ← pow_succ]
      have hq2 : a * q ^ N * q ^ 2 = a * q ^ (N + 2) := by
        rw [mul_assoc, ← pow_add]
      rw [hq1, hq2] at hs
      have q21 : 0 ≤ ∏ k ∈ Finset.range N, (1 + ‖a‖ * ‖q‖ ^ (k + 1)) :=
        Finset.prod_nonneg (fun k _ => by positivity)
      calc max ‖Δ a‖ ‖Δ (a * q)‖
          ≤ (∏ k ∈ Finset.range N, (1 + ‖a‖ * ‖q‖ ^ (k + 1))) *
              ((1 + ‖a‖ * ‖q‖ ^ (N + 1)) * max ‖Δ (a * q ^ (N + 1))‖ ‖Δ (a * q ^ (N + 2))‖) :=
            le_trans ih (mul_le_mul_of_nonneg_left hs q21)
        _ = (∏ k ∈ Finset.range (N + 1), (1 + ‖a‖ * ‖q‖ ^ (k + 1))) *
              max ‖Δ (a * q ^ (N + 1))‖ ‖Δ (a * q ^ (N + 2))‖ := by
            rw [Finset.prod_range_succ]; ring
  have q40 : ∀ N : ℕ,
      ∏ k ∈ Finset.range N, (1 + ‖a‖ * ‖q‖ ^ (k + 1)) ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
    intro N
    calc ∏ k ∈ Finset.range N, (1 + ‖a‖ * ‖q‖ ^ (k + 1))
        ≤ Real.exp (∑ k ∈ Finset.range N, ‖a‖ * ‖q‖ ^ (k + 1)) :=
          q10 _ (fun k => by positivity)
      _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          have hsum : ∑ k ∈ Finset.range N, ‖a‖ * ‖q‖ ^ (k + 1) ≤
              ∑ k ∈ Finset.range N, ‖a‖ * ‖q‖ ^ k := by
            apply Finset.sum_le_sum
            intro k _
            have : ‖q‖ ^ (k + 1) ≤ ‖q‖ ^ k := by
              rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg q) k]
            exact mul_le_mul_of_nonneg_left this (norm_nonneg a)
          have q37 := q5 (norm_nonneg q) hq N
          have hsum2 : ∑ k ∈ Finset.range N, ‖a‖ * ‖q‖ ^ (k + 1) ≤
              ‖a‖ * ∑ k ∈ Finset.range N, ‖q‖ ^ k := by
            rw [Finset.mul_sum]; exact hsum
          rw [div_eq_mul_inv]
          exact le_trans hsum2 (mul_le_mul_of_nonneg_left q37 (norm_nonneg a))
  obtain ⟨C, hC, hS_bd⟩ := q15 q hq
  have hΔ_bd : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ‖Δ z‖ ≤ (Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (1 - ‖q‖) + C) * ‖z‖ := by
    intro z hz
    have h1 := q23 z q hq
    have h2 := hS_bd z hz
    have hexp : Real.exp (‖z‖ / (1 - ‖q‖)) ≤ Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right hz (by linarith)
    have h1' : ‖q9 z q - 1‖ ≤ (Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (1 - ‖q‖)) * ‖z‖ := by
      calc ‖q9 z q - 1‖
          ≤ Real.exp (‖z‖ / (1 - ‖q‖)) * ‖z‖ / (1 - ‖q‖) := h1
        _ ≤ Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) * ‖z‖ / (1 - ‖q‖) := by gcongr
        _ = (Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (1 - ‖q‖)) * ‖z‖ := by ring
    have htri : ‖Δ z‖ ≤ ‖q9 z q - 1‖ + ‖q1 z q - 1‖ := by
      have : Δ z = (q9 z q - 1) - (q1 z q - 1) := by simp only [Δ]; ring
      rw [this]
      exact norm_sub_le _ _
    linarith
  have hΔ_zero : Tendsto (fun N : ℕ => ‖Δ (a * q ^ N)‖) atTop (nhds 0) := by
    have q24 : Tendsto (fun N : ℕ => ‖a‖ * ‖q‖ ^ N) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := ‖a‖)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
      simpa using this
    obtain ⟨N0, hN0⟩ := (tendsto_order.mp q24).2 (1 / 2) (by norm_num) |>.exists_forall_of_atTop
    set K : ℝ := Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (1 - ‖q‖) + C
    apply squeeze_zero_norm' (a := fun N => K * (‖a‖ * ‖q‖ ^ N))
    · filter_upwards [eventually_ge_atTop N0] with N hN
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hz : ‖a * q ^ N‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_pow]; exact le_of_lt (hN0 N hN)
      simpa [norm_mul, norm_pow] using hΔ_bd (a * q ^ N) hz
    · simpa using (tendsto_const_nhds (x := K)).mul q24
  have q38 : Tendsto (fun N : ℕ =>
      Real.exp (‖a‖ / (1 - ‖q‖)) * max ‖Δ (a * q ^ N)‖ ‖Δ (a * q ^ (N + 1))‖) atTop (nhds 0) := by
    have h1 := hΔ_zero.max (hΔ_zero.comp (tendsto_add_atTop_nat 1))
    have h2 := tendsto_const_nhds (x := Real.exp (‖a‖ / (1 - ‖q‖))).mul h1
    simpa using h2
  have q29 : ‖Δ a‖ ≤ 0 := by
    apply ge_of_tendsto q38
    filter_upwards with N
    have hle1 : ‖Δ a‖ ≤ max ‖Δ a‖ ‖Δ (a * q)‖ := le_max_left _ _
    have hle2 := hiter N
    have hle3 : (∏ k ∈ Finset.range N, (1 + ‖a‖ * ‖q‖ ^ (k + 1))) *
          max ‖Δ (a * q ^ N)‖ ‖Δ (a * q ^ (N + 1))‖ ≤
        Real.exp (‖a‖ / (1 - ‖q‖)) * max ‖Δ (a * q ^ N)‖ ‖Δ (a * q ^ (N + 1))‖ :=
      mul_le_mul_of_nonneg_right (q40 N) (le_trans (norm_nonneg _) (le_max_left _ _))
    linarith
  have h0 : Δ a = 0 := norm_le_zero_iff.mp q29
  exact sub_eq_zero.mp h0

private lemma q13 (a q : ℂ) :
    q1 (a * q) q = ∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1)) / qPoch q n := by
  unfold q1
  congr 1
  ext n
  have h1 : (-(a * q)) ^ n = (-a) ^ n * q ^ n := by
    rw [show -(a * q) = (-a) * q by ring, mul_pow]
  have h2 : q ^ n * q ^ (n ^ 2) = q ^ (n * (n + 1)) := by
    rw [← pow_add]
    congr 1; ring
  rw [h1]
  calc (-a) ^ n * q ^ n * q ^ (n ^ 2) / qPoch q n
      = (-a) ^ n * (q ^ n * q ^ (n ^ 2)) / qPoch q n := by ring
    _ = (-a) ^ n * q ^ (n * (n + 1)) / qPoch q n := by rw [h2]

private lemma q18 (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (q7 a q) atTop (nhds 0) := by
  have q24 : Tendsto (fun m : ℕ => ‖q‖ ^ ((m - 1) / 2 + 1)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun m : ℕ => (m - 1) / 2 + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b + 1, fun n hn => by omega⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp hdiv
  apply squeeze_zero_norm' (a := fun m => max ‖a‖ 1 * ‖q‖ ^ ((m - 1) / 2 + 1))
  · filter_upwards [eventually_ge_atTop 1] with m hm
    cases m with
    | zero => omega
    | succ k =>
      simp only [q7, Nat.add_sub_cancel]
      split_ifs
      · rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg q) _)
      · rw [norm_neg, norm_pow]
        have : 1 * ‖q‖ ^ (k / 2 + 1) ≤ max ‖a‖ 1 * ‖q‖ ^ (k / 2 + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg q) _)
        linarith
  · simpa using (tendsto_const_nhds (x := max ‖a‖ 1)).mul q24

private lemma q8 {f : ℕ → ℂ} {L : ℂ}
    (hodd : Tendsto (fun m => f (2 * m + 1)) atTop (nhds L))
    (heven : Tendsto (fun m => f (2 * m + 2)) atTop (nhds L)) :
    Tendsto f atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at hodd heven ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hodd ε hε
  obtain ⟨N2, hN2⟩ := heven ε hε
  refine ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : k ≥ 1 := by omega
    have heq : n = 2 * (k - 1) + 2 := by omega
    rw [heq]
    exact hN2 (k - 1) (by omega)
  · rw [hk]
    exact hN1 k (by omega)

private theorem main_proof : type_of% @OMA.S_mse_2476338.main := by
  intro a q hq hden
  have hP : Tendsto (fun m => (cfPair 1 (fNum a q) m).1.1) atTop (nhds (q1 a q)) := by
    have heq : (fun m => (cfPair 1 (fNum a q) m).1.1) = fun m => q0 a q (m + 1) := by
      ext m; rw [q11]
    rw [heq, ← q6 a q hq]
    exact (q3 a q hq).comp (tendsto_add_atTop_nat 1)
  have hQ : Tendsto (fun m => (cfPair 1 (fNum a q) m).1.2) atTop (nhds (q1 (a * q) q)) := by
    have heq : (fun m => (cfPair 1 (fNum a q) m).1.2) = fun m => q0 (a * q) q m := by
      ext m; rw [q11]
    rw [heq, ← q6 (a * q) q hq]
    exact q3 (a * q) q hq
  have hden' : q1 (a * q) q ≠ 0 := by rwa [q13]
  have hF : Tendsto (cfConv 1 (fNum a q)) atTop (nhds (q1 a q / q1 (a * q) q)) :=
    hP.div hQ hden'
  have hd : Tendsto (fun m => q7 a q (m + 1)) atTop (nhds 0) :=
    (q18 a q hq).comp (tendsto_add_atTop_nat 1)
  have q46 : Tendsto (fun m => (cfPair 0 (hNum a q) (2 * m + 1)).1.1) atTop
      (nhds (q1 a q)) := by
    have heq : (fun m => (cfPair 0 (hNum a q) (2 * m + 1)).1.1) =
        fun m => (cfPair 1 (fNum a q) m).1.1 := by
      ext m; rw [q12]
    rw [heq]; exact hP
  have q43 : Tendsto (fun m => (cfPair 0 (hNum a q) (2 * m + 2)).1.1) atTop
      (nhds (q1 a q)) := by
    have heq : (fun m => (cfPair 0 (hNum a q) (2 * m + 2)).1.1) =
        fun m => (cfPair 1 (fNum a q) (m + 1)).1.1 +
          q7 a q (m + 1) * (cfPair 1 (fNum a q) m).1.1 := by
      ext m; rw [q17]
    rw [heq]
    have h1 := hP.comp (tendsto_add_atTop_nat 1)
    have h2 := hd.mul hP
    simpa using h1.add h2
  have q45 : Tendsto (fun m => (cfPair 0 (hNum a q) (2 * m + 1)).1.2) atTop
      (nhds (q1 (a * q) q)) := by
    have heq : (fun m => (cfPair 0 (hNum a q) (2 * m + 1)).1.2) =
        fun m => (cfPair 1 (fNum a q) m).1.2 := by
      ext m; rw [q12]
    rw [heq]; exact hQ
  have q42 : Tendsto (fun m => (cfPair 0 (hNum a q) (2 * m + 2)).1.2) atTop
      (nhds (q1 (a * q) q)) := by
    have heq : (fun m => (cfPair 0 (hNum a q) (2 * m + 2)).1.2) =
        fun m => (cfPair 1 (fNum a q) (m + 1)).1.2 +
          q7 a q (m + 1) * (cfPair 1 (fNum a q) m).1.2 := by
      ext m; rw [q17]
    rw [heq]
    have h1 := hQ.comp (tendsto_add_atTop_nat 1)
    have h2 := hd.mul hQ
    simpa using h1.add h2
  have hH : Tendsto (cfConv 0 (hNum a q)) atTop (nhds (q1 a q / q1 (a * q) q)) :=
    (q8 q46 q43).div (q8 q45 q42) hden'
  rw [q13] at hF hH
  exact ⟨hF, hH⟩

end OMA.P_mse_2476338

theorem OMA.solution : type_of% @OMA.S_mse_2476338.main :=
  OMA.P_mse_2476338.main_proof

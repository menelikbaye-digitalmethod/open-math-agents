import OMAStatements.S_aist_transcendence_sum_n_over_lucas_2n

-- Reduction aist-transcendence-sum-n-over-lucas-2n.R1 of Is Σ n/L₂ₙ transcendental?
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_aist_transcendence_sum_n_over_lucas_2n_R1

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma q_pos_lt_one :
    0 < (3 - Real.sqrt 5) / 2 ∧ (3 - Real.sqrt 5) / 2 < 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma lucas_binet (m : ℕ) :
    (OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas m : ℝ) =
      ((1 + Real.sqrt 5) / 2) ^ m + ((1 - Real.sqrt 5) / 2) ^ m := by
  suffices h : ∀ k : ℕ,
      (OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas k : ℝ) =
        ((1 + Real.sqrt 5) / 2) ^ k + ((1 - Real.sqrt 5) / 2) ^ k ∧
      (OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas (k + 1) : ℝ) =
        ((1 + Real.sqrt 5) / 2) ^ (k + 1) + ((1 - Real.sqrt 5) / 2) ^ (k + 1) by
    exact (h m).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp [OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas]
      norm_num
    · simp [OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring]
    simp only [OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas, Nat.cast_add]
    rw [ih.2, ih.1]
    have hφ : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
      nlinarith [sqrt5_sq]
    have hψ : ((1 - Real.sqrt 5) / 2) ^ 2 = (1 - Real.sqrt 5) / 2 + 1 := by
      nlinarith [sqrt5_sq]
    calc
      ((1 + Real.sqrt 5) / 2) ^ (k + 1) + ((1 - Real.sqrt 5) / 2) ^ (k + 1) +
          (((1 + Real.sqrt 5) / 2) ^ k + ((1 - Real.sqrt 5) / 2) ^ k)
          = ((1 + Real.sqrt 5) / 2) ^ k * ((1 + Real.sqrt 5) / 2 + 1) +
            ((1 - Real.sqrt 5) / 2) ^ k * ((1 - Real.sqrt 5) / 2 + 1) := by ring
      _ = ((1 + Real.sqrt 5) / 2) ^ k * ((1 + Real.sqrt 5) / 2) ^ 2 +
            ((1 - Real.sqrt 5) / 2) ^ k * ((1 - Real.sqrt 5) / 2) ^ 2 := by rw [← hφ, ← hψ]
      _ = ((1 + Real.sqrt 5) / 2) ^ (k + 2) + ((1 - Real.sqrt 5) / 2) ^ (k + 2) := by ring

private lemma lucas_two_mul (n : ℕ) :
    (OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas (2 * n) : ℝ) =
      (1 + ((3 - Real.sqrt 5) / 2) ^ (2 * n)) / ((3 - Real.sqrt 5) / 2) ^ n := by
  rw [lucas_binet (2 * n)]
  have hq_pos : 0 < (3 - Real.sqrt 5) / 2 := q_pos_lt_one.1
  have hq_ne : ((3 - Real.sqrt 5) / 2) ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
  have hφ2 : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
    nlinarith [sqrt5_sq]
  have hψ2 : ((1 - Real.sqrt 5) / 2) ^ 2 = (3 - Real.sqrt 5) / 2 := by
    nlinarith [sqrt5_sq]
  have hprod : ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) = 1 := by
    nlinarith [sqrt5_sq]
  have hpow : ((3 + Real.sqrt 5) / 2) ^ n * ((3 - Real.sqrt 5) / 2) ^ n = 1 := by
    rw [← mul_pow, hprod, one_pow]
  rw [pow_mul, pow_mul, hφ2, hψ2]
  rw [eq_div_iff hq_ne]
  calc
    (((3 + Real.sqrt 5) / 2) ^ n + ((3 - Real.sqrt 5) / 2) ^ n) * ((3 - Real.sqrt 5) / 2) ^ n
        = ((3 + Real.sqrt 5) / 2) ^ n * ((3 - Real.sqrt 5) / 2) ^ n +
          ((3 - Real.sqrt 5) / 2) ^ n * ((3 - Real.sqrt 5) / 2) ^ n := by ring
    _ = 1 + ((3 - Real.sqrt 5) / 2) ^ (2 * n) := by
          rw [hpow, ← pow_add, show n + n = 2 * n by omega]

private lemma term_eq_q_beta (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) /
        (OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas (2 * (n + 1)) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * ((3 - Real.sqrt 5) / 2) ^ (n + 1) /
        (1 + ((3 - Real.sqrt 5) / 2) ^ (2 * (n + 1))) := by
  rw [lucas_two_mul (n + 1), div_div_eq_mul_div]

private lemma hasSum_succ_mul_pow (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have h0 : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) * r ^ n) 1).mpr h0
  simpa using hshift

private lemma hasSum_row (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    HasSum
      (fun k : ℕ => (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1)))
      (((n + 1 : ℕ) : ℝ) * q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))) := by
  have hr : ‖-(q ^ (2 * (n + 1)))‖ < 1 := by
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
    exact pow_lt_one₀ hq0.le hq1 (by omega)
  have hgeom : HasSum (fun k : ℕ => (-(q ^ (2 * (n + 1)))) ^ k)
      (1 - -(q ^ (2 * (n + 1))))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr
  have hmul := hgeom.mul_left (((n + 1 : ℕ) : ℝ) * q ^ (n + 1))
  have hval : ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) * (1 - -(q ^ (2 * (n + 1))))⁻¹ =
      ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) := by
    rw [sub_neg_eq_add, div_eq_mul_inv]
  rw [hval] at hmul
  refine hmul.congr_fun fun k => Eq.symm ?_
  calc
    ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) * (-(q ^ (2 * (n + 1)))) ^ k
        = ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) * ((-1 : ℝ) ^ k * (q ^ (2 * (n + 1))) ^ k) := by
            rw [neg_eq_neg_one_mul, mul_pow]
    _ = (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * (q ^ (n + 1) * q ^ (2 * (n + 1) * k)) := by
            rw [← pow_mul]; ring
    _ = (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1)) := by
            rw [← pow_add]
            congr 2
            ring

private lemma hasSum_col (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    HasSum
      (fun n : ℕ => (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1)))
      ((-1 : ℝ) ^ k * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) := by
  have hr0 : 0 ≤ q ^ (2 * k + 1) := pow_nonneg hq0.le _
  have hr1 : q ^ (2 * k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hbase := (hasSum_succ_mul_pow (q ^ (2 * k + 1)) hr0 hr1).mul_left ((-1 : ℝ) ^ k)
  rw [← mul_div_assoc] at hbase
  refine hbase.congr_fun fun n => ?_
  rw [← pow_mul]
  ring

private lemma summable_double (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (Function.uncurry fun n k : ℕ =>
      (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1))) := by
  have hf : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ (n + 1)) :=
    (hasSum_succ_mul_pow q hq0.le hq1).summable
  have hg : Summable (fun k : ℕ => (q ^ 2) ^ k) :=
    summable_geometric_of_lt_one (pow_nonneg hq0.le 2) (pow_lt_one₀ hq0.le hq1 (by norm_num))
  have hprod : Summable (fun p : ℕ × ℕ =>
      (((p.1 + 1 : ℕ) : ℝ) * q ^ (p.1 + 1)) * (q ^ 2) ^ p.2) :=
    Summable.mul_of_nonneg hf hg (fun n => by positivity) (fun k => by positivity)
  refine Summable.of_norm_bounded hprod fun p => ?_
  dsimp only [Function.uncurry]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hq0.le _)]
  rw [mul_assoc, ← pow_mul, ← pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hexp : p.1 + 1 + 2 * p.2 ≤ (2 * p.2 + 1) * (p.1 + 1) := by
    have : 2 * p.2 ≤ 2 * p.2 * (p.1 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    linarith
  exact pow_le_pow_of_le_one hq0.le hq1.le hexp

private lemma q_beta_eq_lambert (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 := by
  have h1 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))) =
      ∑' n : ℕ, ∑' k : ℕ, (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1)) := by
    congr 1
    ext n
    exact (hasSum_row q hq0 hq1 n).tsum_eq.symm
  have h2 : (∑' n : ℕ, ∑' k : ℕ,
        (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1))) =
      ∑' k : ℕ, ∑' n : ℕ,
        (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1)) :=
    (Summable.tsum_comm'
      (f := fun n k : ℕ => (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1)))
      (summable_double q hq0 hq1)
      (fun n => (hasSum_row q hq0 hq1 n).summable)
      (fun k => (hasSum_col q hq0 hq1 k).summable)).symm
  have h3 : (∑' k : ℕ, ∑' n : ℕ,
        (-1 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) * q ^ ((2 * k + 1) * (n + 1))) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 := by
    congr 1
    ext k
    exact (hasSum_col q hq0 hq1 k).tsum_eq
  exact h1.trans (h2.trans h3)

private lemma lucas_sum_eq_lambert :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) /
        (OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas (2 * (n + 1)) : ℝ)) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1) /
        (1 - ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1)) ^ 2 := by
  have hterm :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) /
          (OMA.S_aist_transcendence_sum_n_over_lucas_2n.lucas (2 * (n + 1)) : ℝ)) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((3 - Real.sqrt 5) / 2) ^ (n + 1) /
          (1 + ((3 - Real.sqrt 5) / 2) ^ (2 * (n + 1))) := by
    congr 1
    ext n
    exact term_eq_q_beta n
  rw [hterm]
  exact q_beta_eq_lambert ((3 - Real.sqrt 5) / 2) q_pos_lt_one.1 q_pos_lt_one.2

private lemma isIntegral_sqrt5 : IsIntegral ℚ (Real.sqrt 5) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 5, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C 5 (by norm_num : 2 ≠ 0)
  · simp

private lemma sqrt5_pow_eq_linear (n : ℕ) :
    ∃ a b : ℚ, Real.sqrt 5 ^ n = (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  induction n with
  | zero =>
    exact ⟨1, 0, by simp⟩
  | succ n ih =>
    rcases ih with ⟨a, b, hab⟩
    refine ⟨5 * b, a, ?_⟩
    rw [pow_succ, hab]
    push_cast
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    linear_combination (b : ℝ) * h5

private lemma aeval_sqrt5_eq_linear (p : Polynomial ℚ) :
    ∃ a b : ℚ, Polynomial.aeval (Real.sqrt 5) p = (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    rcases hp with ⟨a1, b1, h1⟩
    rcases hq with ⟨a2, b2, h2⟩
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    rw [map_add, h1, h2]
    push_cast
    ring
  · intro n c
    rcases sqrt5_pow_eq_linear n with ⟨a, b, hab⟩
    refine ⟨c * a, c * b, ?_⟩
    rw [Polynomial.aeval_monomial, hab, eq_ratCast]
    push_cast
    ring

private lemma mem_adjoin_sqrt5_linear {x : ℝ}
    (hx : x ∈ IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)) :
    ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  have hx' : x ∈ Algebra.adjoin ℚ ({Real.sqrt 5} : Set ℝ) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic isIntegral_sqrt5.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  rcases hx' with ⟨p, rfl⟩
  exact aeval_sqrt5_eq_linear p

private lemma transcendental_of_adjoin_sqrt5 (x : ℝ)
    (h1 : ∀ a b : ℚ, x ≠ (a : ℝ) + (b : ℝ) * Real.sqrt 5)
    (h2 : ∀ P : Polynomial (IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)),
      Irreducible P → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) :
    Transcendental ℚ x := by
  intro hxQ
  let K := IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)
  have hxK : IsAlgebraic K x := hxQ.tower_top K
  have hxInt : IsIntegral K x := hxK.isIntegral
  have hIrr : Irreducible (minpoly K x) := minpoly.irreducible hxInt
  have hEval : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hPos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hxInt
  by_cases hdeg : 2 ≤ (minpoly K x).natDegree
  · exact h2 (minpoly K x) hIrr hdeg hEval
  · have hdeg1 : (minpoly K x).natDegree = 1 := by omega
    have hmonic : (minpoly K x).Monic := minpoly.monic hxInt
    have hP : minpoly K x = Polynomial.X + Polynomial.C ((minpoly K x).coeff 0) := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
      have hlc : (minpoly K x).coeff 1 = 1 := by
        have h := hmonic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg1] at h
      simpa [hlc] using hlin
    rw [hP, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hEval
    have hx_eq : x = ((-((minpoly K x).coeff 0) : K) : ℝ) := by
      change x + (((minpoly K x).coeff 0 : K) : ℝ) = 0 at hEval
      simp only [IntermediateField.coe_neg]
      linarith
    have hx_mem : x ∈ K := by
      rw [hx_eq]
      exact (-((minpoly K x).coeff 0)).2
    rcases mem_adjoin_sqrt5_linear hx_mem with ⟨a, b, hab⟩
    exact h1 a b hab

def H1 : Prop :=
  ∀ a b : ℚ,
    (∑' k : ℕ, (-1 : ℝ) ^ k * ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1) /
      (1 - ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1)) ^ 2) ≠
      (a : ℝ) + (b : ℝ) * Real.sqrt 5

def H2 : Prop :=
  ∀ P : Polynomial (IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)),
    Irreducible P → 2 ≤ P.natDegree →
      Polynomial.aeval
        (∑' k : ℕ, (-1 : ℝ) ^ k * ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1) /
          (1 - ((3 - Real.sqrt 5) / 2) ^ (2 * k + 1)) ^ 2) P ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_aist_transcendence_sum_n_over_lucas_2n.main := by
  intro h1 h2
  rw [lucas_sum_eq_lambert]
  exact transcendental_of_adjoin_sqrt5 _ h1 h2

end OMA.R_aist_transcendence_sum_n_over_lucas_2n_R1

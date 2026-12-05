import OMAStatements.S_oeis_a309420

/-! Proof of the Ramanujan Machine continued fraction for 4/(3*Pi-8) (OEIS A309420).
The n-th continuants are A_n = (2n-1)!! * (2n^3+15n^2+25n+9)/3 and
B_n = A_n * (3/2 * S_n - 2) + (n+5)*(n+1)!/2, where S_n = sum_{k<=n} k!/(2k+1)!!.
S_n tends to Pi/2 via S_n = (1/2) * int_{-1}^{1} sum_{k<=n} ((1-u^2)/2)^k du and
int_{-1}^{1} 2/(1+u^2) du = Pi, so B_n/A_n tends to 3*Pi/4 - 2. -/

namespace A309420Aux
open Finset Real intervalIntegral OMA.S_oeis_a309420

noncomputable def c (k : ℕ) : ℝ := ∏ i ∈ range k, ((i : ℝ) + 1) / (2 * i + 3)

lemma c_succ (k : ℕ) : c (k + 1) = c k * (((k : ℝ) + 1) / (2 * k + 3)) := by
  simp only [c, prod_range_succ]

lemma c_pos (k : ℕ) : 0 < c k := by
  unfold c; apply prod_pos; intro i _; positivity

lemma c_int (k : ℕ) : ∫ u in (-1 : ℝ)..1, ((1 - u ^ 2) / 2) ^ k = 2 * c k := by
  have h1 := integral_sin_pow_odd_mul_cos_pow (a := 0) (b := π) k 0
  have h2 := integral_sin_pow_odd (n := k)
  simp only [pow_zero, mul_one, one_mul, cos_zero, cos_pi] at h1
  have h3 : ∏ i ∈ range k, (2 * (i : ℝ) + 2) / (2 * i + 3) = 2 ^ k * c k := by
    unfold c
    have : (2 : ℝ) ^ k = ∏ i ∈ range k, (2 : ℝ) := by simp
    rw [this, ← prod_mul_distrib]
    apply prod_congr rfl; intro i _; field_simp
  have h4 : (fun u : ℝ => ((1 - u ^ 2) / 2) ^ k) = fun u => (1 - u ^ 2) ^ k / 2 ^ k := by
    funext u; rw [div_pow]
  rw [h4, intervalIntegral.integral_div, ← h1, h2, h3]
  field_simp


noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), c k

lemma pi_int : ∫ u in (-1 : ℝ)..1, 2 * (1 + u ^ 2)⁻¹ = π := by
  rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq, arctan_neg, arctan_one]
  ring

lemma pt_bound (n : ℕ) (u : ℝ) (hu : u ∈ Set.uIoc (-1 : ℝ) 1) :
    ‖2 * (1 + u ^ 2)⁻¹ - ∑ k ∈ range (n + 1), ((1 - u ^ 2) / 2) ^ k‖ ≤ (1 / 2) ^ n := by
  have hu' : u ^ 2 ≤ 1 := by
    rw [Set.uIoc_of_le (by norm_num)] at hu
    obtain ⟨h1, h2⟩ := hu
    nlinarith
  set v := (1 - u ^ 2) / 2 with hv
  have v0 : 0 ≤ v := by rw [hv]; linarith
  have v1 : v ≤ 1 / 2 := by rw [hv]; nlinarith
  have hne : v - 1 ≠ 0 := by linarith
  have hne2 : 1 - v ≠ 0 := by linarith
  have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  have e1 : 2 * (1 + u ^ 2)⁻¹ = 1 / (1 - v) := by
    have : 1 - v = (1 + u ^ 2) / 2 := by rw [hv]; ring
    rw [this]; field_simp
  rw [geom_sum_eq (by linarith : v ≠ 1), e1]
  have e2 : 1 / (1 - v) - (v ^ (n + 1) - 1) / (v - 1) = v ^ (n + 1) / (1 - v) := by
    field_simp; ring
  rw [e2, Real.norm_eq_abs, abs_of_nonneg (by apply div_nonneg; positivity; linarith)]
  rw [div_le_iff₀ (by linarith)]
  have : v ^ (n + 1) ≤ (1 / 2) ^ (n + 1) := pow_le_pow_left₀ v0 v1 _
  have h2 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

lemma S_bound (n : ℕ) : |π - 2 * S n| ≤ 2 * (1 / 2) ^ n := by
  have hS : 2 * S n = ∫ u in (-1 : ℝ)..1, ∑ k ∈ range (n + 1), ((1 - u ^ 2) / 2) ^ k := by
    rw [intervalIntegral.integral_finsetSum]
    · unfold S; rw [mul_sum]; apply sum_congr rfl; intro k _; rw [c_int]
    · intro k _; apply Continuous.intervalIntegrable; fun_prop
  rw [hS, ← pi_int, ← intervalIntegral.integral_sub]
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
      (fun u hu => pt_bound n u hu)
    rw [Real.norm_eq_abs] at this
    norm_num at this ⊢
    linarith
  · apply Continuous.intervalIntegrable
    have : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
    fun_prop (disch := exact this _)
  · apply Continuous.intervalIntegrable; fun_prop

lemma S_tendsto : Filter.Tendsto S Filter.atTop (nhds (π / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (g := fun n => (1 / 2 : ℝ) ^ n)
  · intro n
    have := S_bound n
    rw [Real.norm_eq_abs]
    have e : S n - π / 2 = -(π - 2 * S n) / 2 := by ring
    rw [e, abs_div, abs_neg]; norm_num; linarith
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)


noncomputable def d (n : ℕ) : ℝ := ∏ i ∈ range n, (2 * (i : ℝ) + 1)

noncomputable def F (n : ℕ) : ℝ := (2 * (n : ℝ) ^ 3 + 15 * n ^ 2 + 25 * n + 9) / 3

noncomputable def P (n : ℕ) : ℝ := d n * F n

noncomputable def Q (n : ℕ) : ℝ := P n * (3 / 2 * S n - 2) + ((n : ℝ) + 5) * (n + 1).factorial / 2

lemma d_succ (n : ℕ) : d (n + 1) = d n * (2 * n + 1) := by simp only [d, prod_range_succ]

lemma d_pos (n : ℕ) : 0 < d n := by unfold d; apply prod_pos; intro i _; positivity

lemma dc (n : ℕ) : d n * c n * (2 * n + 1) = n.factorial := by
  induction n with
  | zero => simp [d, c]
  | succ n ih =>
    rw [d_succ, c_succ, Nat.factorial_succ]; push_cast
    rw [← ih]; field_simp; ring

lemma S_succ (n : ℕ) : S (n + 1) = S n + c (n + 1) := by
  simp only [S]; rw [sum_range_succ]

lemma P_rec (n : ℕ) :
    P (n + 2) = 3 * ((n : ℝ) + 3) * P (n + 1) - ((n : ℝ) + 2) * (2 * n + 3) * P n := by
  simp only [P, F, d_succ]; push_cast; ring

lemma Q_rec (n : ℕ) :
    Q (n + 2) = 3 * ((n : ℝ) + 3) * Q (n + 1) - ((n : ℝ) + 2) * (2 * n + 3) * Q n := by
  have hP := P_rec n
  simp only [Q]
  rw [hP, S_succ (n + 1), S_succ n, c_succ (n + 1), c_succ n]
  have hdc := dc n
  have e1 : ((n + 2 + 1).factorial : ℝ) = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have e2 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have e3 : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [e1, e2, e3, ← hdc]
  simp only [P, F, d_succ]
  push_cast
  field_simp
  ring


lemma get_s (n : ℕ) : ramanujanCF.s.get? n =
    some ⟨-(((n : ℝ) + 1) * (2 * (n : ℝ) + 1)), 3 * ((n : ℝ) + 2)⟩ := rfl

lemma conts_eq (n : ℕ) : ramanujanCF.conts n = ⟨P n, Q n⟩ ∧
    ramanujanCF.conts (n + 1) = ⟨P (n + 1), Q (n + 1)⟩ := by
  induction n with
  | zero =>
    constructor
    · rw [GenContFract.zeroth_cont_eq_h_one]
      simp [P, Q, d, F, S, c, ramanujanCF]
      all_goals norm_num
    · rw [GenContFract.first_cont_eq (get_s 0)]
      simp [P, Q, d, F, S, c, ramanujanCF, sum_range_succ]
      all_goals norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [GenContFract.conts_recurrence (get_s (n + 1)) ih.1 ih.2, P_rec, Q_rec]
    push_cast
    congr 1 <;> ring

lemma F_pos (n : ℕ) : 0 < F n := by unfold F; positivity

lemma P_pos (n : ℕ) : 0 < P n := mul_pos (d_pos n) (F_pos n)

lemma convs_eq (n : ℕ) : ramanujanCF.convs n = (Q n / P n)⁻¹ := by
  have h := (conts_eq n).1
  simp only [GenContFract.convs, GenContFract.nums, GenContFract.dens, Stream'.map, Stream'.get, h]
  rw [inv_div]

/-- Q n / P n = 3/2 S n - 2 + R n with 0 <= R n <= 3/2 c n. -/
lemma ratio_eq (n : ℕ) : Q n / P n = 3 / 2 * S n - 2 +
    c n * (((n : ℝ) + 5) * (n + 1) * (2 * n + 1) / (2 * F n)) := by
  have hP := P_pos n
  have hF := F_pos n
  have hd := d_pos n
  have hdc := dc n
  have e3 : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  unfold Q
  rw [e3, ← hdc]
  unfold P
  field_simp

lemma c_tendsto : Filter.Tendsto c Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n => S (n + 1) - S n) Filter.atTop (nhds (π / 2 - π / 2)) :=
    ((S_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).sub S_tendsto)
  rw [sub_self] at h1
  have h2 : Filter.Tendsto (fun n => c (n + 1)) Filter.atTop (nhds 0) := by
    refine h1.congr (fun n => ?_)
    simp only [S_succ]; ring
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 h2

lemma R_tendsto : Filter.Tendsto
    (fun n : ℕ => c n * (((n : ℝ) + 5) * (n + 1) * (2 * n + 1) / (2 * F n)))
    Filter.atTop (nhds 0) := by
  have hb : Filter.Tendsto (fun n => 3 / 2 * c n) Filter.atTop (nhds 0) := by
    simpa using c_tendsto.const_mul (3 / 2 : ℝ)
  apply squeeze_zero (fun n => ?_) (fun n => ?_) hb
  · have := c_pos n; have := F_pos n; positivity
  · have hc := c_pos n
    have hF := F_pos n
    have hX : ((n : ℝ) + 5) * (n + 1) * (2 * n + 1) / (2 * F n) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold F
      nlinarith [sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := mul_le_mul_of_nonneg_left hX hc.le
    linarith

end A309420Aux

open OMA.S_oeis_a309420 A309420Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a309420.main := by
  have hlim : Filter.Tendsto (fun n => Q n / P n) Filter.atTop
      (nhds (3 / 2 * (Real.pi / 2) - 2 + 0)) := by
    have := ((S_tendsto.const_mul (3 / 2 : ℝ)).sub_const 2).add R_tendsto
    exact this.congr (fun n => (ratio_eq n).symm)
  have hne : 3 / 2 * (Real.pi / 2) - 2 + 0 ≠ 0 := by
    have := Real.pi_gt_three; linarith
  have h := hlim.inv₀ hne
  have e : (3 / 2 * (Real.pi / 2) - 2 + 0)⁻¹ = 4 / (3 * Real.pi - 8) := by
    have : 3 * Real.pi - 8 ≠ 0 := by have := Real.pi_gt_three; linarith
    rw [show (3 / 2 * (Real.pi / 2) - 2 + 0) = (3 * Real.pi - 8) / 4 by ring, inv_div]
  rw [e] at h
  exact h.congr (fun n => (convs_eq n).symm)

-- The statement statements/oeis-a309420.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).

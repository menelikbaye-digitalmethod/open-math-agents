import OMAStatements.S_mo_339081

namespace OMA.P_mo_339081
open Filter Topology Finset

noncomputable def N (j m : ℕ) : ℝ := (Nat.centralBinom (j + m) : ℝ) * (Nat.choose (j + m) j : ℝ)

noncomputable def W (j m : ℕ) : ℝ := N j m / ((Nat.centralBinom j : ℝ) * 4 ^ m)

theorem cb_ne (j : ℕ) : (Nat.centralBinom j : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.centralBinom_ne_zero j)

theorem N_succ (j m : ℕ) : N j (m + 1) * (m + 1) = N j m * (4 * (j + m) + 2) := by
  have h1 := Nat.succ_mul_centralBinom_succ (j + m)
  have h2 := Nat.choose_mul_succ_eq (j + m) j
  have e : j + m + 1 - j = m + 1 := by omega
  rw [e] at h2
  have h1' : ((j:ℝ) + m + 1) * (Nat.centralBinom (j + m + 1) : ℝ)
      = 2 * (2 * ((j:ℝ) + m) + 1) * (Nat.centralBinom (j + m) : ℝ) := by exact_mod_cast h1
  have h2' : ((Nat.choose (j + m) j : ℝ)) * ((j:ℝ) + m + 1)
      = (Nat.choose (j + m + 1) j : ℝ) * ((m:ℝ) + 1) := by exact_mod_cast h2
  have hne : ((j:ℝ) + m + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  simp only [N, ← add_assoc]
  linear_combination ((Nat.choose (j + m + 1) j : ℝ) * ((m:ℝ) + 1)) * h1'
    - ((4 * ((j:ℝ) + m) + 2) * (Nat.centralBinom (j + m) : ℝ)) * h2'

theorem N_shift (j m : ℕ) : N (j + 1) m * ((j:ℝ) + 1) = (4 * ((j:ℝ) + m) + 2) * N j m := by
  have h1 := Nat.succ_mul_centralBinom_succ (j + m)
  have h2 := Nat.add_one_mul_choose_eq (j + m) j
  have h1' : ((j:ℝ) + m + 1) * (Nat.centralBinom (j + m + 1) : ℝ)
      = 2 * (2 * ((j:ℝ) + m) + 1) * (Nat.centralBinom (j + m) : ℝ) := by exact_mod_cast h1
  have h2' : ((j:ℝ) + m + 1) * ((Nat.choose (j + m) j : ℝ))
      = (Nat.choose (j + m + 1) (j + 1) : ℝ) * ((j:ℝ) + 1) := by exact_mod_cast h2
  have e : j + 1 + m = j + m + 1 := by omega
  have hne : ((j:ℝ) + m + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  simp only [N, e]
  linear_combination ((Nat.centralBinom (j + m + 1) : ℝ) * ((j:ℝ) + m + 1)) * (-h2')
    + (((j:ℝ) + m + 1) * (Nat.choose (j + m) j : ℝ)) * h1'

theorem W_succ (j m : ℕ) : W j (m + 1) * (m + 1) = W j m * ((j:ℝ) + 1 / 2 + m) := by
  unfold W
  rw [div_mul_eq_mul_div, N_succ]
  have := cb_ne j
  field_simp
  ring

theorem W_zero (j : ℕ) : W j 0 = 1 := by
  simp [W, N, Nat.centralBinom_ne_zero]

theorem W_nonneg (j m : ℕ) : 0 ≤ W j m := by
  unfold W N
  positivity

theorem mc_succ (c : ℝ) (m : ℕ) :
    ((m:ℝ) + 1) * Ring.multichoose c (m + 1) = Ring.multichoose c m * (c + m) := by
  have a1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer c (m + 1)
  have a2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer c m
  rw [Polynomial.ascPochhammer_smeval_eq_eval] at a1 a2
  rw [ascPochhammer_succ_eval, ← a2] at a1
  simp only [nsmul_eq_mul, Nat.factorial_succ] at a1
  push_cast at a1
  have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  apply mul_left_cancel₀ hf
  linear_combination a1

theorem W_eq (j m : ℕ) : W j m = Ring.choose ((j:ℝ) + 1 / 2 + m - 1) m := by
  rw [← Ring.multichoose_eq]
  induction m with
  | zero => simp [W_zero]
  | succ m ih =>
    have hne : ((m:ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    rw [W_succ, ih]
    linear_combination -(mc_succ ((j:ℝ) + 1 / 2) m)

theorem hasSum_W (j : ℕ) {v : ℝ} (hv : |v| < 1) :
    HasSum (fun m => W j m * v ^ m) (1 / (1 - v) ^ ((j:ℝ) + 1 / 2)) := by
  have h := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((j:ℝ) + 1 / 2)
  have hv' : v ∈ Metric.eball (0:ℝ) 1 := by
    change edist v 0 < 1
    rw [← ENNReal.ofReal_one, edist_lt_ofReal, Real.dist_eq, sub_zero]
    exact hv
  have h2 := h.hasSum hv'
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul] at h2
  have e : (fun m => W j m * v ^ m)
      = fun n : ℕ => Ring.choose ((j:ℝ) + 1 / 2 + n - 1) n * v ^ n := by
    funext m
    rw [W_eq]
  rw [e]
  exact h2

theorem E_eq (j : ℕ) {u : ℝ} (hu : 0 < u) :
    1 / u ^ ((j:ℝ) + 1 / 2) = (u ^ (1 / 2 : ℝ))⁻¹ * (u⁻¹) ^ j := by
  have h1 : u ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  rw [Real.rpow_add hu, Real.rpow_natCast, inv_pow]
  field_simp

theorem hasSum_W' (j : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    HasSum (fun m => W j m * v ^ m) (((1 - v) ^ (1 / 2 : ℝ))⁻¹ * ((1 - v)⁻¹) ^ j) := by
  rw [← E_eq j (by linarith)]
  exact hasSum_W j (by rw [abs_lt]; constructor <;> linarith)

theorem W_shift (j m : ℕ) : ((m:ℝ) + 1) * W j (m + 1) = ((j:ℝ) + 1 / 2) * W (j + 1) m := by
  have hN := N_shift j m
  have h1 := Nat.succ_mul_centralBinom_succ j
  have hc : ((j:ℝ) + 1) * (Nat.centralBinom (j + 1) : ℝ)
      = (4 * (j:ℝ) + 2) * (Nat.centralBinom j : ℝ) := by
    have : ((j:ℝ) + 1) * (Nat.centralBinom (j + 1) : ℝ)
      = 2 * (2 * (j:ℝ) + 1) * (Nat.centralBinom j : ℝ) := by exact_mod_cast h1
    linarith
  have hj : ((j:ℝ) + 1) ≠ 0 := by positivity
  have hj2 : (4 * (j:ℝ) + 2) ≠ 0 := by positivity
  have e1 : N (j + 1) m = (4 * ((j:ℝ) + m) + 2) * N j m / ((j:ℝ) + 1) := by
    field_simp
    linarith
  have e2 : (Nat.centralBinom (j + 1) : ℝ)
      = (4 * (j:ℝ) + 2) * (Nat.centralBinom j : ℝ) / ((j:ℝ) + 1) := by
    field_simp
    linarith
  have h3 : ((m:ℝ) + 1) * W j (m + 1) = W j m * ((j:ℝ) + 1 / 2 + m) := by
    linarith [W_succ j m]
  rw [h3]
  unfold W
  rw [e1, e2]
  have := cb_ne j
  field_simp
  ring

theorem hasSum_mW (j : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    HasSum (fun m : ℕ => (m:ℝ) * W j m * v ^ m)
      (((j:ℝ) + 1 / 2) * v * (((1 - v) ^ (1 / 2 : ℝ))⁻¹ * ((1 - v)⁻¹) ^ (j + 1))) := by
  have h := (hasSum_W' (j + 1) hv0 hv1).mul_left (((j:ℝ) + 1 / 2) * v)
  have h2 : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * W j (m + 1) * v ^ (m + 1))
      (((j:ℝ) + 1 / 2) * v * (((1 - v) ^ (1 / 2 : ℝ))⁻¹ * ((1 - v)⁻¹) ^ (j + 1))) := by
    have e : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * W j (m + 1) * v ^ (m + 1))
        = fun i : ℕ => ((j:ℝ) + 1 / 2) * v * (W (j + 1) i * v ^ i) := by
      funext m
      push_cast
      rw [pow_succ]
      linear_combination (v ^ m * v) * W_shift j m
    rw [e]
    exact h
  have h3 := (hasSum_nat_add_iff (f := fun m : ℕ => (m:ℝ) * W j m * v ^ m) 1).1 h2
  simpa using h3

theorem binv_key (r : ℝ) (k i : ℕ) :
    ∑ j ∈ range (k + 1),
      (-r) ^ (k - j) * (Nat.choose k j : ℝ) * (r ^ (j - i) * (Nat.choose j i : ℝ))
      = if i = k then 1 else 0 := by
  have h := congrArg (fun P : Polynomial ℝ => P.coeff i)
    (add_pow (Polynomial.X + Polynomial.C r) (Polynomial.C (-r)) k)
  simp only [Polynomial.finsetSum_coeff] at h
  have e : (Polynomial.X + Polynomial.C r + Polynomial.C (-r) : Polynomial ℝ) = Polynomial.X := by
    simp
  rw [e, Polynomial.coeff_X_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  have e2 : ((Polynomial.X + Polynomial.C r) ^ j * Polynomial.C (-r) ^ (k - j) *
      ((k.choose j : ℕ) : Polynomial ℝ))
      = (Polynomial.X + Polynomial.C r) ^ j *
        Polynomial.C ((-r) ^ (k - j) * ((k.choose j : ℕ) : ℝ)) := by
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast, mul_assoc]
  rw [e2, Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow]
  ring

theorem binv (t : ℕ → ℝ) (r : ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), (-r) ^ (k - j) * (Nat.choose k j : ℝ) *
      (∑ i ∈ range (j + 1), r ^ (j - i) * (Nat.choose j i : ℝ) * t i) = t k := by
  have h1 : ∀ j ∈ range (k + 1), (-r) ^ (k - j) * (Nat.choose k j : ℝ) *
      (∑ i ∈ range (j + 1), r ^ (j - i) * (Nat.choose j i : ℝ) * t i)
      = ∑ i ∈ range (k + 1), t i * ((-r) ^ (k - j) * (Nat.choose k j : ℝ) *
        (r ^ (j - i) * (Nat.choose j i : ℝ))) := by
    intro j hj
    have hjk : j + 1 ≤ k + 1 := by
      have := mem_range.1 hj
      omega
    rw [← Finset.sum_subset (range_subset_range.2 hjk), mul_sum]
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · intro i _ hi
      have : j < i := by
        simp only [mem_range, not_lt] at hi
        omega
      simp [Nat.choose_eq_zero_of_lt this]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  simp_rw [← mul_sum, binv_key]
  simp


theorem inner_sum (j : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (x c1 c2 : ℝ) :
    HasSum (fun m : ℕ => x * (W j m * v ^ m) * (c1 * ((j:ℝ) + m) + c2))
      (x * ((1 - v) ^ (1 / 2 : ℝ))⁻¹ * ((1 - v)⁻¹) ^ j *
        ((c1 * j + c2) + c1 * ((j:ℝ) + 1 / 2) * v * (1 - v)⁻¹)) := by
  have h := ((hasSum_W' j hv0 hv1).mul_left (x * (c1 * j + c2))).add
    ((hasSum_mW j hv0 hv1).mul_left (x * c1))
  have e : (fun m : ℕ => x * (W j m * v ^ m) * (c1 * ((j:ℝ) + m) + c2))
      = fun m : ℕ => x * (c1 * j + c2) * (W j m * v ^ m) + x * c1 * ((m:ℝ) * W j m * v ^ m) := by
    funext m
    ring
  have e3 : x * ((1 - v) ^ (1 / 2 : ℝ))⁻¹ * ((1 - v)⁻¹) ^ j *
        ((c1 * j + c2) + c1 * ((j:ℝ) + 1 / 2) * v * (1 - v)⁻¹)
      = x * (c1 * ↑j + c2) * (((1 - v) ^ (1 / 2 : ℝ))⁻¹ * (1 - v)⁻¹ ^ j) +
        x * c1 * ((↑j + 1 / 2) * v * (((1 - v) ^ (1 / 2 : ℝ))⁻¹ * (1 - v)⁻¹ ^ (j + 1))) := by
    rw [pow_succ]
    ring
  rw [e, e3]
  exact h

theorem summ_poly (a : ℕ → ℝ) (M : ℝ) (hM : ∀ j, |a j| ≤ M) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY1 : Y < 1) (c1 c2 : ℝ) :
    Summable (fun j : ℕ => (c1 * j + c2) * a j * Y ^ j) := by
  have hn : ‖Y‖ < 1 := by
    rw [Real.norm_of_nonneg hY0]
    exact hY1
  have hg : Summable (fun j : ℕ => |c1| * M * ((j:ℝ) ^ 1 * Y ^ j) + |c2| * M * Y ^ j) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left _).add
      ((summable_geometric_of_lt_one hY0 hY1).mul_left _)
  refine Summable.of_norm_bounded hg (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hY0 j)]
  have e1 : |c1 * (j:ℝ) + c2| ≤ |c1| * j + |c2| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ (j:ℝ))]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h2 := mul_le_mul e1 (hM j) (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hY0 j)
  calc _ ≤ (|c1| * j + |c2|) * M * Y ^ j := h3
    _ = _ := by ring

theorem summ_f (a : ℕ → ℝ) (M : ℝ) (hM : ∀ j, |a j| ≤ M) {lz v : ℝ} (hlz : 0 ≤ lz)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hY1 : lz * (1 - v)⁻¹ < 1) (A B' : ℝ) :
    Summable (fun p : ℕ × ℕ => a p.1 * lz ^ p.1 * (W p.1 p.2 * v ^ p.2) *
      (A * ((p.1:ℝ) + p.2) + B')) := by
  have hu : 0 < 1 - v := by linarith
  have hY0 : 0 ≤ lz * (1 - v)⁻¹ := mul_nonneg hlz (inv_nonneg.2 hu.le)
  have hn : ‖lz * (1 - v)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg hY0]
    exact hY1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hg0 : (0 : ℕ × ℕ → ℝ) ≤ fun p : ℕ × ℕ => M * lz ^ p.1 * (W p.1 p.2 * v ^ p.2) *
      (|A| * ((p.1:ℝ) + p.2) + |B'|) := by
    intro p
    exact mul_nonneg (mul_nonneg (mul_nonneg hM0 (pow_nonneg hlz _))
      (mul_nonneg (W_nonneg _ _) (pow_nonneg hv0 _))) (by positivity)
  have hg : Summable (fun p : ℕ × ℕ => M * lz ^ p.1 * (W p.1 p.2 * v ^ p.2) *
      (|A| * ((p.1:ℝ) + p.2) + |B'|)) := by
    rw [summable_prod_of_nonneg hg0]
    refine ⟨fun j => (inner_sum j hv0 hv1 (M * lz ^ j) |A| |B'|).summable, ?_⟩
    have e : (fun j : ℕ => ∑' m : ℕ, M * lz ^ j * (W j m * v ^ m) * (|A| * ((j:ℝ) + m) + |B'|))
        = fun j : ℕ => M * ((1 - v) ^ (1 / 2 : ℝ))⁻¹ * (|B'| + |A| * (1 / 2) * v * (1 - v)⁻¹)
            * (lz * (1 - v)⁻¹) ^ j
          + M * ((1 - v) ^ (1 / 2 : ℝ))⁻¹ * (|A| + |A| * v * (1 - v)⁻¹)
            * ((j:ℝ) ^ 1 * (lz * (1 - v)⁻¹) ^ j) := by
      funext j
      rw [(inner_sum j hv0 hv1 (M * lz ^ j) |A| |B'|).tsum_eq]
      simp only [mul_pow]
      ring
    change Summable (fun j : ℕ => ∑' m : ℕ, M * lz ^ j * (W j m * v ^ m) *
      (|A| * ((j:ℝ) + m) + |B'|))
    rw [e]
    exact ((summable_geometric_of_lt_one hY0 hY1).mul_left _).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left _)
  refine Summable.of_norm_bounded hg (fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlz _),
    abs_of_nonneg (mul_nonneg (W_nonneg _ _) (pow_nonneg hv0 _))]
  have e1 : |A * ((p.1:ℝ) + p.2) + B'| ≤ |A| * ((p.1:ℝ) + p.2) + |B'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (p.1:ℝ) + p.2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM _)
    (pow_nonneg hlz _)) (mul_nonneg (W_nonneg _ _) (pow_nonneg hv0 _))) e1 (abs_nonneg _)
    (mul_nonneg (mul_nonneg hM0 (pow_nonneg hlz _))
      (mul_nonneg (W_nonneg _ _) (pow_nonneg hv0 _)))

theorem rearr (f : ℕ × ℕ → ℝ) (hf : Summable f) :
    ∑' k : ℕ, ∑ p ∈ antidiagonal k, f p = ∑' j : ℕ, ∑' m : ℕ, f (j, m) := by
  rw [← hf.tsum_prod]
  conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hf).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)).symm

theorem key_id (a : ℕ → ℝ) (M : ℝ) (hM : ∀ j, |a j| ≤ M) {lz v : ℝ} (hlz : 0 ≤ lz)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hY1 : lz * (1 - v)⁻¹ < 1) (A B' : ℝ) :
    ∑' k : ℕ, ∑ p ∈ antidiagonal k, a p.1 * lz ^ p.1 * (W p.1 p.2 * v ^ p.2) *
      (A * ((p.1:ℝ) + p.2) + B')
    = ∑' j : ℕ, a j * lz ^ j * ((1 - v) ^ (1 / 2 : ℝ))⁻¹ * ((1 - v)⁻¹) ^ j *
        ((A * j + B') + A * ((j:ℝ) + 1 / 2) * v * (1 - v)⁻¹) := by
  rw [rearr _ (summ_f a M hM hlz hv0 hv1 hY1 A B')]
  exact tsum_congr (fun j => (inner_sum j hv0 hv1 (a j * lz ^ j) A B').tsum_eq)

theorem abel_diff (a : ℕ → ℝ) (M : ℝ) (hM : ∀ j, |a j| ≤ M) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    ∑' n : ℕ, (a n - if n = 0 then 0 else a (n - 1)) * x ^ n
      = (1 - x) * ∑' n : ℕ, a n * x ^ n := by
  have hs : Summable (fun n : ℕ => a n * x ^ n) := by
    simpa using summ_poly a M hM hx0 hx1 0 1
  have hs2 : Summable (fun n : ℕ => (if n = 0 then 0 else a (n - 1)) * x ^ n) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine (hs.mul_left x).congr (fun n => ?_)
    rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, pow_succ]
    ring
  have e : (fun n : ℕ => (a n - if n = 0 then 0 else a (n - 1)) * x ^ n)
      = fun n => a n * x ^ n - (if n = 0 then 0 else a (n - 1)) * x ^ n := by
    funext n
    ring
  rw [e, hs.tsum_sub hs2, hs2.tsum_eq_zero_add]
  have e2 : (fun b : ℕ => (if b + 1 = 0 then 0 else a (b + 1 - 1)) * x ^ (b + 1))
      = fun b => x * (a b * x ^ b) := by
    funext b
    rw [if_neg (Nat.succ_ne_zero b), Nat.add_sub_cancel, pow_succ]
    ring
  rw [e2, tsum_mul_left, if_pos rfl]
  ring

theorem a_tendsto (a : ℕ → ℝ) (A B L1 : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hL1 : Tendsto (fun n : ℕ => ∑ j ∈ range n, (A * j + B) * a j) atTop (𝓝 L1)) :
    Tendsto a atTop (𝓝 0) := by
  have hd : Tendsto (fun j : ℕ => (A * j + B) * a j) atTop (𝓝 0) := by
    have h := (hL1.comp (tendsto_add_atTop_nat 1)).sub hL1
    simp only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self] at h
    exact h
  obtain ⟨c, hc, hev⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c ≤ |A * j + B| := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := by
        rcases hAB with h | h
        · exact absurd hA h
        · exact h
      exact ⟨|B|, abs_pos.2 hB, Filter.Eventually.of_forall (fun j => by simp [hA])⟩
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [eventually_ge_atTop (⌈(|B| + 1) / |A|⌉₊)] with j hj
      have h1 : (|B| + 1) / |A| ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
      rw [div_le_iff₀ (abs_pos.2 hA)] at h1
      have h2 : |A * (j:ℝ)| ≤ |A * j + B| + |B| := by
        have := abs_sub (A * (j:ℝ) + B) B
        simpa using this
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ (j:ℝ))] at h2
      linarith
  refine squeeze_zero_norm' (a := fun j : ℕ => c⁻¹ * |(A * j + B) * a j|) ?_ ?_
  · filter_upwards [hev] with j hj
    rw [Real.norm_eq_abs, abs_mul, le_inv_mul_iff₀ hc]
    exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
  · have := (hd.abs).const_mul c⁻¹
    simpa using this

theorem alg (P s u z lam A B' jr : ℝ) (hu : u = 1 - (1 - lam) * z) (hune : u ≠ 0) :
    P * s * ((A * jr + B') + A * (jr + 1 / 2) * ((1 - lam) * z) * u⁻¹)
      = s * u⁻¹ * ((A * jr + (B' * lam + A * (1 - lam) / 2)) * P)
        + s * u⁻¹ * ((1 - lam) * (B' - A / 2)) * u * ((1 - lam * z * u⁻¹) * P) := by
  subst hu
  field_simp
  ring

noncomputable def Rf (a : ℕ → ℝ) (lam A B B' z : ℝ) : ℝ :=
  ((1 - (1 - lam) * z) ^ (1 / 2 : ℝ))⁻¹ * (1 - (1 - lam) * z)⁻¹ *
    ((∑' j : ℕ, (A * j + B) * a j * (lam * z * (1 - (1 - lam) * z)⁻¹) ^ j) +
      (1 - lam) * (B' - A / 2) * (1 - (1 - lam) * z) *
        ∑' j : ℕ, (a j - if j = 0 then 0 else a (j - 1)) * (lam * z * (1 - (1 - lam) * z)⁻¹) ^ j)

theorem core (a : ℕ → ℝ) (lam A B B' L1 L2 : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hB : B = B' * lam + A * (1 - lam) / 2) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hL1 : Tendsto (fun n : ℕ => ∑ j ∈ range n, (A * j + B) * a j) atTop (𝓝 L1))
    (hL2 : Tendsto (fun n : ℕ => ∑ k ∈ range n, (A * k + B') *
      ∑ j ∈ range (k + 1), a j * lam ^ j * (1 - lam) ^ (k - j) * W j (k - j)) atTop (𝓝 L2)) :
    L2 * (lam * lam ^ (1 / 2 : ℝ)) = L1 := by
  have ha0 := a_tendsto a A B L1 hAB hL1
  obtain ⟨M, hM'⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto a ha0)
  have hM : ∀ j, |a j| ≤ M := fun j => hM' (a j) (Set.mem_range_self j)
  have hps : ∀ n : ℕ, ∑ j ∈ range (n + 1), (a j - if j = 0 then 0 else a (j - 1)) = a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp
  have hdl : Tendsto (fun n : ℕ => ∑ j ∈ range n, (a j - if j = 0 then 0 else a (j - 1)))
      atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp only [hps]
    exact ha0
  have hAb0 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hdl
  have hA1 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL1
  have hA2 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL2
  have hut : Tendsto (fun z : ℝ => 1 - (1 - lam) * z) (𝓝[<] 1) (𝓝 lam) :=
    ((by fun_prop : Continuous fun z : ℝ => 1 - (1 - lam) * z).tendsto' 1 lam
      (by ring)).mono_left nhdsWithin_le_nhds
  have hYt : Tendsto (fun z : ℝ => lam * z * (1 - (1 - lam) * z)⁻¹) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hzt : Tendsto (fun z : ℝ => lam * z) (𝓝[<] 1) (𝓝 lam) :=
        ((by fun_prop : Continuous fun z : ℝ => lam * z).tendsto' 1 lam
          (by ring)).mono_left nhdsWithin_le_nhds
      have := hzt.mul (hut.inv₀ h0.ne')
      rwa [mul_inv_cancel₀ h0.ne'] at this
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz1 : z < 1 := hz
      have hu : 0 < 1 - (1 - lam) * z := by nlinarith
      show lam * z * (1 - (1 - lam) * z)⁻¹ < 1
      rw [← div_eq_mul_inv, div_lt_one hu]
      nlinarith
  have hR : Tendsto (fun z : ℝ => Rf a lam A B B' z) (𝓝[<] 1)
      (𝓝 ((lam ^ (1 / 2 : ℝ))⁻¹ * lam⁻¹ * (L1 + (1 - lam) * (B' - A / 2) * lam * 0))) := by
    simp only [Rf]
    refine Tendsto.mul (Tendsto.mul ((hut.rpow_const (Or.inl h0.ne')).inv₀
      (Real.rpow_pos_of_pos h0 _).ne') (hut.inv₀ h0.ne')) ?_
    exact (hA1.comp hYt).add ((hut.const_mul _).mul (hAb0.comp hYt))
  have hEq : (fun z : ℝ => ∑' k : ℕ, (A * k + B') *
      (∑ j ∈ range (k + 1), a j * lam ^ j * (1 - lam) ^ (k - j) * W j (k - j)) * z ^ k)
      =ᶠ[𝓝[<] 1] fun z : ℝ => Rf a lam A B B' z := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with z hz
    obtain ⟨hz0, hz1⟩ := hz
    have hv0 : 0 ≤ (1 - lam) * z := mul_nonneg (by linarith) hz0.le
    have hv1 : (1 - lam) * z < 1 := by nlinarith
    have hu : 0 < 1 - (1 - lam) * z := by linarith
    have hlz : 0 ≤ lam * z := mul_nonneg h0.le hz0.le
    have hY0 : 0 ≤ lam * z * (1 - (1 - lam) * z)⁻¹ := mul_nonneg hlz (inv_nonneg.2 hu.le)
    have hY1 : lam * z * (1 - (1 - lam) * z)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hu]
      nlinarith
    have step1 : ∀ k : ℕ, (A * k + B') *
        (∑ j ∈ range (k + 1), a j * lam ^ j * (1 - lam) ^ (k - j) * W j (k - j)) * z ^ k
        = ∑ p ∈ antidiagonal k, a p.1 * (lam * z) ^ p.1 * (W p.1 p.2 * ((1 - lam) * z) ^ p.2) *
          (A * ((p.1:ℝ) + p.2) + B') := by
      intro k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j m => a j * (lam * z) ^ j *
        (W j m * ((1 - lam) * z) ^ m) * (A * ((j:ℝ) + m) + B')) k, mul_sum, sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have e1 : (j:ℝ) + ((k - j : ℕ) : ℝ) = k := by
        rw [Nat.cast_sub hjk]
        ring
      have e2 : z ^ k = z ^ j * z ^ (k - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e1, e2, mul_pow, mul_pow]
      ring
    have hs1 := summ_poly a M hM hY0 hY1 A B
    have hs2 : Summable (fun j : ℕ => a j * (lam * z * (1 - (1 - lam) * z)⁻¹) ^ j) := by
      simpa using summ_poly a M hM hY0 hY1 0 1
    calc ∑' k : ℕ, (A * k + B') *
          (∑ j ∈ range (k + 1), a j * lam ^ j * (1 - lam) ^ (k - j) * W j (k - j)) * z ^ k
        = ∑' j : ℕ, a j * (lam * z) ^ j * ((1 - (1 - lam) * z) ^ (1 / 2 : ℝ))⁻¹ *
            ((1 - (1 - lam) * z)⁻¹) ^ j *
            ((A * j + B') + A * ((j:ℝ) + 1 / 2) * ((1 - lam) * z) * (1 - (1 - lam) * z)⁻¹) := by
          rw [tsum_congr step1]
          exact key_id a M hM hlz hv0 hv1 hY1 A B'
      _ = ∑' j : ℕ, (((1 - (1 - lam) * z) ^ (1 / 2 : ℝ))⁻¹ * (1 - (1 - lam) * z)⁻¹ *
            ((A * j + B) * a j * (lam * z * (1 - (1 - lam) * z)⁻¹) ^ j)
          + ((1 - (1 - lam) * z) ^ (1 / 2 : ℝ))⁻¹ * (1 - (1 - lam) * z)⁻¹ *
              ((1 - lam) * (B' - A / 2)) * (1 - (1 - lam) * z) *
              ((1 - lam * z * (1 - (1 - lam) * z)⁻¹) *
                (a j * (lam * z * (1 - (1 - lam) * z)⁻¹) ^ j))) := by
          refine tsum_congr (fun j => ?_)
          rw [hB]
          linear_combination alg (a j * (lam * z * (1 - (1 - lam) * z)⁻¹) ^ j)
            (((1 - (1 - lam) * z) ^ (1 / 2 : ℝ))⁻¹) (1 - (1 - lam) * z) z lam A B' (j:ℝ) rfl hu.ne'
      _ = Rf a lam A B B' z := by
          rw [Summable.tsum_add (hs1.mul_left _) ((hs2.mul_left _).mul_left _), tsum_mul_left,
            tsum_mul_left, tsum_mul_left, ← abel_diff a M hM hY0 hY1]
          simp only [Rf]
          ring
  have hfin := tendsto_nhds_unique (hA2.congr' hEq) hR
  have hne : lam ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h0 _).ne'
  rw [hfin]
  field_simp
  ring

theorem W_rel (j k : ℕ) (hjk : j ≤ k) :
    W j (k - j) = (Nat.centralBinom k : ℝ) * (Nat.choose k j : ℝ)
      / ((Nat.centralBinom j : ℝ) * 4 ^ (k - j)) := by
  unfold W N
  rw [Nat.add_sub_cancel' hjk]

theorem lam_pos {C r : ℝ} (hC : 0 < C * (C + 4 * r)) : 0 < C / (C + 4 * r) := by
  have hC4 : C + 4 * r ≠ 0 := by
    intro h
    rw [h] at hC
    simp at hC
  have e : C / (C + 4 * r) = C * (C + 4 * r) / (C + 4 * r) ^ 2 := by
    field_simp
  rw [e]
  exact div_pos hC (by positivity)

theorem Tle (t : ℕ → ℝ) (A B C r L1 L2 : ℝ) (hC : 0 < C * (C + 4 * r))
    (hlam : C / (C + 4 * r) ≤ 1)
    (hL1 : Tendsto (fun n : ℕ => ∑ k ∈ range n,
      (Nat.centralBinom k : ℝ) * t k * (A * k + B) / C ^ k) atTop (𝓝 L1))
    (hL2 : Tendsto (fun n : ℕ => ∑ k ∈ range n,
      ((Nat.centralBinom k : ℝ) * ∑ j ∈ range (k + 1), r ^ (k - j) * (Nat.choose k j : ℝ) * t j)
        * (A * k + B - (2 * A - 4 * B) / C * r) / (C + 4 * r) ^ k) atTop (𝓝 L2)) :
    L2 * (C / (C + 4 * r) * (C / (C + 4 * r)) ^ (1 / 2 : ℝ)) = L1 := by
  have hC0 : C ≠ 0 := by
    intro h
    rw [h] at hC
    simp at hC
  have hC4 : C + 4 * r ≠ 0 := by
    intro h
    rw [h] at hC
    simp at hC
  have hl := lam_pos hC
  by_cases hAB : A = 0 ∧ B = 0
  · obtain ⟨hA, hB⟩ := hAB
    subst hA
    subst hB
    have e1 : (fun n : ℕ => ∑ k ∈ range n,
        (Nat.centralBinom k : ℝ) * t k * (0 * (k:ℝ) + 0) / C ^ k) = fun _ => 0 := by
      funext n
      simp
    have e2 : (fun n : ℕ => ∑ k ∈ range n,
        ((Nat.centralBinom k : ℝ) * ∑ j ∈ range (k + 1), r ^ (k - j) * (Nat.choose k j : ℝ) * t j)
          * (0 * (k:ℝ) + 0 - (2 * 0 - 4 * 0) / C * r) / (C + 4 * r) ^ k) = fun _ => 0 := by
      funext n
      simp
    rw [e1] at hL1
    rw [e2] at hL2
    rw [tendsto_nhds_unique hL1 tendsto_const_nhds, tendsto_nhds_unique hL2 tendsto_const_nhds]
    simp
  · refine core (fun j => (Nat.centralBinom j : ℝ) * t j / C ^ j) (C / (C + 4 * r)) A B
      (B - (2 * A - 4 * B) / C * r) L1 L2 hl hlam ?_ (not_and_or.1 hAB) ?_ ?_
    · field_simp
      ring
    · refine hL1.congr (fun n => Finset.sum_congr rfl (fun k _ => ?_))
      ring
    · refine hL2.congr (fun n => Finset.sum_congr rfl (fun k _ => ?_))
      have hterm : ∀ j ∈ range (k + 1), (Nat.centralBinom j : ℝ) * t j / C ^ j *
          (C / (C + 4 * r)) ^ j * (1 - C / (C + 4 * r)) ^ (k - j) * W j (k - j)
          = (Nat.centralBinom k : ℝ) * (r ^ (k - j) * (Nat.choose k j : ℝ) * t j)
            / (C + 4 * r) ^ k := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have e : 1 - C / (C + 4 * r) = 4 * r / (C + 4 * r) := by
          field_simp
          ring
        have hk : (C + 4 * r) ^ k = (C + 4 * r) ^ j * (C + 4 * r) ^ (k - j) := by
          rw [← pow_add]
          congr 1
          omega
        have hcb := cb_ne j
        rw [W_rel j k hjk, e, div_pow, div_pow, mul_pow, hk]
        field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
      ring

theorem T (t : ℕ → ℝ) (A B C r L1 L2 : ℝ) (hC : 0 < C * (C + 4 * r))
    (hL1 : Tendsto (fun n : ℕ => ∑ k ∈ range n,
      (Nat.centralBinom k : ℝ) * t k * (A * k + B) / C ^ k) atTop (𝓝 L1))
    (hL2 : Tendsto (fun n : ℕ => ∑ k ∈ range n,
      ((Nat.centralBinom k : ℝ) * ∑ j ∈ range (k + 1), r ^ (k - j) * (Nat.choose k j : ℝ) * t j)
        * (A * k + B - (2 * A - 4 * B) / C * r) / (C + 4 * r) ^ k) atTop (𝓝 L2)) :
    L2 * (C / (C + 4 * r) * (C / (C + 4 * r)) ^ (1 / 2 : ℝ)) = L1 := by
  by_cases hlam : C / (C + 4 * r) ≤ 1
  · exact Tle t A B C r L1 L2 hC hlam hL1 hL2
  · have hC0 : C ≠ 0 := by
      intro h
      rw [h] at hC
      simp at hC
    have hC4 : C + 4 * r ≠ 0 := by
      intro h
      rw [h] at hC
      simp at hC
    have hl := lam_pos hC
    have hCr : C + 4 * r + 4 * (-r) = C := by ring
    have hinv : (C + 4 * r) / C = (C / (C + 4 * r))⁻¹ := (inv_div _ _).symm
    have hC' : 0 < (C + 4 * r) * (C + 4 * r + 4 * (-r)) := by
      rw [hCr]
      linarith [mul_comm C (C + 4 * r)]
    have hlam' : (C + 4 * r) / (C + 4 * r + 4 * (-r)) ≤ 1 := by
      rw [hCr, hinv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hlam))
    have hBB : ∀ k : ℕ, A * (k:ℝ) + (B - (2 * A - 4 * B) / C * r)
        - (2 * A - 4 * (B - (2 * A - 4 * B) / C * r)) / (C + 4 * r) * (-r) = A * k + B := by
      intro k
      field_simp
      ring
    have h := Tle (fun j => ∑ i ∈ range (j + 1), r ^ (j - i) * (Nat.choose j i : ℝ) * t i) A
      (B - (2 * A - 4 * B) / C * r) (C + 4 * r) (-r) L2 L1 hC' hlam'
      (hL2.congr (fun n => Finset.sum_congr rfl (fun k _ => by rw [add_sub_assoc]))) (by
        refine hL1.congr (fun n => Finset.sum_congr rfl (fun k _ => ?_))
        rw [binv t r k, hCr, hBB k])
    rw [hCr, hinv, Real.inv_rpow hl.le] at h
    rw [← h]
    have hne : (C / (C + 4 * r)) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
    have hne2 : C / (C + 4 * r) ≠ 0 := hl.ne'
    field_simp

noncomputable def tt (p : ℤ) (j : ℕ) : ℝ :=
  ((Nat.choose (2 * j) j : ℕ) : ℝ) ^ (1 - p) *
    ∑ m ∈ Finset.range (j + 1), ((Nat.choose j m : ℕ) : ℝ) ^ (2 + p)

theorem s1_eq (p : ℤ) (k : ℕ) :
    OMA.S_mo_339081.s1 p k = (Nat.centralBinom k : ℝ) * tt p k := by
  have hne : ((Nat.choose (2 * k) k : ℕ) : ℝ) ≠ 0 := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact cb_ne k
  unfold OMA.S_mo_339081.s1 tt
  rw [show (2:ℤ) - p = 1 + (1 - p) by ring, zpow_add₀ hne, zpow_one,
    Nat.centralBinom_eq_two_mul_choose]
  ring

theorem s2_eq (p : ℤ) (r : ℝ) (k : ℕ) :
    OMA.S_mo_339081.s2 p r k = (Nat.centralBinom k : ℝ) *
      ∑ j ∈ range (k + 1), r ^ (k - j) * (Nat.choose k j : ℝ) * tt p j := by
  unfold OMA.S_mo_339081.s2 tt
  rw [Nat.centralBinom_eq_two_mul_choose]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem real_main (p : ℤ) (A B C r L1 L2 : ℝ) (hC : 0 < C * (C + 4 * r))
    (hL1 : Tendsto (fun n : ℕ => ∑ k ∈ range n,
      OMA.S_mo_339081.s1 p k * (A * k + B) / C ^ k) atTop (𝓝 L1))
    (hL2 : Tendsto (fun n : ℕ => ∑ k ∈ range n,
      OMA.S_mo_339081.s2 p r k * (A * k + B - (2 * A - 4 * B) / C * r) / (C + 4 * r) ^ k)
      atTop (𝓝 L2)) :
    L2 * (C / (C + 4 * r) * (C / (C + 4 * r)) ^ (1 / 2 : ℝ)) = L1 := by
  simp only [s1_eq, s2_eq] at hL1 hL2
  exact T (tt p) A B C r L1 L2 hC hL1 hL2

theorem cpow_split {C r : ℝ} (hC : 0 < C * (C + 4 * r)) :
    (C : ℂ) ^ (3 / 2 : ℂ) = ((C / (C + 4 * r) * (C / (C + 4 * r)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((C + 4 * r : ℝ) : ℂ) ^ (3 / 2 : ℂ) := by
  have hC4 : C + 4 * r ≠ 0 := by
    intro h
    rw [h] at hC
    simp at hC
  have hl := lam_pos hC
  have hw : ((C + 4 * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC4
  have hlc : ((C / (C + 4 * r) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hCw : (C : ℂ) = ((C / (C + 4 * r) : ℝ) : ℂ) * ((C + 4 * r : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have hre : C / (C + 4 * r) * (C / (C + 4 * r)) ^ (1 / 2 : ℝ)
      = Real.exp (Real.log (C / (C + 4 * r)) * (3 / 2)) := by
    rw [← Real.rpow_def_of_pos hl, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hl, Real.rpow_one]
  rw [hre, Complex.ofReal_exp]
  conv_lhs => rw [hCw]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hlc hw), Complex.log_ofReal_mul hl hw, add_mul,
    Complex.exp_add, ← Complex.cpow_def_of_ne_zero hw]
  congr 2
  push_cast
  ring

end OMA.P_mo_339081

theorem OMA.solution : type_of% @OMA.S_mo_339081.main := by
  intro p A B C r hC L₁ L₂ h1 h2
  have hC0 : C ≠ 0 := by
    intro h
    rw [h] at hC
    simp at hC
  have hC4 : C + 4 * r ≠ 0 := by
    intro h
    rw [h] at hC
    simp at hC
  have hl := OMA.P_mo_339081.lam_pos hC
  have t1 : ∀ (k : ℕ) (X : ℂ), ((OMA.S_mo_339081.s1 p k : ℝ) : ℂ) * X / (C : ℂ) ^ k
      = ((OMA.S_mo_339081.s1 p k / C ^ k : ℝ) : ℂ) * X := by
    intro k X
    push_cast
    ring
  have t2 : ∀ (k : ℕ) (X : ℂ),
      ((OMA.S_mo_339081.s2 p r k : ℝ) : ℂ) * X / ((C + 4 * r : ℝ) : ℂ) ^ k
      = ((OMA.S_mo_339081.s2 p r k / (C + 4 * r) ^ k : ℝ) : ℂ) * X := by
    intro k X
    push_cast
    ring
  have hre := OMA.P_mo_339081.real_main p A.re B.re C r L₁.re L₂.re hC
    (by
      refine ((Complex.continuous_re.tendsto L₁).comp h1).congr (fun n => ?_)
      simp only [Function.comp_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [t1, Complex.re_ofReal_mul]
      simp
      ring)
    (by
      refine ((Complex.continuous_re.tendsto L₂).comp h2).congr (fun n => ?_)
      simp only [Function.comp_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [t2, Complex.re_ofReal_mul]
      simp
      ring)
  have him := OMA.P_mo_339081.real_main p A.im B.im C r L₁.im L₂.im hC
    (by
      refine ((Complex.continuous_im.tendsto L₁).comp h1).congr (fun n => ?_)
      simp only [Function.comp_apply, Complex.im_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [t1, Complex.im_ofReal_mul]
      simp
      ring)
    (by
      refine ((Complex.continuous_im.tendsto L₂).comp h2).congr (fun n => ?_)
      simp only [Function.comp_apply, Complex.im_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [t2, Complex.im_ofReal_mul]
      simp
      ring)
  have hL : L₂ * ((C / (C + 4 * r) * (C / (C + 4 * r)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = L₁ := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact hre
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact him
  have hΛ : ((C / (C + 4 * r) * (C / (C + 4 * r)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos hl (Real.rpow_pos_of_pos hl _)).ne'
  rw [OMA.P_mo_339081.cpow_split hC, ← hL, mul_comm L₂, mul_div_mul_left _ _ hΛ]

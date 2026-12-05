import OMAStatements.S_oeis_a391794

/-!
Asymptotics for OEIS A391794 via the Wright circle method, the modular
transformation of the Dedekind eta function, and an Euler-transform bound.
-/

namespace A391794Proof

open Complex Real Filter Asymptotics MeasureTheory
open scoped Topology

noncomputable def G_ps (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if m ∣ n then 1 else 0

noncomputable def qProd (q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - q ^ (k + 1))

noncomputable def B_an (q : ℂ) : ℂ :=
  (qProd q * qProd (q ^ 2))⁻¹

noncomputable def U_an (k : ℕ) (q : ℂ) : ℂ :=
  (∏ j ∈ Finset.range k, ((1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2))))⁻¹

noncomputable def U_inf (q : ℂ) : ℂ :=
  (1 - q) * B_an q

noncomputable def P_an (k : ℕ) (q : ℂ) : ℂ :=
  ∏' j : ℕ, ((1 - q ^ (j + k + 2)) * (1 - q ^ (2 * (j + k) + 2)))

noncomputable def D_an (q : ℂ) : ℂ :=
  1 - ∑' k : ℕ, (-1 : ℂ) ^ k * (U_an (k + 1) q - U_an k q)

noncomputable def H_err (q : ℂ) : ℂ :=
  P_an 0 q - ∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 1) q - P_an k q)

/-! ### Step 1: Basic Infinite Product Identities -/

lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - q ^ m ≠ 0 := by
  intro h
  have h1 : ‖q ^ m‖ = 1 := by
    rw [← sub_eq_zero.mp h]; simp
  rw [norm_pow] at h1
  have hlt : ‖q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  linarith

lemma qProd_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qProd q ≠ 0 := by
  unfold qProd
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable ?_ ?_
  · intro k
    simpa [sub_eq_add_neg] using one_sub_pow_ne_zero hq (Nat.succ_pos k)
  · have hs : Summable fun k : ℕ => ‖q‖ ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
    simpa [norm_neg, norm_pow, ← summable_norm_iff] using hs

lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

lemma B_an_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : B_an q ≠ 0 := by
  unfold B_an
  exact inv_ne_zero (mul_ne_zero (qProd_ne_zero hq) (qProd_ne_zero (norm_sq_lt_one hq)))

lemma U_inf_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : U_inf q ≠ 0 := by
  unfold U_inf
  exact mul_ne_zero (by simpa using one_sub_pow_ne_zero hq one_pos) (B_an_ne_zero hq)

lemma multipliable_one_sub_add {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) :
    Multipliable fun j : ℕ => 1 - q ^ (j + c + 1) := by
  have hs : Summable fun j : ℕ => ‖-q ^ (j + c + 1)‖ := by
    simp_rw [norm_neg, norm_pow, add_assoc]
    exact (summable_nat_add_iff (c + 1)).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs

lemma multipliable_one_sub_two_add {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) :
    Multipliable fun j : ℕ => 1 - q ^ (2 * (j + c) + 2) := by
  have hs : Summable fun j : ℕ => ‖-q ^ (2 * (j + c) + 2)‖ := by
    simp_rw [norm_neg, norm_pow]
    have hg : Summable fun j : ℕ => (‖q‖ ^ 2) ^ (j + c + 1) :=
      (summable_nat_add_iff (c + 1)).mpr
        (summable_geometric_of_lt_one (sq_nonneg ‖q‖) (by simpa [norm_pow] using norm_sq_lt_one hq))
    refine hg.congr fun j => ?_
    rw [← pow_mul]
    congr 1
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs

lemma multipliable_P_an {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Multipliable fun j : ℕ => (1 - q ^ (j + k + 2)) * (1 - q ^ (2 * (j + k) + 2)) := by
  have h1 := multipliable_one_sub_add hq (k + 1)
  have h2 := multipliable_one_sub_two_add hq k
  have h1' : Multipliable fun j : ℕ => 1 - q ^ (j + k + 2) := by
    refine h1.congr fun j => ?_
    congr 2
  exact h1'.mul h2

lemma P_an_succ {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    P_an k q = (1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)) * P_an (k + 1) q := by
  have hm := (multipliable_P_an hq (k + 1)).hasProd
  have hm' : HasProd
      (fun n : ℕ => (1 - q ^ ((n + 1) + k + 2)) * (1 - q ^ (2 * ((n + 1) + k) + 2)))
      (P_an (k + 1) q) := by
    refine hm.congr_fun fun n => ?_
    have e1 : n + (k + 1) + 2 = n + 1 + k + 2 := by omega
    have e2 : 2 * (n + (k + 1)) + 2 = 2 * (n + 1 + k) + 2 := by omega
    rw [e1, e2]
  have hz := HasProd.zero_mul
    (f := fun j : ℕ => (1 - q ^ (j + k + 2)) * (1 - q ^ (2 * (j + k) + 2))) hm'
  nth_rw 1 [P_an]
  simpa using hz.tprod_eq

lemma P_an_zero_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (1 - q) * P_an 0 q = qProd q * qProd (q ^ 2) := by
  have h1 : Multipliable fun j : ℕ => 1 - q ^ (j + 2) := by
    refine (multipliable_one_sub_add hq 1).congr fun j => ?_
    congr 2
  have hq1 : qProd q = (1 - q) * ∏' j : ℕ, (1 - q ^ (j + 2)) := by
    have hm' : HasProd (fun n : ℕ => 1 - q ^ ((n + 1) + 1)) (∏' j : ℕ, (1 - q ^ (j + 2))) := by
      refine h1.hasProd.congr_fun fun n => ?_
      congr 2
    have hz := HasProd.zero_mul (f := fun j : ℕ => 1 - q ^ (j + 1)) hm'
    unfold qProd
    simpa using hz.tprod_eq
  have h2 : Multipliable fun j : ℕ => 1 - q ^ (2 * j + 2) := by
    simpa using multipliable_one_sub_two_add hq 0
  have hq2 : qProd (q ^ 2) = ∏' j : ℕ, (1 - q ^ (2 * j + 2)) := by
    unfold qProd
    refine tprod_congr fun j => ?_
    rw [← pow_mul]
    congr 2
  have hP0 : P_an 0 q = (∏' j : ℕ, (1 - q ^ (j + 2))) * (∏' j : ℕ, (1 - q ^ (2 * j + 2))) := by
    unfold P_an
    have := h1.tprod_mul h2
    refine Eq.trans ?_ this
    refine tprod_congr fun j => ?_
    simp
  rw [hq1, hq2, hP0]
  ring

lemma U_an_eq_U_inf_mul_P_an {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    U_an k q = U_inf q * P_an k q := by
  induction k with
  | zero =>
    unfold U_an U_inf B_an
    simp only [Finset.range_zero, Finset.prod_empty, inv_one]
    have h0 := P_an_zero_eq hq
    have hq1 : qProd q ≠ 0 := qProd_ne_zero hq
    have hq2 : qProd (q ^ 2) ≠ 0 := qProd_ne_zero (norm_sq_lt_one hq)
    calc (1 : ℂ) = ((1 - q) * P_an 0 q) * (qProd q * qProd (q ^ 2))⁻¹ := by
          rw [h0, mul_inv_cancel₀ (mul_ne_zero hq1 hq2)]
      _ = (1 - q) * (qProd q * qProd (q ^ 2))⁻¹ * P_an 0 q := by ring
  | succ k ih =>
    have hne : (1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)) ≠ 0 :=
      mul_ne_zero (one_sub_pow_ne_zero hq (by omega)) (one_sub_pow_ne_zero hq (by omega))
    have hU : U_an (k + 1) q = U_an k q * ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)))⁻¹ := by
      unfold U_an
      rw [Finset.prod_range_succ, mul_inv]
    rw [hU, ih, P_an_succ hq k]
    calc U_inf q * ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)) * P_an (k + 1) q) *
          ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)))⁻¹
        = (U_inf q * P_an (k + 1) q) *
          (((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2))) *
            ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)))⁻¹) := by ring
      _ = U_inf q * P_an (k + 1) q := by rw [mul_inv_cancel₀ hne, mul_one]

lemma P_an_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : P_an k q ≠ 0 := by
  intro h
  have h1 := U_an_eq_U_inf_mul_P_an hq k
  rw [h, mul_zero] at h1
  have hU : U_an k q ≠ 0 := by
    unfold U_an
    refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    exact mul_ne_zero (one_sub_pow_ne_zero hq (by omega)) (one_sub_pow_ne_zero hq (by omega))
  exact hU h1

lemma P_an_zero_eq_prod_mul {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    P_an 0 q = (∏ j ∈ Finset.range k, ((1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2)))) * P_an k q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    rw [← P_an_succ hq k]
    exact ih

lemma tendsto_P_an_one {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun k : ℕ => P_an k q) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => ∏ j ∈ Finset.range k, ((1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2))))
      atTop (𝓝 (P_an 0 q)) := by
    simpa [P_an] using (multipliable_P_an hq 0).tendsto_prod_tprod_nat
  have h0 : P_an 0 q ≠ 0 := P_an_ne_zero hq 0
  have hdiv : Tendsto (fun k : ℕ => P_an 0 q *
      (∏ j ∈ Finset.range k, ((1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2))))⁻¹)
      atTop (𝓝 (P_an 0 q * (P_an 0 q)⁻¹)) :=
    tendsto_const_nhds.mul (ht.inv₀ h0)
  rw [mul_inv_cancel₀ h0] at hdiv
  refine hdiv.congr fun k => ?_
  have hprod_ne : ∏ j ∈ Finset.range k, ((1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (one_sub_pow_ne_zero hq (by omega)) (one_sub_pow_ne_zero hq (by omega))
  rw [P_an_zero_eq_prod_mul hq k]
  field_simp [hprod_ne]

lemma tendsto_U_an_U_inf {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun k : ℕ => U_an k q) atTop (𝓝 (U_inf q)) := by
  have := (tendsto_const_nhds (x := U_inf q)).mul (tendsto_P_an_one hq)
  rw [mul_one] at this
  exact this.congr fun k => (U_an_eq_U_inf_mul_P_an hq k).symm

lemma norm_one_sub_pow_ge (q : ℂ) (m : ℕ) :
    1 - ‖q‖ ^ m ≤ ‖1 - q ^ m‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (q ^ m)
  simpa [norm_pow] using h

lemma norm_U_an_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖U_an k q‖ ≤ ‖U_inf (‖q‖ : ℂ)‖ := by
  have hnr : ‖(‖q‖ : ℂ)‖ < 1 := by simpa using hq
  have h_prod_ge : ∏ j ∈ Finset.range k, ((1 - ‖q‖ ^ (j + 2)) * (1 - ‖q‖ ^ (2 * j + 2))) ≤
      ‖∏ j ∈ Finset.range k, ((1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2)))‖ := by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
    · have h1 : 0 ≤ 1 - ‖q‖ ^ (j + 2) := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)
      have h2 : 0 ≤ 1 - ‖q‖ ^ (2 * j + 2) := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)
      exact mul_nonneg h1 h2
    · rw [norm_mul]
      exact mul_le_mul (norm_one_sub_pow_ge q _) (norm_one_sub_pow_ge q _)
        (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)) (norm_nonneg _)
  have h_pos : 0 < ∏ j ∈ Finset.range k, ((1 - ‖q‖ ^ (j + 2)) * (1 - ‖q‖ ^ (2 * j + 2))) := by
    refine Finset.prod_pos fun j _ => mul_pos ?_ ?_
    · exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq (by omega))
    · exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq (by omega))
  have hU_le : ‖U_an k q‖ ≤ ‖U_an k (‖q‖ : ℂ)‖ := by
    unfold U_an
    rw [norm_inv, norm_inv]
    have h_eq : ‖∏ j ∈ Finset.range k,
        ((1 - (‖q‖ : ℂ) ^ (j + 2)) * (1 - (‖q‖ : ℂ) ^ (2 * j + 2)))‖ =
        ∏ j ∈ Finset.range k, ((1 - ‖q‖ ^ (j + 2)) * (1 - ‖q‖ ^ (2 * j + 2))) := by
      rw [norm_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [norm_mul]
      have h1 : 1 - (‖q‖ : ℂ) ^ (j + 2) = ((1 - ‖q‖ ^ (j + 2) : ℝ) : ℂ) := by push_cast; ring
      have h2 : 1 - (‖q‖ : ℂ) ^ (2 * j + 2) = ((1 - ‖q‖ ^ (2 * j + 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)),
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))]
    rw [h_eq]
    exact inv_anti₀ h_pos h_prod_ge
  have h_mono : ∀ m : ℕ, ‖U_an m (‖q‖ : ℂ)‖ ≤ ‖U_an (m + 1) (‖q‖ : ℂ)‖ := by
    intro m
    rw [U_an_eq_U_inf_mul_P_an hnr m, U_an_eq_U_inf_mul_P_an hnr (m + 1),
      P_an_succ hnr m, norm_mul, norm_mul]
    have hfac : ‖(1 - (‖q‖ : ℂ) ^ (m + 2)) * (1 - (‖q‖ : ℂ) ^ (2 * m + 2))‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : 1 - (‖q‖ : ℂ) ^ (m + 2) = ((1 - ‖q‖ ^ (m + 2) : ℝ) : ℂ) := by push_cast; ring
      have h2 : 1 - (‖q‖ : ℂ) ^ (2 * m + 2) = ((1 - ‖q‖ ^ (2 * m + 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)),
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))]
      exact mul_le_one₀ (sub_le_self 1 (pow_nonneg (norm_nonneg q) _))
        (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))
        (sub_le_self 1 (pow_nonneg (norm_nonneg q) _))
    rw [← mul_assoc]
    have h_le : ‖U_inf (‖q‖ : ℂ)‖ * ‖(1 - (‖q‖ : ℂ) ^ (m + 2)) * (1 - (‖q‖ : ℂ) ^ (2 * m + 2))‖ *
        ‖P_an (m + 1) (‖q‖ : ℂ)‖ ≤
        (‖U_inf (‖q‖ : ℂ)‖ * 1) * ‖P_an (m + 1) (‖q‖ : ℂ)‖ := by
      gcongr
    simpa [norm_mul, mul_assoc] using h_le
  have h_le_lim : ‖U_an k (‖q‖ : ℂ)‖ ≤ ‖U_inf (‖q‖ : ℂ)‖ := by
    have h_ten : Tendsto (fun m : ℕ => ‖U_an (m + k) (‖q‖ : ℂ)‖) atTop (𝓝 ‖U_inf (‖q‖ : ℂ)‖) :=
      ((tendsto_U_an_U_inf hnr).norm).comp (tendsto_add_atTop_nat k)
    have hinc : Monotone (fun t : ℕ => ‖U_an t (‖q‖ : ℂ)‖) := monotone_nat_of_le_succ h_mono
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds h_ten fun m => hinc (Nat.le_add_left k m)
  exact hU_le.trans h_le_lim

lemma norm_U_inf_le {q : ℂ} (hq : ‖q‖ < 1) :
    ‖U_inf q‖ ≤ ‖U_inf (‖q‖ : ℂ)‖ := by
  have hnr : ‖(‖q‖ : ℂ)‖ < 1 := by simpa using hq
  exact le_of_tendsto_of_tendsto' (tendsto_U_an_U_inf hq).norm tendsto_const_nhds
    fun k => norm_U_an_le hq k

lemma norm_P_an_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖P_an k q‖ ≤ ‖U_inf (‖q‖ : ℂ)‖ * ‖U_inf q‖⁻¹ := by
  have hU := U_an_eq_U_inf_mul_P_an hq k
  have hne : U_inf q ≠ 0 := U_inf_ne_zero hq
  have hP : P_an k q = (U_inf q)⁻¹ * U_an k q := by
    rw [hU, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hP, norm_mul, norm_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_U_an_le hq k) (inv_nonneg.mpr (norm_nonneg _))

lemma norm_P_an_succ_sub_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖P_an (k + 1) q - P_an k q‖ ≤ 3 * (‖U_inf (‖q‖ : ℂ)‖ * ‖U_inf q‖⁻¹) * ‖q‖ ^ (k + 2) := by
  have hP : P_an (k + 1) q - P_an k q =
      P_an (k + 1) q * (q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)) := by
    rw [P_an_succ hq k]
    ring
  rw [hP, norm_mul]
  have h1 : ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖ ≤ 3 * ‖q‖ ^ (k + 2) := by
    calc ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖
        ≤ ‖q ^ (k + 2) + q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := norm_sub_le _ _
      _ ≤ ‖q ^ (k + 2)‖ + ‖q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖q‖ ^ (k + 2) + ‖q‖ ^ (2 * k + 2) + ‖q‖ ^ (3 * k + 4) := by
          simp only [norm_pow]
      _ ≤ ‖q‖ ^ (k + 2) + ‖q‖ ^ (k + 2) + ‖q‖ ^ (k + 2) := by
          have hq1 : ‖q‖ ≤ 1 := hq.le
          have h2 : ‖q‖ ^ (2 * k + 2) ≤ ‖q‖ ^ (k + 2) :=
            pow_le_pow_of_le_one (norm_nonneg q) hq1 (by omega)
          have h3 : ‖q‖ ^ (3 * k + 4) ≤ ‖q‖ ^ (k + 2) :=
            pow_le_pow_of_le_one (norm_nonneg q) hq1 (by omega)
          linarith
      _ = 3 * ‖q‖ ^ (k + 2) := by ring
  calc ‖P_an (k + 1) q‖ * ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖
      ≤ (‖U_inf (‖q‖ : ℂ)‖ * ‖U_inf q‖⁻¹) * (3 * ‖q‖ ^ (k + 2)) :=
        mul_le_mul (norm_P_an_le hq (k + 1)) h1 (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
    _ = 3 * (‖U_inf (‖q‖ : ℂ)‖ * ‖U_inf q‖⁻¹) * ‖q‖ ^ (k + 2) := by ring

lemma summable_norm_P_an_diff {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖P_an (k + 1) q - P_an k q‖ := by
  have hg : Summable fun k : ℕ => 3 * (‖U_inf (‖q‖ : ℂ)‖ * ‖U_inf q‖⁻¹) * ‖q‖ ^ (k + 2) :=
    ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left _
  exact hg.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_P_an_succ_sub_le hq)

lemma summable_alt_P_an_diff {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => (-1 : ℂ) ^ k * (P_an (k + 1) q - P_an k q) := by
  rw [← summable_norm_iff]
  refine (summable_norm_P_an_diff hq).congr fun k => ?_
  simp [norm_pow]

lemma summable_norm_U_an_diff {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => ‖U_an (k + 1) q - U_an k q‖ := by
  have hs : Summable fun k : ℕ => ‖U_inf q‖ * ‖P_an (k + 1) q - P_an k q‖ :=
    (summable_norm_P_an_diff hq).mul_left _
  refine hs.congr fun k => ?_
  rw [U_an_eq_U_inf_mul_P_an hq (k + 1), U_an_eq_U_inf_mul_P_an hq k, ← mul_sub, norm_mul]

lemma D_an_eq_U_inf_mul_H_err {q : ℂ} (hq : ‖q‖ < 1) :
    D_an q = U_inf q * H_err q := by
  unfold D_an H_err
  have h0 : (1 : ℂ) = U_inf q * P_an 0 q := by
    have := U_an_eq_U_inf_mul_P_an hq 0
    simpa [U_an] using this
  have hsum : ∑' k : ℕ, (-1 : ℂ) ^ k * (U_an (k + 1) q - U_an k q) =
      U_inf q * ∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 1) q - P_an k q) := by
    rw [← (summable_alt_P_an_diff hq).tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [U_an_eq_U_inf_mul_P_an hq (k + 1), U_an_eq_U_inf_mul_P_an hq k]
    ring
  nth_rw 1 [h0]
  rw [hsum, mul_sub]

lemma two_mul_H_err {q : ℂ} (hq : ‖q‖ < 1) :
    2 * H_err q = 3 * P_an 0 q - P_an 1 q +
      ∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q) := by
  let d : ℕ → ℂ := fun k => P_an (k + 1) q - P_an k q
  have hs0 : Summable fun k : ℕ => (-1 : ℂ) ^ k * d k := summable_alt_P_an_diff hq
  have hs1 : Summable fun k : ℕ => (-1 : ℂ) ^ k * d (k + 1) := by
    have hshift := (summable_nat_add_iff 1).mpr hs0
    refine hshift.neg.congr fun k => ?_
    simp [pow_succ]
  have hsplit : ∑' k : ℕ, (-1 : ℂ) ^ k * d k =
      d 0 - ∑' k : ℕ, (-1 : ℂ) ^ k * d (k + 1) := by
    rw [hs0.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, pow_succ, mul_neg, mul_one, neg_mul, tsum_neg]
    ring
  have hsum2 : 2 * ∑' k : ℕ, (-1 : ℂ) ^ k * d k =
      d 0 - ∑' k : ℕ, (-1 : ℂ) ^ k * (d (k + 1) - d k) := by
    have hsub := hs0.tsum_sub hs1
    have hcongr : ∑' k : ℕ, ((-1 : ℂ) ^ k * d k - (-1 : ℂ) ^ k * d (k + 1)) =
        - ∑' k : ℕ, (-1 : ℂ) ^ k * (d (k + 1) - d k) := by
      rw [← tsum_neg]
      refine tsum_congr fun k => by ring
    rw [hcongr] at hsub
    calc 2 * ∑' k : ℕ, (-1 : ℂ) ^ k * d k
        = ∑' k : ℕ, (-1 : ℂ) ^ k * d k + ∑' k : ℕ, (-1 : ℂ) ^ k * d k := by ring
      _ = d 0 + (∑' k : ℕ, (-1 : ℂ) ^ k * d k - ∑' k : ℕ, (-1 : ℂ) ^ k * d (k + 1)) := by
          nth_rw 1 [hsplit]; ring
      _ = d 0 - ∑' k : ℕ, (-1 : ℂ) ^ k * (d (k + 1) - d k) := by rw [← hsub]; ring
  unfold H_err
  change 2 * (P_an 0 q - ∑' k : ℕ, (-1 : ℂ) ^ k * d k) = _
  rw [mul_sub, hsum2]
  have hd_eq : ∀ k : ℕ, d (k + 1) - d k = P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q := by
    intro k; simp only [d]; ring
  simp_rw [hd_eq]
  simp only [d, zero_add]
  ring

lemma finite_alt_sum_identity (u : ℕ → ℂ) (M : ℕ) :
    2 * (∑ k ∈ Finset.range (2 * M + 1), (-1 : ℂ) ^ k * u k) =
      u (2 * M) + (u 0 - ∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k * (u (k + 1) - u k)) := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    have h1 : 2 * (M + 1) + 1 = (2 * M + 1) + 2 := by omega
    have h2 : 2 * (M + 1) = 2 * M + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, ih,
      h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : (-1 : ℂ) ^ (2 * M + 1) = -1 := by simp [pow_add]
    have hp2 : (-1 : ℂ) ^ (2 * M + 2) = 1 := by simp [pow_add]
    have hp0 : (-1 : ℂ) ^ (2 * M) = 1 := by simp [pow_mul]
    rw [hp0, hp1, hp2]
    ring

/-! ### Step 2: Formal Power Series to Fourier Integral Bridge -/

lemma coeff_mul_of_low_zero {P Q : PowerSeries ℤ} {n : ℕ}
    (hQ0 : PowerSeries.coeff 0 Q = 1)
    (hQ : ∀ m : ℕ, 1 ≤ m → m ≤ n → PowerSeries.coeff m Q = 0) :
    PowerSeries.coeff n (P * Q) = PowerSeries.coeff n P := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (n, 0)]
  · simp [hQ0]
  · intro x hx hne
    have hx' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx2_ne : x.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · omega
      · exact h0
    have hx2_le : x.2 ≤ n := by omega
    rw [hQ x.2 (Nat.pos_of_ne_zero hx2_ne) hx2_le, mul_zero]
  · intro hmem
    exfalso
    apply hmem
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl

lemma coeff_G_ps (m n : ℕ) : PowerSeries.coeff n (G_ps m) = if m ∣ n then 1 else 0 := by
  unfold G_ps
  rw [PowerSeries.coeff_mk]

lemma coeff_G_ps_high_zero {m n : ℕ} (hm : n < m) :
    (PowerSeries.coeff 0 (G_ps m) = 1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n → PowerSeries.coeff j (G_ps m) = 0) := by
  refine ⟨by simp [coeff_G_ps], fun j hj1 hj2 => ?_⟩
  rw [coeff_G_ps, if_neg]
  intro hdvd
  have hle : m ≤ j := Nat.le_of_dvd hj1 hdvd
  omega

lemma b_eq_coeff_prod_ge (b : ℕ → ℤ)
    (hb : ∀ n : ℕ, b n = PowerSeries.coeff n
      (∏ k ∈ Finset.range n, (G_ps (k + 1) * G_ps (2 * k + 2))))
    (n N : ℕ) (hN : n ≤ N) :
    b n = PowerSeries.coeff n (∏ k ∈ Finset.range N, (G_ps (k + 1) * G_ps (2 * k + 2))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction d with
  | zero => simpa using hb n
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.prod_range_succ, ← mul_assoc]
    have h1 := coeff_G_ps_high_zero (m := n + d + 1) (n := n) (by omega)
    have h2 := coeff_G_ps_high_zero (m := 2 * (n + d) + 2) (n := n) (by omega)
    rw [coeff_mul_of_low_zero h2.1 h2.2, coeff_mul_of_low_zero h1.1 h1.2]
    exact ih (by omega)

def HasPowerSeriesEval (F : PowerSeries ℤ) (q v : ℂ) : Prop :=
  HasSum (fun n : ℕ => ((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n) v ∧
  Summable (fun n : ℕ => ‖((PowerSeries.coeff n F : ℤ) : ℂ) * q ^ n‖)

lemma hasPowerSeriesEval_one (q : ℂ) : HasPowerSeriesEval 1 q 1 := by
  refine ⟨?_, ?_⟩
  · have hcongr : (fun n : ℕ => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * q ^ n) =
        fun n : ℕ => if n = 0 then (1 : ℂ) else 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn, PowerSeries.coeff_one]
    rw [hcongr]
    exact hasSum_ite_eq 0 (1 : ℂ)
  · have hcongr : (fun n : ℕ => ‖((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * q ^ n‖) =
        fun n : ℕ => if n = 0 then (1 : ℝ) else 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn, PowerSeries.coeff_one]
    rw [hcongr]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable

lemma hasPowerSeriesEval_neg {F : PowerSeries ℤ} {q v : ℂ}
    (h : HasPowerSeriesEval F q v) : HasPowerSeriesEval (-F) q (-v) := by
  refine ⟨?_, ?_⟩
  · simpa [neg_mul] using h.1.neg
  · simpa [neg_mul, norm_neg] using h.2

lemma hasPowerSeriesEval_add {F₁ F₂ : PowerSeries ℤ} {q v₁ v₂ : ℂ}
    (h₁ : HasPowerSeriesEval F₁ q v₁) (h₂ : HasPowerSeriesEval F₂ q v₂) :
    HasPowerSeriesEval (F₁ + F₂) q (v₁ + v₂) := by
  refine ⟨?_, ?_⟩
  · have hcongr : (fun n : ℕ => ((PowerSeries.coeff n (F₁ + F₂) : ℤ) : ℂ) * q ^ n) =
        fun n : ℕ => ((PowerSeries.coeff n F₁ : ℤ) : ℂ) * q ^ n +
          ((PowerSeries.coeff n F₂ : ℤ) : ℂ) * q ^ n := by
      ext n; simp [map_add, add_mul]
    rw [hcongr]
    exact h₁.1.add h₂.1
  · have hbound : ∀ n : ℕ, ‖((PowerSeries.coeff n (F₁ + F₂) : ℤ) : ℂ) * q ^ n‖ ≤
        ‖((PowerSeries.coeff n F₁ : ℤ) : ℂ) * q ^ n‖ +
          ‖((PowerSeries.coeff n F₂ : ℤ) : ℂ) * q ^ n‖ := by
      intro n
      simpa [map_add, add_mul] using norm_add_le
        (((PowerSeries.coeff n F₁ : ℤ) : ℂ) * q ^ n)
        (((PowerSeries.coeff n F₂ : ℤ) : ℂ) * q ^ n)
    exact (h₁.2.add h₂.2).of_nonneg_of_le (fun _ => norm_nonneg _) hbound

lemma hasPowerSeriesEval_mul {F₁ F₂ : PowerSeries ℤ} {q v₁ v₂ : ℂ}
    (h₁ : HasPowerSeriesEval F₁ q v₁) (h₂ : HasPowerSeriesEval F₂ q v₂) :
    HasPowerSeriesEval (F₁ * F₂) q (v₁ * v₂) := by
  let f₁ : ℕ → ℂ := fun n => ((PowerSeries.coeff n F₁ : ℤ) : ℂ) * q ^ n
  let f₂ : ℕ → ℂ := fun n => ((PowerSeries.coeff n F₂ : ℤ) : ℂ) * q ^ n
  have hanti (n : ℕ) : ((PowerSeries.coeff n (F₁ * F₂) : ℤ) : ℂ) * q ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f₁ kl.1 * f₂ kl.2 := by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hkl' : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    simp only [f₁, f₂, Int.cast_mul]
    rw [← hkl', pow_add]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hanti]
    have hsum_anti : Summable fun n : ℕ =>
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f₁ kl.1 * f₂ kl.2 :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm h₁.2 h₂.2).of_norm
    have htsum : v₁ * v₂ =
        ∑' n : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f₁ kl.1 * f₂ kl.2 := by
      rw [← h₁.1.tsum_eq, ← h₂.1.tsum_eq]
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁.2 h₂.2
    rw [htsum]
    exact hsum_anti.hasSum
  · simp_rw [hanti]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm h₁.2 h₂.2

lemma hasPowerSeriesEval_pow {F : PowerSeries ℤ} {q v : ℂ}
    (h : HasPowerSeriesEval F q v) (k : ℕ) :
    HasPowerSeriesEval (F ^ k) q (v ^ k) := by
  induction k with
  | zero => simpa using hasPowerSeriesEval_one q
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hasPowerSeriesEval_mul ih h

lemma hasPowerSeriesEval_G {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasPowerSeriesEval (G_ps m) q (1 - q ^ m)⁻¹ := by
  let f : ℕ → ℂ := fun n => ((PowerSeries.coeff n (G_ps m) : ℤ) : ℂ) * q ^ n
  have hf_eq : ∀ n : ℕ, f n = if m ∣ n then q ^ n else 0 := by
    intro n
    simp only [f, coeff_G_ps]
    split_ifs <;> simp
  have hf_norm : Summable fun n : ℕ => ‖f n‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    rw [hf_eq]
    split_ifs
    · simp [norm_pow]
    · simp [pow_nonneg (norm_nonneg q)]
  refine ⟨?_, hf_norm⟩
  have hgeom : HasSum (fun k : ℕ => (q ^ m) ^ k) (1 - q ^ m)⁻¹ := by
    refine hasSum_geometric_of_norm_lt_one ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  have hinj : Function.Injective (fun k : ℕ => m * k) := mul_right_injective₀ hm.ne'
  have hsum_range : HasSum (fun k : ℕ => f (m * k)) (1 - q ^ m)⁻¹ := by
    refine hgeom.congr_fun fun k => ?_
    rw [hf_eq, if_pos (dvd_mul_right m k), pow_mul]
  have hcomp : HasSum f (1 - q ^ m)⁻¹ := by
    rw [← hinj.hasSum_iff]
    · exact hsum_range
    · intro n hn
      rw [hf_eq, if_neg]
      rintro ⟨k, rfl⟩
      exact hn ⟨k, rfl⟩
  exact hcomp

noncomputable def B_partial (N : ℕ) (q : ℂ) : ℂ :=
  (∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2))))⁻¹

lemma hasPowerSeriesEval_prod_B (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasPowerSeriesEval (∏ k ∈ Finset.range N, (G_ps (k + 1) * G_ps (2 * k + 2)))
      q (B_partial N q) := by
  induction N with
  | zero =>
    unfold B_partial
    simpa using hasPowerSeriesEval_one q
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have h1 := hasPowerSeriesEval_G (m := N + 1) (Nat.succ_pos N) hq
    have h2 := hasPowerSeriesEval_G (m := 2 * N + 2) (by omega) hq
    have hprod := hasPowerSeriesEval_mul ih (hasPowerSeriesEval_mul h1 h2)
    have heq : B_partial N q * ((1 - q ^ (N + 1))⁻¹ * (1 - q ^ (2 * N + 2))⁻¹) =
        B_partial (N + 1) q := by
      unfold B_partial
      rw [Finset.prod_range_succ, mul_inv, mul_inv]
    rwa [heq] at hprod

lemma hasPowerSeriesEval_prod_U (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasPowerSeriesEval (∏ j ∈ Finset.range k, (G_ps (j + 2) * G_ps (2 * j + 2)))
      q (U_an k q) := by
  induction k with
  | zero =>
    unfold U_an
    simpa using hasPowerSeriesEval_one q
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have h1 := hasPowerSeriesEval_G (m := k + 2) (by omega) hq
    have h2 := hasPowerSeriesEval_G (m := 2 * k + 2) (by omega) hq
    have hprod := hasPowerSeriesEval_mul ih (hasPowerSeriesEval_mul h1 h2)
    have heq : U_an k q * ((1 - q ^ (k + 2))⁻¹ * (1 - q ^ (2 * k + 2))⁻¹) =
        U_an (k + 1) q := by
      unfold U_an
      rw [Finset.prod_range_succ, mul_inv, mul_inv]
    rwa [heq] at hprod

lemma hasPowerSeriesEval_S (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasPowerSeriesEval
      (∑ k ∈ Finset.range (2 * M + 1),
        (-1 : PowerSeries ℤ) ^ k * ∏ j ∈ Finset.range k, (G_ps (j + 2) * G_ps (2 * j + 2)))
      q
      (∑ k ∈ Finset.range (2 * M + 1), (-1 : ℂ) ^ k * U_an k q) := by
  have hterm : ∀ k : ℕ, HasPowerSeriesEval
      ((-1 : PowerSeries ℤ) ^ k * ∏ j ∈ Finset.range k, (G_ps (j + 2) * G_ps (2 * j + 2)))
      q ((-1 : ℂ) ^ k * U_an k q) := by
    intro k
    exact hasPowerSeriesEval_mul
      (hasPowerSeriesEval_pow (hasPowerSeriesEval_neg (hasPowerSeriesEval_one q)) k)
      (hasPowerSeriesEval_prod_U k hq)
  have hsum : ∀ N : ℕ, HasPowerSeriesEval
      (∑ k ∈ Finset.range N,
        (-1 : PowerSeries ℤ) ^ k * ∏ j ∈ Finset.range k, (G_ps (j + 2) * G_ps (2 * j + 2)))
      q (∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * U_an k q) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 := hasPowerSeriesEval_add (hasPowerSeriesEval_one q)
        (hasPowerSeriesEval_neg (hasPowerSeriesEval_one q))
      simpa using h0
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact hasPowerSeriesEval_add ih (hterm N)
  exact hsum (2 * M + 1)

lemma integral_cexp_I_int (k : ℤ) :
    ∫ θ in (-π)..π, Complex.exp (Complex.I * (k : ℂ) * θ) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [two_mul]
  · have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hint := integral_exp_mul_complex hc (a := -π) (b := π)
    have hper : Complex.exp (Complex.I * (k : ℂ) * (π : ℝ)) =
        Complex.exp (Complex.I * (k : ℂ) * (-π : ℝ)) := by
      have hdiff : Complex.I * (k : ℂ) * ((π : ℝ) : ℂ) =
          Complex.I * (k : ℂ) * ((-π : ℝ) : ℂ) + (k : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_periodic.int_mul k]
    rw [hint, hper, sub_self, zero_div]

lemma fourier_coeff_eq_integral (c : ℕ → ℂ) (f : ℂ → ℂ) (r : ℝ)
    (hsum : ∀ θ : ℝ, HasSum (fun m : ℕ => c m * Complex.exp (-r + Complex.I * θ) ^ m)
      (f (Complex.exp (-r + Complex.I * θ))))
    (habs : Summable fun m : ℕ => ‖c m‖ * Real.exp (-m * r))
    (n : ℕ) :
    c n = (2 * π : ℂ)⁻¹ *
      ∫ θ in (-π)..π, f (Complex.exp (-r + Complex.I * θ)) *
        Complex.exp (n * (r - Complex.I * θ)) := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle]
  let g : ℕ → ℝ → ℂ := fun m θ =>
    c m * Complex.exp (-(m : ℂ) * r + Complex.I * ((m : ℤ) - (n : ℤ)) * θ) *
      Complex.exp ((n : ℂ) * r)
  have hg_eq : ∀ (m : ℕ) (θ : ℝ),
      (c m * Complex.exp (-r + Complex.I * θ) ^ m) * Complex.exp (n * (r - Complex.I * θ)) =
        g m θ := by
    intro m θ
    simp only [g, ← Complex.exp_nat_mul]
    rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hg_sum : ∀ θ : ℝ,
      ∑' m : ℕ, g m θ =
        f (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ)) := by
    intro θ
    have hs := (hsum θ).mul_right (Complex.exp (n * (r - Complex.I * θ)))
    simpa [hg_eq] using hs.tsum_eq
  simp_rw [← hg_sum]
  let μ := volume.restrict (Set.Ioc (-π) π)
  have hg_int : ∀ m : ℕ, Integrable (g m) μ := by
    intro m
    exact (Continuous.continuousOn (by continuity)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_norm_bound : ∀ m : ℕ, ∫ θ, ‖g m θ‖ ∂μ ≤
      (2 * π) * Real.exp (n * r) * (‖c m‖ * Real.exp (-m * r)) := by
    intro m
    have hconst : ∀ θ : ℝ, ‖g m θ‖ = ‖c m‖ * Real.exp (-m * r) * Real.exp (n * r) := by
      intro θ
      simp only [g, norm_mul, Complex.norm_exp]
      have hre1 : (-(m : ℂ) * r + Complex.I * ((m : ℤ) - (n : ℤ)) * θ).re = -(m : ℝ) * r := by
        simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
      have hre2 : ((n : ℂ) * r).re = (n : ℝ) * r := by simp
      rw [hre1, hre2, mul_assoc]
    simp_rw [hconst]
    rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def,
      MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    have hlen : π - -π = 2 * π := by ring
    rw [hlen]
    exact le_of_eq (by ring)
  have hg_sum_int : Summable fun m : ℕ => ∫ θ, ‖g m θ‖ ∂μ := by
    have hs : Summable fun m : ℕ => (2 * π) * Real.exp (n * r) * (‖c m‖ * Real.exp (-m * r)) :=
      habs.mul_left _
    exact hs.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hg_norm_bound
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_sum_int]
  have hterm_int : ∀ m : ℕ, ∫ θ, g m θ ∂μ = if m = n then (2 * π : ℂ) * c n else 0 := by
    intro m
    rw [← intervalIntegral.integral_of_le hle]
    have hfac : (fun θ : ℝ => g m θ) = fun θ : ℝ =>
        (c m * Complex.exp (-(m : ℂ) * r) * Complex.exp ((n : ℂ) * r)) *
          Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ) := by
      ext θ
      simp only [g]
      have h1 : -(m : ℂ) * r + Complex.I * ((m : ℤ) - (n : ℤ)) * θ + (n : ℂ) * r =
          (-(m : ℂ) * r + (n : ℂ) * r) + Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ := by
        push_cast; ring
      rw [mul_assoc (c m), ← Complex.exp_add, h1, Complex.exp_add, Complex.exp_add]
      ring
    rw [hfac, intervalIntegral.integral_const_mul, integral_cexp_I_int]
    by_cases hmn : m = n
    · subst hmn
      have hexp : Complex.exp ((r : ℂ) * (m : ℂ)) * Complex.exp (-((r : ℂ) * (m : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      simp only [sub_self, ↓reduceIte]
      calc (c m * Complex.exp (-(m : ℂ) * r) * Complex.exp ((m : ℂ) * r)) * (2 * π : ℂ)
          = c m * (Complex.exp ((r : ℂ) * (m : ℂ)) * Complex.exp (-((r : ℂ) * (m : ℂ)))) *
              (2 * π : ℂ) := by
            congr 1; ring_nf
        _ = (2 * π : ℂ) * c m := by rw [hexp, mul_one]; ring
    · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hmn, hsub]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]
  have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

lemma norm_exp_neg_add_I_mul (r θ : ℝ) :
    ‖Complex.exp (-r + Complex.I * θ)‖ = Real.exp (-r) := by
  rw [Complex.norm_exp]
  simp

lemma norm_qProd_real_le_prod_range {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ‖qProd (x : ℂ)‖ ≤ ∏ k ∈ Finset.range N, (1 - x ^ (k + 1)) := by
  have hxc : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hx0] using hx1
  have hm : Multipliable fun k : ℕ => 1 - (x : ℂ) ^ (k + 1) := by
    have hs : Summable fun k : ℕ => ‖-(x : ℂ) ^ (k + 1)‖ := by
      simp_rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hx0 hx1)
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs
  have hten : Tendsto (fun m : ℕ => ∏ k ∈ Finset.range m, (1 - x ^ (k + 1)))
      atTop (𝓝 ‖qProd (x : ℂ)‖) := by
    have h := hm.tendsto_prod_tprod_nat.norm
    refine h.congr fun m => ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : 1 - (x : ℂ) ^ (k + 1) = ((1 - x ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le))]
  have hanti : Antitone fun m : ℕ => ∏ k ∈ Finset.range m, (1 - x ^ (k + 1)) := by
    refine antitone_nat_of_succ_le fun m => ?_
    rw [Finset.prod_range_succ]
    refine mul_le_of_le_one_right ?_ (sub_le_self 1 (pow_nonneg hx0 _))
    exact Finset.prod_nonneg fun k _ => sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le)
  have hten_shift : Tendsto (fun m : ℕ => ∏ k ∈ Finset.range (m + N), (1 - x ^ (k + 1)))
      atTop (𝓝 ‖qProd (x : ℂ)‖) :=
    hten.comp (tendsto_add_atTop_nat N)
  exact le_of_tendsto_of_tendsto' hten_shift tendsto_const_nhds
    fun m => hanti (Nat.le_add_left N m)

lemma norm_B_partial_le {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ‖B_partial N q‖ ≤ ‖B_an (‖q‖ : ℂ)‖ := by
  have hnr : ‖(‖q‖ : ℂ)‖ < 1 := by simpa using hq
  have hnq2 : ‖q‖ ^ 2 < 1 := by simpa [norm_pow] using norm_sq_lt_one hq
  have h1 : ‖qProd (‖q‖ : ℂ)‖ ≤ ∏ k ∈ Finset.range N, (1 - ‖q‖ ^ (k + 1)) :=
    norm_qProd_real_le_prod_range (norm_nonneg q) hq N
  have h2 : ‖qProd ((‖q‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ∏ k ∈ Finset.range N, (1 - (‖q‖ ^ 2) ^ (k + 1)) :=
    norm_qProd_real_le_prod_range (sq_nonneg ‖q‖) hnq2 N
  have hprod_le : ‖qProd (‖q‖ : ℂ)‖ * ‖qProd ((‖q‖ : ℂ) ^ 2)‖ ≤
      ‖∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2)))‖ := by
    have hpos1 : 0 ≤ ‖qProd (‖q‖ : ℂ)‖ := norm_nonneg _
    have hpos2 : 0 ≤ ∏ k ∈ Finset.range N, (1 - (‖q‖ ^ 2) ^ (k + 1)) :=
      Finset.prod_nonneg fun k _ => sub_nonneg.mpr (pow_le_one₀ (sq_nonneg _) hnq2.le)
    calc ‖qProd (‖q‖ : ℂ)‖ * ‖qProd ((‖q‖ : ℂ) ^ 2)‖
        = ‖qProd (‖q‖ : ℂ)‖ * ‖qProd ((‖q‖ ^ 2 : ℝ) : ℂ)‖ := by simp
      _ ≤ (∏ k ∈ Finset.range N, (1 - ‖q‖ ^ (k + 1))) *
          (∏ k ∈ Finset.range N, (1 - (‖q‖ ^ 2) ^ (k + 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun k _ =>
            sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))
      _ = ∏ k ∈ Finset.range N, ((1 - ‖q‖ ^ (k + 1)) * (1 - ‖q‖ ^ (2 * k + 2))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← pow_mul]
          congr 2
      _ ≤ ‖∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) * (1 - q ^ (2 * k + 2)))‖ := by
          rw [norm_prod]
          refine Finset.prod_le_prod (fun k _ => mul_nonneg
            (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))
            (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))) fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (norm_one_sub_pow_ge q _) (norm_one_sub_pow_ge q _)
            (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)) (norm_nonneg _)
  have hpos_B : 0 < ‖qProd (‖q‖ : ℂ)‖ * ‖qProd ((‖q‖ : ℂ) ^ 2)‖ :=
    mul_pos (norm_pos_iff.mpr (qProd_ne_zero hnr)) (norm_pos_iff.mpr (qProd_ne_zero (norm_sq_lt_one hnr)))
  unfold B_partial B_an
  rw [norm_inv, norm_inv, norm_mul]
  exact inv_anti₀ hpos_B hprod_le

lemma tendsto_B_partial {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => B_partial N q) atTop (𝓝 (B_an q)) := by
  have hm1 : Multipliable fun k : ℕ => 1 - q ^ (k + 1) := by
    have hs : Summable fun k : ℕ => ‖-q ^ (k + 1)‖ := by
      simp_rw [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs
  have hm2 : Multipliable fun k : ℕ => 1 - (q ^ 2) ^ (k + 1) := by
    have hs : Summable fun k : ℕ => ‖-(q ^ 2) ^ (k + 1)‖ := by
      simp_rw [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (sq_nonneg ‖q‖) (by simpa [norm_pow] using norm_sq_lt_one hq))
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs
  have hprod := (hm1.tendsto_prod_tprod_nat.mul hm2.tendsto_prod_tprod_nat).inv₀
    (mul_ne_zero (qProd_ne_zero hq) (qProd_ne_zero (norm_sq_lt_one hq)))
  have hB : B_an q = ((∏' k : ℕ, (1 - q ^ (k + 1))) * ∏' k : ℕ, (1 - (q ^ 2) ^ (k + 1)))⁻¹ := rfl
  rw [hB]
  refine hprod.congr fun N => ?_
  unfold B_partial
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul]
  congr 2

lemma b_eq_integral (b : ℕ → ℤ)
    (hb : ∀ n : ℕ, b n = PowerSeries.coeff n
      (∏ k ∈ Finset.range n, (G_ps (k + 1) * G_ps (2 * k + 2))))
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (b n : ℂ) = (2 * π : ℂ)⁻¹ *
      ∫ θ in (-π)..π, B_an (Complex.exp (-r + Complex.I * θ)) *
        Complex.exp (n * (r - Complex.I * θ)) := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hq : ∀ θ : ℝ, ‖Complex.exp (-r + Complex.I * θ)‖ < 1 := by
    intro θ
    rw [norm_exp_neg_add_I_mul]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h_coeff : ∀ N : ℕ, n ≤ N →
      (b n : ℂ) = (2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π,
        B_partial N (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ)) := by
    intro N hN
    have hbn := b_eq_coeff_prod_ge b hb n N hN
    have heval := fun θ : ℝ => hasPowerSeriesEval_prod_B N (hq θ)
    have habs : Summable fun m : ℕ =>
        ‖((PowerSeries.coeff m (∏ k ∈ Finset.range N, (G_ps (k + 1) * G_ps (2 * k + 2))) : ℤ) : ℂ)‖ *
          Real.exp (-m * r) := by
      have h0 := (heval 0).2
      simpa [norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul] using h0
    have hf := fourier_coeff_eq_integral
      (fun m => ((PowerSeries.coeff m
        (∏ k ∈ Finset.range N, (G_ps (k + 1) * G_ps (2 * k + 2))) : ℤ) : ℂ))
      (B_partial N) r (fun θ => (heval θ).1) habs n
    rw [← hbn] at hf
    exact hf
  let μ := volume.restrict (Set.Ioc (-π) π)
  let F : ℕ → ℝ → ℂ := fun N θ =>
    B_partial N (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ))
  let F_lim : ℝ → ℂ := fun θ =>
    B_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ))
  have hF_meas : ∀ᶠ N in atTop, AEStronglyMeasurable (F N) μ := by
    refine Filter.Eventually.of_forall fun N => ?_
    have hcont : Continuous (F N) := by
      unfold F B_partial
      refine Continuous.mul (Continuous.inv₀ ?_ ?_) (by continuity)
      · refine continuous_finsetProd _ fun k _ => ?_
        continuity
      · intro θ
        refine Finset.prod_ne_zero_iff.mpr fun k _ => mul_ne_zero
          (one_sub_pow_ne_zero (hq θ) (by omega)) (one_sub_pow_ne_zero (hq θ) (by omega))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ N in atTop, ∀ᵐ θ ∂μ,
      ‖F N θ‖ ≤ ‖B_an (Real.exp (-r) : ℂ)‖ * Real.exp (n * r) := by
    refine Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun θ => ?_
    simp only [F, norm_mul]
    have hexp_norm : ‖Complex.exp (n * (r - Complex.I * θ))‖ = Real.exp (n * r) := by
      rw [Complex.norm_exp]
      simp
    rw [hexp_norm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hB := norm_B_partial_le (hq θ) N
    rwa [norm_exp_neg_add_I_mul] at hB
  have h_bound_int : Integrable (fun _ : ℝ => ‖B_an (Real.exp (-r) : ℂ)‖ * Real.exp (n * r)) μ :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have h_lim : ∀ᵐ θ ∂μ, Tendsto (fun N => F N θ) atTop (𝓝 (F_lim θ)) := by
    refine Filter.Eventually.of_forall fun θ => ?_
    exact (tendsto_B_partial (hq θ)).mul tendsto_const_nhds
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ‖B_an (Real.exp (-r) : ℂ)‖ * Real.exp (n * r)) hF_meas h_bound h_bound_int h_lim
  have htend' := tendsto_const_nhds (x := (2 * π : ℂ)⁻¹) |>.mul htend
  have hconst_ev : ∀ᶠ N in atTop,
      (2 * π : ℂ)⁻¹ * ∫ θ, F N θ ∂μ = (b n : ℂ) := by
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [← intervalIntegral.integral_of_le hle]
    exact (h_coeff N hN).symm
  rw [intervalIntegral.integral_of_le hle]
  exact (tendsto_nhds_unique (htend'.congr' hconst_ev) tendsto_const_nhds).symm

lemma norm_U_an_diff_unif {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖U_an (k + 1) q - U_an k q‖ ≤
      ‖U_inf (‖q‖ : ℂ)‖ * (3 * ‖q‖ ^ (k + 2)) / (1 - ‖q‖) ^ 2 := by
  have hU : U_an (k + 1) q - U_an k q =
      U_an k q * (q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)) /
        ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2))) := by
    have hne : (1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)) ≠ 0 :=
      mul_ne_zero (one_sub_pow_ne_zero hq (by omega)) (one_sub_pow_ne_zero hq (by omega))
    have h1 : U_an (k + 1) q = U_an k q * ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)))⁻¹ := by
      unfold U_an
      rw [Finset.prod_range_succ, mul_inv]
    have h2 : U_an k q = U_an k q * ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2))) *
        ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [h1]
    nth_rw 2 [h2]
    rw [div_eq_mul_inv]
    ring
  rw [hU, norm_div, norm_mul, norm_mul]
  have hnum : ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖ ≤ 3 * ‖q‖ ^ (k + 2) := by
    calc ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖
        ≤ ‖q ^ (k + 2) + q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := norm_sub_le _ _
      _ ≤ ‖q ^ (k + 2)‖ + ‖q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖q‖ ^ (k + 2) + ‖q‖ ^ (2 * k + 2) + ‖q‖ ^ (3 * k + 4) := by simp only [norm_pow]
      _ ≤ ‖q‖ ^ (k + 2) + ‖q‖ ^ (k + 2) + ‖q‖ ^ (k + 2) := by
          have h2 : ‖q‖ ^ (2 * k + 2) ≤ ‖q‖ ^ (k + 2) :=
            pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
          have h3 : ‖q‖ ^ (3 * k + 4) ≤ ‖q‖ ^ (k + 2) :=
            pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
          linarith
      _ = 3 * ‖q‖ ^ (k + 2) := by ring
  have hden_ge : (1 - ‖q‖) ^ 2 ≤ ‖1 - q ^ (k + 2)‖ * ‖1 - q ^ (2 * k + 2)‖ := by
    have hpos : 0 ≤ 1 - ‖q‖ := sub_nonneg.mpr hq.le
    have hd1 : 1 - ‖q‖ ≤ ‖1 - q ^ (k + 2)‖ := by
      have hp : ‖q‖ ^ (k + 2) ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      rw [pow_one] at hp
      exact (sub_le_sub_left hp 1).trans (norm_one_sub_pow_ge q _)
    have hd2 : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * k + 2)‖ := by
      have hp : ‖q‖ ^ (2 * k + 2) ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      rw [pow_one] at hp
      exact (sub_le_sub_left hp 1).trans (norm_one_sub_pow_ge q _)
    rw [sq]
    exact mul_le_mul hd1 hd2 hpos (norm_nonneg _)
  have hden_pos : 0 < (1 - ‖q‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hq)
  exact div_le_div₀
    (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg q) _)))
    (mul_le_mul (norm_U_an_le hq k) hnum (norm_nonneg _) (norm_nonneg _))
    hden_pos hden_ge

lemma two_mul_a_eq_integral (a : ℕ → ℤ)
    (ha : ∀ n : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      PowerSeries.coeff n (∑ k ∈ Finset.range (2 * M + 1),
        (-1 : PowerSeries ℤ) ^ k * ∏ j ∈ Finset.range k, (G_ps (j + 2) * G_ps (2 * j + 2))) = a n)
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    2 * (a n : ℂ) = (2 * π : ℂ)⁻¹ *
      ∫ θ in (-π)..π,
        (U_inf (Complex.exp (-r + Complex.I * θ)) + D_an (Complex.exp (-r + Complex.I * θ))) *
          Complex.exp (n * (r - Complex.I * θ)) := by
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hq : ∀ θ : ℝ, ‖Complex.exp (-r + Complex.I * θ)‖ < 1 := by
    intro θ
    rw [norm_exp_neg_add_I_mul]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨M₀, hM₀⟩ := ha n
  let S_ps : ℕ → PowerSeries ℤ := fun M => ∑ k ∈ Finset.range (2 * M + 1),
    (-1 : PowerSeries ℤ) ^ k * ∏ j ∈ Finset.range k, (G_ps (j + 2) * G_ps (2 * j + 2))
  let S_val : ℕ → ℝ → ℂ := fun M θ =>
    U_an (2 * M) (Complex.exp (-r + Complex.I * θ)) +
      (1 - ∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k *
        (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
          U_an k (Complex.exp (-r + Complex.I * θ))))
  have h_coeff : ∀ M : ℕ, M₀ ≤ M →
      2 * (a n : ℂ) = (2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π,
        S_val M θ * Complex.exp (n * (r - Complex.I * θ)) := by
    intro M hM
    have heval := fun θ : ℝ => hasPowerSeriesEval_S M (hq θ)
    have habs : Summable fun m : ℕ =>
        ‖((PowerSeries.coeff m (S_ps M) : ℤ) : ℂ)‖ * Real.exp (-m * r) := by
      dsimp only [S_ps]
      have h0 := (heval 0).2
      simpa [norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul] using h0
    have hf := fourier_coeff_eq_integral
      (fun m => ((PowerSeries.coeff m (S_ps M) : ℤ) : ℂ))
      (fun q => ∑ k ∈ Finset.range (2 * M + 1), (-1 : ℂ) ^ k * U_an k q)
      r (fun θ => (heval θ).1) habs n
    rw [hM₀ M hM] at hf
    have hf2 := congrArg (2 * ·) hf
    rw [← mul_assoc, mul_comm (2 : ℂ) (2 * π : ℂ)⁻¹, mul_assoc, ← intervalIntegral.integral_const_mul] at hf2
    refine hf2.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← mul_assoc]
    congr 1
    have hid := finite_alt_sum_identity (fun k => U_an k (Complex.exp (-r + Complex.I * θ))) M
    have hu0 : U_an 0 (Complex.exp (-r + Complex.I * θ)) = 1 := by simp [U_an]
    rwa [hu0] at hid
  let μ := volume.restrict (Set.Ioc (-π) π)
  let C_bound : ℝ :=
    (‖U_inf (Real.exp (-r) : ℂ)‖ +
      (1 + 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 3)) * Real.exp (n * r)
  have hF_meas : ∀ᶠ M in atTop, AEStronglyMeasurable
      (fun θ => S_val M θ * Complex.exp (n * (r - Complex.I * θ))) μ := by
    refine Filter.Eventually.of_forall fun M => ?_
    have hUcont : ∀ k : ℕ, Continuous (fun θ : ℝ => U_an k (Complex.exp (-r + Complex.I * θ))) := by
      intro k
      unfold U_an
      refine Continuous.inv₀ (continuous_finsetProd _ fun j _ => by continuity) fun θ => ?_
      exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
        (one_sub_pow_ne_zero (hq θ) (by omega)) (one_sub_pow_ne_zero (hq θ) (by omega))
    have hcont : Continuous (fun θ : ℝ => S_val M θ * Complex.exp (n * (r - Complex.I * θ))) := by
      refine Continuous.mul (Continuous.add (hUcont (2 * M)) (Continuous.sub continuous_const ?_))
        (by continuity)
      exact continuous_finsetSum _ fun k _ =>
        Continuous.mul continuous_const ((hUcont (k + 1)).sub (hUcont k))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᶠ M in atTop, ∀ᵐ θ ∂μ,
      ‖S_val M θ * Complex.exp (n * (r - Complex.I * θ))‖ ≤ C_bound := by
    refine Filter.Eventually.of_forall fun M => Filter.Eventually.of_forall fun θ => ?_
    rw [norm_mul]
    have hexp_norm : ‖Complex.exp (n * (r - Complex.I * θ))‖ = Real.exp (n * r) := by
      rw [Complex.norm_exp]; simp
    rw [hexp_norm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : ‖U_an (2 * M) (Complex.exp (-r + Complex.I * θ))‖ ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ := by
      have h := norm_U_an_le (hq θ) (2 * M)
      rwa [norm_exp_neg_add_I_mul] at h
    have h2 : ‖∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k *
        (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
          U_an k (Complex.exp (-r + Complex.I * θ)))‖ ≤
        3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 3 := by
      have hsum_le : ‖∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k *
          (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
            U_an k (Complex.exp (-r + Complex.I * θ)))‖ ≤
          ∑ k ∈ Finset.range (2 * M),
            ‖U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
              U_an k (Complex.exp (-r + Complex.I * θ))‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [norm_pow]
      have hterm_le : ∑ k ∈ Finset.range (2 * M),
          ‖U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
            U_an k (Complex.exp (-r + Complex.I * θ))‖ ≤
          (3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 2) *
            ∑ k ∈ Finset.range (2 * M), (Real.exp (-r)) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have h := norm_U_an_diff_unif (hq θ) k
        rw [norm_exp_neg_add_I_mul] at h
        have hpow : Real.exp (-r) ^ (k + 2) ≤ Real.exp (-r) ^ k :=
          pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)).le (by omega)
        calc ‖U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
              U_an k (Complex.exp (-r + Complex.I * θ))‖
            ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ * (3 * Real.exp (-r) ^ (k + 2)) / (1 - Real.exp (-r)) ^ 2 := h
          _ ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ * (3 * Real.exp (-r) ^ k) / (1 - Real.exp (-r)) ^ 2 := by
              gcongr
          _ = 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 2 * Real.exp (-r) ^ k := by
              ring
      have hgeom : ∑ k ∈ Finset.range (2 * M), (Real.exp (-r)) ^ k ≤ (1 - Real.exp (-r))⁻¹ := by
        have hpos : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        have hgs := geom_sum_mul (Real.exp (-r)) (2 * M)
        have hle1 : (∑ k ∈ Finset.range (2 * M), Real.exp (-r) ^ k) * (1 - Real.exp (-r)) ≤ 1 := by
          have : Real.exp (-r) ^ (2 * M) - 1 = -(1 - Real.exp (-r) ^ (2 * M)) := by ring
          nlinarith [pow_nonneg (Real.exp_pos (-r)).le (2 * M)]
        exact ((le_div_iff₀ hpos).mpr hle1).trans_eq (one_div _)
      calc ‖∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k * _‖
          ≤ (3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 2) *
              ∑ k ∈ Finset.range (2 * M), Real.exp (-r) ^ k := hsum_le.trans hterm_le
        _ ≤ (3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 2) * (1 - Real.exp (-r))⁻¹ := by
            gcongr
        _ = 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 3 := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_succ]
    have h3 : ‖S_val M θ‖ ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ +
        (1 + 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 3) := by
      calc ‖S_val M θ‖
          ≤ ‖U_an (2 * M) (Complex.exp (-r + Complex.I * θ))‖ +
              ‖1 - ∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k *
                (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
                  U_an k (Complex.exp (-r + Complex.I * θ)))‖ := norm_add_le _ _
        _ ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ + (1 + ‖∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k *
              (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
                U_an k (Complex.exp (-r + Complex.I * θ)))‖) := by
            gcongr; simpa using norm_sub_le (1 : ℂ) _
        _ ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ +
              (1 + 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 3) := by
            gcongr
    exact h3
  have h_bound_int : Integrable (fun _ : ℝ => C_bound) μ :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have h_lim : ∀ᵐ θ ∂μ, Tendsto (fun M => S_val M θ * Complex.exp (n * (r - Complex.I * θ)))
      atTop (𝓝 ((U_inf (Complex.exp (-r + Complex.I * θ)) +
        D_an (Complex.exp (-r + Complex.I * θ))) * Complex.exp (n * (r - Complex.I * θ)))) := by
    refine Filter.Eventually.of_forall fun θ => ?_
    refine Tendsto.mul ?_ tendsto_const_nhds
    have htwo : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun M hM => by omega⟩
    have hU_lim : Tendsto (fun M : ℕ => U_an (2 * M) (Complex.exp (-r + Complex.I * θ)))
        atTop (𝓝 (U_inf (Complex.exp (-r + Complex.I * θ)))) :=
      (tendsto_U_an_U_inf (hq θ)).comp htwo
    have hs_diff : Summable fun k : ℕ => (-1 : ℂ) ^ k *
        (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
          U_an k (Complex.exp (-r + Complex.I * θ))) := by
      rw [← summable_norm_iff]
      refine (summable_norm_U_an_diff (hq θ)).congr fun k => ?_
      simp [norm_pow]
    have hD_lim : Tendsto (fun M : ℕ => 1 - ∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k *
        (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
          U_an k (Complex.exp (-r + Complex.I * θ))))
        atTop (𝓝 (D_an (Complex.exp (-r + Complex.I * θ)))) := by
      unfold D_an
      exact tendsto_const_nhds.sub (hs_diff.hasSum.tendsto_sum_nat.comp htwo)
    exact hU_lim.add hD_lim
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => C_bound) hF_meas h_bound h_bound_int h_lim
  have htend' := tendsto_const_nhds (x := (2 * π : ℂ)⁻¹) |>.mul htend
  have hconst_ev : ∀ᶠ M in atTop,
      (2 * π : ℂ)⁻¹ * ∫ θ, S_val M θ * Complex.exp (n * (r - Complex.I * θ)) ∂μ = 2 * (a n : ℂ) := by
    filter_upwards [eventually_ge_atTop M₀] with M hM
    rw [← intervalIntegral.integral_of_le hle]
    exact (h_coeff M hM).symm
  rw [intervalIntegral.integral_of_le hle]
  exact (tendsto_nhds_unique (htend'.congr' hconst_ev) tendsto_const_nhds).symm

/-! ### Step 3: Exact Modular Transformation of `B_an` via `ModularForm.eta` -/

lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.log z / 2) = Complex.log z by push_cast; ring,
      Complex.exp_log hz]

lemma complex_sqrt_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (Complex.sqrt z).im := by
  rw [Complex.sqrt_eq_real_add_ite]
  have him0 : 0 ≤ z.im := hz.le
  simp only [him0, ↓reduceIte, Complex.add_im, Complex.ofReal_im, one_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_zero, add_zero, zero_add, mul_one]
  refine Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ?_) two_pos)
  have hsq : z.re ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    nlinarith [sq_pos_of_pos hz]
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; simp [h] at hz)
  nlinarith [sq_nonneg z.re, sq_nonneg ‖z‖]

lemma complex_sqrt_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.sqrt (2 * τ) = (Real.sqrt 2 : ℂ) * Complex.sqrt τ := by
  have hsq : Complex.sqrt (2 * τ) ^ 2 = ((Real.sqrt 2 : ℂ) * Complex.sqrt τ) ^ 2 := by
    rw [complex_sq_sqrt, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num),
      complex_sq_sqrt]
    push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have h1 : 0 < (Complex.sqrt (2 * τ)).im := complex_sqrt_im_pos (by simpa using mul_pos two_pos hτ)
    have h2 : 0 < (Complex.sqrt τ).im := complex_sqrt_im_pos hτ
    have h3 : (Complex.sqrt (2 * τ)).im = -(Real.sqrt 2 * (Complex.sqrt τ).im) := by
      rw [h]; simp
    have hpos : 0 < Real.sqrt 2 * (Complex.sqrt τ).im :=
      mul_pos (Real.sqrt_pos.mpr two_pos) h2
    linarith

lemma eta_eq_cexp_mul_qProd (z : ℂ) :
    ModularForm.eta z =
      Complex.exp (2 * π * Complex.I * z / 24) * qProd (Complex.exp (2 * π * Complex.I * z)) := by
  unfold ModularForm.eta qProd
  congr 1
  refine tprod_congr fun n => ?_
  rw [ModularForm.eta_q_eq_pow]

lemma B_an_exp_neg_eq {w : ℂ} (hw : 0 < w.re) :
    B_an (Complex.exp (-w)) =
      (w / (π * (Real.sqrt 2 : ℂ))) * Complex.exp (π ^ 2 / (4 * w) - w / 8) *
        (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  let τ : ℂ := Complex.I * w / (2 * π)
  have hτ_im : 0 < τ.im := by
    have h : τ.im = w.re / (2 * π) := by
      simp only [τ, div_eq_mul_inv]
      rw [show (2 * (π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.mul_im, Complex.I_re, Complex.I_im, div_eq_mul_inv]
    rw [h]
    exact div_pos hw (by positivity)
  have h2τ_im : 0 < (2 * τ).im := by
    simpa using mul_pos two_pos hτ_im
  have hq1 : 2 * π * Complex.I * τ = -w := by
    simp only [τ]
    have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [h2pi]
    rw [Complex.I_sq]
  have hq2 : 2 * π * Complex.I * (2 * τ) = -2 * w := by
    rw [show 2 * π * Complex.I * (2 * τ) = 2 * (2 * π * Complex.I * τ) by ring, hq1]
    ring
  have heta1 : ModularForm.eta τ = Complex.exp (-w / 24) * qProd (Complex.exp (-w)) := by
    rw [eta_eq_cexp_mul_qProd τ, hq1]
  have heta2 : ModularForm.eta (2 * τ) =
      Complex.exp (-w / 12) * qProd (Complex.exp (-w) ^ 2) := by
    rw [eta_eq_cexp_mul_qProd (2 * τ), hq2, ← Complex.exp_nat_mul]
    congr 2
    · ring
    · push_cast; ring
  have hB_eta : B_an (Complex.exp (-w)) =
      Complex.exp (-w / 8) * (ModularForm.eta τ * ModularForm.eta (2 * τ))⁻¹ := by
    have hne_exp : Complex.exp (-w / 8) ≠ 0 := Complex.exp_ne_zero _
    have hmul : ModularForm.eta τ * ModularForm.eta (2 * τ) =
        Complex.exp (-w / 8) * (qProd (Complex.exp (-w)) * qProd (Complex.exp (-w) ^ 2)) := by
      rw [heta1, heta2]
      have hexp : Complex.exp (-w / 24) * Complex.exp (-w / 12) = Complex.exp (-w / 8) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-w / 24) * qProd (Complex.exp (-w)) *
            (Complex.exp (-w / 12) * qProd (Complex.exp (-w) ^ 2))
          = (Complex.exp (-w / 24) * Complex.exp (-w / 12)) *
            (qProd (Complex.exp (-w)) * qProd (Complex.exp (-w) ^ 2)) := by ring
        _ = Complex.exp (-w / 8) *
            (qProd (Complex.exp (-w)) * qProd (Complex.exp (-w) ^ 2)) := by rw [hexp]
    unfold B_an
    rw [hmul]
    field_simp [hne_exp]
  have hS1 : ModularForm.eta (-1 / τ) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) :=
    ModularForm.eta_comp_eq_csqrt_I_inv hτ_im
  have hS2 : ModularForm.eta (-1 / (2 * τ)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (2 * τ) * ModularForm.eta (2 * τ)) :=
    ModularForm.eta_comp_eq_csqrt_I_inv h2τ_im
  have hτ_ne : τ ≠ 0 := by intro h; simp [h] at hτ_im
  have hS1_im : 0 < (-1 / τ).im := by
    have := (⟨τ, hτ_im⟩ : UpperHalfPlane).im_inv_neg_coe_pos
    simpa [neg_div, inv_neg] using this
  have hS2_im : 0 < (-1 / (2 * τ)).im := by
    have := (⟨2 * τ, h2τ_im⟩ : UpperHalfPlane).im_inv_neg_coe_pos
    simpa [neg_div, inv_neg] using this
  have hqS1 : 2 * π * Complex.I * (-1 / τ) = -4 * π ^ 2 / w := by
    simp only [τ]
    have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    calc 2 * π * Complex.I * (-1 / (Complex.I * w / (2 * π)))
        = -(4 * π ^ 2 * Complex.I) / (Complex.I * w) := by field_simp [h2pi, hw0, Complex.I_ne_zero]; ring
      _ = -4 * π ^ 2 / w := by field_simp [hw0, Complex.I_ne_zero]
  have hqS2 : 2 * π * Complex.I * (-1 / (2 * τ)) = -2 * π ^ 2 / w := by
    rw [show 2 * π * Complex.I * (-1 / (2 * τ)) = (2 * π * Complex.I * (-1 / τ)) / 2 by ring, hqS1]
    ring
  have hetaS_prod : ModularForm.eta (-1 / τ) * ModularForm.eta (-1 / (2 * τ)) =
      Complex.exp (-π ^ 2 / (4 * w)) *
        (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w))) := by
    rw [eta_eq_cexp_mul_qProd (-1 / τ), eta_eq_cexp_mul_qProd (-1 / (2 * τ)), hqS1, hqS2]
    have hexp : Complex.exp ((-4 * π ^ 2 / w) / 24) * Complex.exp ((-2 * π ^ 2 / w) / 24) =
        Complex.exp (-π ^ 2 / (4 * w)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp ((-4 * π ^ 2 / w) / 24) * qProd (Complex.exp (-4 * π ^ 2 / w)) *
          (Complex.exp ((-2 * π ^ 2 / w) / 24) * qProd (Complex.exp (-2 * π ^ 2 / w)))
        = (Complex.exp ((-4 * π ^ 2 / w) / 24) * Complex.exp ((-2 * π ^ 2 / w) / 24)) *
          (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w))) := by ring
      _ = Complex.exp (-π ^ 2 / (4 * w)) *
          (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w))) := by rw [hexp]
  have hpre : ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt τ) *
      ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (2 * τ)) = w / (π * (Real.sqrt 2 : ℂ)) := by
    rw [complex_sqrt_two_mul hτ_im]
    have hI2 : Complex.sqrt Complex.I * Complex.sqrt Complex.I = Complex.I := by
      rw [← sq, complex_sq_sqrt]
    have hτ2 : Complex.sqrt τ * Complex.sqrt τ = τ := by
      rw [← sq, complex_sq_sqrt]
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      simp [Real.sqrt_ne_zero'.mpr two_pos]
    have hr2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc ((Complex.sqrt Complex.I)⁻¹ * Complex.sqrt τ) *
          ((Complex.sqrt Complex.I)⁻¹ * ((Real.sqrt 2 : ℂ) * Complex.sqrt τ))
        = (Complex.sqrt Complex.I * Complex.sqrt Complex.I)⁻¹ *
          ((Real.sqrt 2 : ℂ) * (Complex.sqrt τ * Complex.sqrt τ)) := by
            rw [mul_inv]; ring
      _ = Complex.I⁻¹ * ((Real.sqrt 2 : ℂ) * (Complex.I * w / (2 * π))) := by
            rw [hI2, hτ2]
      _ = ((Real.sqrt 2 : ℂ) / (2 * π)) * w * (Complex.I⁻¹ * Complex.I) := by ring
      _ = w / (π * (Real.sqrt 2 : ℂ)) := by
            rw [inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
            field_simp [hsqrt2, show (π : ℂ) ≠ 0 by simp [Real.pi_ne_zero]]
            exact hr2sq
  have hprod_S : ModularForm.eta (-1 / τ) * ModularForm.eta (-1 / (2 * τ)) =
      (w / (π * (Real.sqrt 2 : ℂ))) * (ModularForm.eta τ * ModularForm.eta (2 * τ)) := by
    rw [hS1, hS2, ← hpre]
    ring
  have hne_eta1 : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ_im
  have hne_eta2 : ModularForm.eta (2 * τ) ≠ 0 := ModularForm.eta_ne_zero h2τ_im
  have hne_pre : w / (π * (Real.sqrt 2 : ℂ)) ≠ 0 := by
    refine div_ne_zero hw0 (mul_ne_zero ?_ ?_)
    · simp [Real.pi_ne_zero]
    · simp [Real.sqrt_ne_zero'.mpr two_pos]
  have hinv_eta : (ModularForm.eta τ * ModularForm.eta (2 * τ))⁻¹ =
      (w / (π * (Real.sqrt 2 : ℂ))) *
        (ModularForm.eta (-1 / τ) * ModularForm.eta (-1 / (2 * τ)))⁻¹ := by
    rw [hprod_S]
    field_simp [hne_pre]
  rw [hB_eta, hinv_eta, hetaS_prod, mul_inv, ← Complex.exp_neg,
    show -(-π ^ 2 / (4 * w)) = π ^ 2 / (4 * w) by ring]
  have hexp_comb : Complex.exp (-w / 8) * Complex.exp (π ^ 2 / (4 * w)) =
      Complex.exp (π ^ 2 / (4 * w) - w / 8) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (-w / 8) * ((w / (π * (Real.sqrt 2 : ℂ))) *
        (Complex.exp (π ^ 2 / (4 * w)) *
          (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹))
      = (w / (π * (Real.sqrt 2 : ℂ))) * (Complex.exp (-w / 8) * Complex.exp (π ^ 2 / (4 * w))) *
          (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ := by ring
    _ = _ := by rw [hexp_comb]

lemma norm_qProd_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖qProd z - 1‖ ≤ 6 * ‖z‖ := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  let p : ℕ → ℂ := fun N => ∏ k ∈ Finset.range N, (1 - z ^ (k + 1))
  have hp_bound : ∀ N : ℕ, ‖p N‖ ≤ 3 := by
    intro N
    have hnorm : ‖p N‖ ≤ ∏ k ∈ Finset.range N, Real.exp (‖z‖ ^ (k + 1)) := by
      unfold p
      rw [norm_prod]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
      calc ‖1 - z ^ (k + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖z ^ (k + 1)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ (k + 1) + 1 := by simp [norm_pow, add_comm]
        _ ≤ Real.exp (‖z‖ ^ (k + 1)) := Real.add_one_le_exp _
    have hsum : ∑ k ∈ Finset.range N, ‖z‖ ^ (k + 1) ≤ 1 := by
      have hfac : ∑ k ∈ Finset.range N, ‖z‖ ^ (k + 1) = ‖z‖ * ∑ k ∈ Finset.range N, ‖z‖ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
      have hgeom : ∑ k ∈ Finset.range N, ‖z‖ ^ k ≤ 2 := by
        have hgs := geom_sum_mul ‖z‖ N
        have hpos : 0 < 1 - ‖z‖ := by linarith
        have hle1 : (∑ k ∈ Finset.range N, ‖z‖ ^ k) * (1 - ‖z‖) ≤ 1 := by
          have : ‖z‖ ^ N - 1 = -(1 - ‖z‖ ^ N) := by ring
          nlinarith [pow_nonneg (norm_nonneg z) N]
        nlinarith
      rw [hfac]
      nlinarith [norm_nonneg z]
    calc ‖p N‖
        ≤ ∏ k ∈ Finset.range N, Real.exp (‖z‖ ^ (k + 1)) := hnorm
      _ = Real.exp (∑ k ∈ Finset.range N, ‖z‖ ^ (k + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsum
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hp_tele : ∀ N : ℕ, p N - 1 = ∑ k ∈ Finset.range N, p k * (-z ^ (k + 1)) := by
    intro N
    induction N with
    | zero => simp [p]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsucc : p (N + 1) = p N * (1 - z ^ (N + 1)) := Finset.prod_range_succ _ N
      rw [hsucc]
      ring
  have hp_sub : ∀ N : ℕ, ‖p N - 1‖ ≤ 6 * ‖z‖ := by
    intro N
    rw [hp_tele N]
    have h1 : ‖∑ k ∈ Finset.range N, p k * (-z ^ (k + 1))‖ ≤
        ∑ k ∈ Finset.range N, 3 * ‖z‖ ^ (k + 1) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_neg, norm_pow]
      exact mul_le_mul_of_nonneg_right (hp_bound k) (pow_nonneg (norm_nonneg z) _)
    have h2 : ∑ k ∈ Finset.range N, 3 * ‖z‖ ^ (k + 1) =
        3 * ‖z‖ * ∑ k ∈ Finset.range N, ‖z‖ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']; ring
    have hgeom : ∑ k ∈ Finset.range N, ‖z‖ ^ k ≤ 2 := by
      have hgs := geom_sum_mul ‖z‖ N
      have hpos : 0 < 1 - ‖z‖ := by linarith
      have hle1 : (∑ k ∈ Finset.range N, ‖z‖ ^ k) * (1 - ‖z‖) ≤ 1 := by
        have : ‖z‖ ^ N - 1 = -(1 - ‖z‖ ^ N) := by ring
        nlinarith [pow_nonneg (norm_nonneg z) N]
      nlinarith
    calc ‖∑ k ∈ Finset.range N, p k * (-z ^ (k + 1))‖
        ≤ 3 * ‖z‖ * ∑ k ∈ Finset.range N, ‖z‖ ^ k := h1.trans_eq h2
      _ ≤ 3 * ‖z‖ * 2 := by gcongr
      _ = 6 * ‖z‖ := by ring
  have hm : Multipliable fun k : ℕ => 1 - z ^ (k + 1) := by
    have hs : Summable fun k : ℕ => ‖-z ^ (k + 1)‖ := by
      simp_rw [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg z) hz1)
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs
  have hten : Tendsto (fun N : ℕ => ‖p N - 1‖) atTop (𝓝 ‖qProd z - 1‖) := by
    exact ((hm.tendsto_prod_tprod_nat.sub tendsto_const_nhds).norm)
  exact le_of_tendsto hten (Filter.Eventually.of_forall hp_sub)

lemma B_an_major_arc {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) (hθ : |θ| ≤ r) :
    let w : ℂ := (r : ℂ) - Complex.I * θ
    ‖Complex.exp (-w / 8) *
      (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ - 1‖ ≤
      20 * r := by
  intro w
  have hw_re : w.re = r := by simp [w]
  have hw_norm : ‖w‖ ≤ 2 * r := by
    have hsq : ‖w‖ ^ 2 = r ^ 2 + θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [w, sq]
    have hle : r ^ 2 + θ ^ 2 ≤ (2 * r) ^ 2 := by
      have : θ ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hr0] using hθ)
      nlinarith
    nlinarith [norm_nonneg w]
  have hre_inv : 1 / (2 * r) ≤ (1 / w).re := by
    have hw_ne : w ≠ 0 := by intro h; simp [h] at hw_re; linarith
    have hnormsq : Complex.normSq w = r ^ 2 + θ ^ 2 := by
      rw [Complex.normSq_apply]; simp [w, sq]
    have hre_eq : (1 / w).re = r / (r ^ 2 + θ ^ 2) := by
      rw [one_div, Complex.inv_re, hw_re, hnormsq]
    have hden_le : r ^ 2 + θ ^ 2 ≤ 2 * r ^ 2 := by
      have : θ ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hr0] using hθ)
      linarith
    have hden_pos : 0 < r ^ 2 + θ ^ 2 := by positivity
    rw [hre_eq, div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  let z2 : ℂ := Complex.exp (-2 * π ^ 2 / w)
  let z1 : ℂ := Complex.exp (-4 * π ^ 2 / w)
  have hz1_eq : z1 = z2 ^ 2 := by
    simp only [z1, z2, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hz2_bound : ‖z2‖ ≤ Real.exp (-π ^ 2 / r) := by
    simp only [z2, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-2 * π ^ 2 / w).re = -2 * π ^ 2 * (1 / w).re := by
      rw [show -2 * π ^ 2 / w = ((-2 * π ^ 2 : ℝ) : ℂ) * (1 / w) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [hre]
    have hmul : -2 * π ^ 2 * (1 / w).re ≤ -2 * π ^ 2 * (1 / (2 * r)) :=
      mul_le_mul_of_nonpos_left hre_inv (by nlinarith [sq_nonneg π])
    have heq : -2 * π ^ 2 * (1 / (2 * r)) = -π ^ 2 / r := by field_simp
    linarith
  have hexp_r : Real.exp (-π ^ 2 / r) ≤ r / 48 := by
    have hpos : 0 ≤ π ^ 2 / r := by positivity
    have hpow := Real.pow_div_factorial_le_exp (π ^ 2 / r) hpos 2
    have hpi2 : (9 : ℝ) ≤ π ^ 2 := by
      have h3 : (3 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
      nlinarith
    have hpi4 : (81 : ℝ) ≤ π ^ 4 := by nlinarith
    have hinv : Real.exp (-π ^ 2 / r) ≤ 2 * r ^ 2 / π ^ 4 := by
      rw [show -π ^ 2 / r = -(π ^ 2 / r) by ring, Real.exp_neg]
      have hpow' : (π ^ 2 / r) ^ 2 / 2 ≤ Real.exp (π ^ 2 / r) := by simpa using hpow
      have hlhs_pos : 0 < (π ^ 2 / r) ^ 2 / 2 := by positivity
      calc (Real.exp (π ^ 2 / r))⁻¹
          ≤ ((π ^ 2 / r) ^ 2 / 2)⁻¹ := inv_anti₀ hlhs_pos hpow'
        _ = 2 * r ^ 2 / π ^ 4 := by field_simp
    have hle : 2 * r ^ 2 / π ^ 4 ≤ r / 48 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hinv.trans hle
  have hz2_le : ‖z2‖ ≤ r / 48 := hz2_bound.trans hexp_r
  have hz2_half : ‖z2‖ ≤ 1 / 2 := hz2_le.trans (by linarith)
  have hz1_le : ‖z1‖ ≤ ‖z2‖ := by
    rw [hz1_eq, norm_pow, sq]
    exact mul_le_of_le_one_right (norm_nonneg _) (hz2_half.trans (by norm_num))
  have hz1_half : ‖z1‖ ≤ 1 / 2 := hz1_le.trans hz2_half
  have hq1_sub : ‖qProd z1 - 1‖ ≤ 6 * ‖z2‖ := (norm_qProd_sub_one_le hz1_half).trans (by linarith)
  have hq2_sub : ‖qProd z2 - 1‖ ≤ 6 * ‖z2‖ := norm_qProd_sub_one_le hz2_half
  have hq2_norm : ‖qProd z2‖ ≤ 3 := by
    have h := norm_sub_le (qProd z2 - 1) (-1)
    have : ‖qProd z2‖ ≤ ‖qProd z2 - 1‖ + 1 := by
      calc ‖qProd z2‖ = ‖(qProd z2 - 1) + 1‖ := by ring_nf
        _ ≤ ‖qProd z2 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖qProd z2 - 1‖ + 1 := by simp
    linarith
  let E : ℂ := qProd z1 * qProd z2
  have hE_sub : ‖E - 1‖ ≤ 24 * ‖z2‖ := by
    have hid : E - 1 = (qProd z1 - 1) * qProd z2 + (qProd z2 - 1) := by
      simp only [E]; ring
    rw [hid]
    calc ‖(qProd z1 - 1) * qProd z2 + (qProd z2 - 1)‖
        ≤ ‖(qProd z1 - 1) * qProd z2‖ + ‖qProd z2 - 1‖ := norm_add_le _ _
      _ = ‖qProd z1 - 1‖ * ‖qProd z2‖ + ‖qProd z2 - 1‖ := by rw [norm_mul]
      _ ≤ (6 * ‖z2‖) * 3 + 6 * ‖z2‖ := by gcongr
      _ = 24 * ‖z2‖ := by ring
  have hE_half : ‖E - 1‖ ≤ 1 / 2 := hE_sub.trans (by linarith)
  have hE_ge : 1 / 2 ≤ ‖E‖ := by
    have h := norm_sub_norm_le 1 E
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hE_inv_sub : ‖E⁻¹ - 1‖ ≤ 48 * ‖z2‖ := by
    have hE_ne : E ≠ 0 := by intro h; simp [h] at hE_ge; linarith
    have hid : E⁻¹ - 1 = (1 - E) * E⁻¹ := by field_simp [hE_ne]
    rw [hid, norm_mul, norm_inv, norm_sub_rev]
    have hinv : ‖E‖⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    calc ‖E - 1‖ * ‖E‖⁻¹ ≤ ‖E - 1‖ * 2 := by gcongr
      _ ≤ (24 * ‖z2‖) * 2 := by gcongr
      _ = 48 * ‖z2‖ := by ring
  have hE_inv_r : ‖E⁻¹ - 1‖ ≤ r := hE_inv_sub.trans (by linarith)
  have hE_inv_norm : ‖E⁻¹‖ ≤ 2 := by
    have : ‖E⁻¹‖ ≤ ‖E⁻¹ - 1‖ + 1 := by
      calc ‖E⁻¹‖ = ‖(E⁻¹ - 1) + 1‖ := by ring_nf
        _ ≤ ‖E⁻¹ - 1‖ + 1 := by simpa using norm_add_le (E⁻¹ - 1) 1
    linarith
  have hw8_norm : ‖-w / 8‖ ≤ r / 4 := by
    rw [neg_div, norm_neg, norm_div, Complex.norm_ofNat]
    linarith
  have hexp_w_sub : ‖Complex.exp (-w / 8) - 1‖ ≤ r / 2 := by
    have h := Complex.norm_exp_sub_one_le (hw8_norm.trans (by linarith))
    linarith
  have hfinal_id : Complex.exp (-w / 8) * E⁻¹ - 1 =
      (Complex.exp (-w / 8) - 1) * E⁻¹ + (E⁻¹ - 1) := by ring
  change ‖Complex.exp (-w / 8) * E⁻¹ - 1‖ ≤ 20 * r
  rw [hfinal_id]
  calc ‖(Complex.exp (-w / 8) - 1) * E⁻¹ + (E⁻¹ - 1)‖
      ≤ ‖(Complex.exp (-w / 8) - 1) * E⁻¹‖ + ‖E⁻¹ - 1‖ := norm_add_le _ _
    _ = ‖Complex.exp (-w / 8) - 1‖ * ‖E⁻¹‖ + ‖E⁻¹ - 1‖ := by rw [norm_mul]
    _ ≤ (r / 2) * 2 + r := by gcongr
    _ = 2 * r := by ring
    _ ≤ 20 * r := by linarith

lemma U_inf_real_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    ‖U_inf (Complex.exp (-r))‖ ≤ 2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r)) := by
  have hB := B_an_exp_neg_eq (w := (r : ℂ)) (by simpa using hr0)
  have hmaj := B_an_major_arc hr0 hr1 (θ := 0) (by simpa using hr0.le)
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hmaj
  have hprod_norm : ‖Complex.exp (-(r : ℂ) / 8) *
      (qProd (Complex.exp (-4 * π ^ 2 / (r : ℂ))) *
        qProd (Complex.exp (-2 * π ^ 2 / (r : ℂ))))⁻¹‖ ≤ 6 := by
    have h1 : ‖Complex.exp (-(r : ℂ) / 8) *
        (qProd (Complex.exp (-4 * π ^ 2 / (r : ℂ))) *
          qProd (Complex.exp (-2 * π ^ 2 / (r : ℂ))))⁻¹‖ ≤
        ‖Complex.exp (-(r : ℂ) / 8) *
          (qProd (Complex.exp (-4 * π ^ 2 / (r : ℂ))) *
            qProd (Complex.exp (-2 * π ^ 2 / (r : ℂ))))⁻¹ - 1‖ + 1 := by
      have := norm_add_le (Complex.exp (-(r : ℂ) / 8) *
        (qProd (Complex.exp (-4 * π ^ 2 / (r : ℂ))) *
          qProd (Complex.exp (-2 * π ^ 2 / (r : ℂ))))⁻¹ - 1) 1
      simpa using this
    linarith
  have hB_norm : ‖B_an (Complex.exp (-r))‖ ≤
      6 * (r / (π * Real.sqrt 2)) * Real.exp (π ^ 2 / (4 * r)) := by
    rw [show (-r : ℂ) = -((r : ℂ)) by simp, hB]
    have h1 : Complex.exp (π ^ 2 / (4 * (r : ℂ)) - (r : ℂ) / 8) =
        Complex.exp (π ^ 2 / (4 * (r : ℂ))) * Complex.exp (-(r : ℂ) / 8) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1]
    have h2 : ((r : ℂ) / (π * (Real.sqrt 2 : ℂ))) *
          (Complex.exp (π ^ 2 / (4 * (r : ℂ))) * Complex.exp (-(r : ℂ) / 8)) *
          (qProd (Complex.exp (-4 * π ^ 2 / (r : ℂ))) *
            qProd (Complex.exp (-2 * π ^ 2 / (r : ℂ))))⁻¹ =
        ((r : ℂ) / (π * (Real.sqrt 2 : ℂ))) * Complex.exp (π ^ 2 / (4 * (r : ℂ))) *
          (Complex.exp (-(r : ℂ) / 8) *
            (qProd (Complex.exp (-4 * π ^ 2 / (r : ℂ))) *
              qProd (Complex.exp (-2 * π ^ 2 / (r : ℂ))))⁻¹) := by ring
    rw [h2, norm_mul, norm_mul, norm_div]
    have hr_norm : ‖(r : ℂ)‖ = r := by simp [hr0.le]
    have hden_norm : ‖(π : ℂ) * (Real.sqrt 2 : ℂ)‖ = π * Real.sqrt 2 := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_norm : ‖Complex.exp (π ^ 2 / (4 * (r : ℂ)))‖ = Real.exp (π ^ 2 / (4 * r)) := by
      rw [Complex.norm_exp]
      have : (π ^ 2 / (4 * (r : ℂ))) = ((π ^ 2 / (4 * r) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hr_norm, hden_norm, hexp_norm]
    calc r / (π * Real.sqrt 2) * Real.exp (π ^ 2 / (4 * r)) *
          ‖Complex.exp (-(r : ℂ) / 8) *
            (qProd (Complex.exp (-4 * π ^ 2 / (r : ℂ))) *
              qProd (Complex.exp (-2 * π ^ 2 / (r : ℂ))))⁻¹‖
        ≤ r / (π * Real.sqrt 2) * Real.exp (π ^ 2 / (4 * r)) * 6 := by gcongr
      _ = 6 * (r / (π * Real.sqrt 2)) * Real.exp (π ^ 2 / (4 * r)) := by ring
  have h1sub : ‖1 - Complex.exp (-r)‖ ≤ r := by
    have hpos : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hreal : 1 - Real.exp (-r) ≤ r := by linarith [Real.add_one_le_exp (-r)]
    have heq : 1 - Complex.exp (-r) = ((1 - Real.exp (-r) : ℝ) : ℂ) := by
      push_cast; simp
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact hreal
  have h6le : 6 / (π * Real.sqrt 2) ≤ 2 := by
    have hpi : 3 < π := Real.pi_gt_three
    have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold U_inf
  rw [norm_mul]
  calc ‖1 - Complex.exp (-r)‖ * ‖B_an (Complex.exp (-r))‖
      ≤ r * (6 * (r / (π * Real.sqrt 2)) * Real.exp (π ^ 2 / (4 * r))) := by
        gcongr
    _ = (6 / (π * Real.sqrt 2)) * r ^ 2 * Real.exp (π ^ 2 / (4 * r)) := by ring
    _ ≤ 2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r)) := by gcongr

/-! ### Step 4: Minor-Arc Decay on `|θ| ∈ [r^(5/4), π]` -/

lemma sin_abs_ge_of_abs_le {x : ℝ} (hx : |x| ≤ π / 2) : 2 / π * |x| ≤ |Real.sin x| := by
  have h := Real.mul_le_sin (abs_nonneg x) hx
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact h.trans (le_abs_self _)
  · have hneg : |x| = -x := abs_of_neg h0
    rw [hneg, Real.sin_neg] at h
    rw [hneg]
    exact h.trans (neg_le_abs _)

lemma dirichlet_cos_sum_eq (θ : ℝ) (N : ℕ) :
    2 * Real.sin (θ / 2) * ∑ m ∈ Finset.range N, Real.cos ((m + 1 : ℕ) * θ) =
      Real.sin ((N + 1 / 2 : ℝ) * θ) - Real.sin (θ / 2) := by
  rw [Finset.mul_sum]
  have hterm : ∀ m : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((m + 1 : ℕ) * θ) =
      Real.sin (((m + 1 : ℕ) + 1 / 2 : ℝ) * θ) - Real.sin (((m : ℕ) + 1 / 2 : ℝ) * θ) := by
    intro m
    have h1 := Real.sin_add (((m + 1 : ℕ) : ℝ) * θ) (θ / 2)
    have h2 := Real.sin_sub (((m + 1 : ℕ) : ℝ) * θ) (θ / 2)
    have ha : (((m + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ / 2 := by ring
    have hb : ((m : ℝ) + 1 / 2) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
    rw [ha, hb, h1, h2]
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun m : ℕ => Real.sin (((m : ℕ) + 1 / 2 : ℝ) * θ)) N]
  simp [← div_eq_inv_mul]

lemma exp_half_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t / 2) ≤ 1 + t := by
  have h1 : 1 - t / 2 ≤ Real.exp (-t / 2) := by linarith [Real.add_one_le_exp (-t / 2)]
  have hpos : 0 < 1 - t / 2 := by linarith
  rw [show t / 2 = -(-t / 2) by ring, Real.exp_neg]
  have hinv : (Real.exp (-t / 2))⁻¹ ≤ (1 - t / 2)⁻¹ := inv_anti₀ hpos h1
  have h2 : (1 - t / 2)⁻¹ ≤ 1 + t := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  exact hinv.trans h2

lemma norm_one_sub_cexp_sq (r θ : ℝ) (m : ℕ) :
    ‖1 - Complex.exp (-r + Complex.I * θ) ^ m‖ ^ 2 =
      (1 - Real.exp (-(m : ℝ) * r)) ^ 2 +
        4 * Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
  rw [← Complex.exp_nat_mul]
  have hz : (m : ℂ) * (-r + Complex.I * θ) = (-(m : ℝ) * r : ℝ) + Complex.I * ((m : ℝ) * θ : ℝ) := by
    push_cast; ring
  rw [hz, Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 - Complex.exp ((-(m : ℝ) * r : ℝ) + Complex.I * ((m : ℝ) * θ : ℝ))).re =
      1 - Real.exp (-(m : ℝ) * r) * Real.cos ((m : ℝ) * θ) := by
    simp [Complex.exp_re]
  have him : (1 - Complex.exp ((-(m : ℝ) * r : ℝ) + Complex.I * ((m : ℝ) * θ : ℝ))).im =
      -(Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ)) := by
    simp [Complex.exp_im]
  rw [hre, him]
  have hcs : Real.cos ((m : ℝ) * θ) ^ 2 + Real.sin ((m : ℝ) * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos2 : Real.cos ((m : ℝ) * θ) = 1 - 2 * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
    have h := Real.cos_two_mul ((m : ℝ) * θ / 2)
    rw [show 2 * ((m : ℝ) * θ / 2) = (m : ℝ) * θ by ring] at h
    have h1 := Real.cos_sq_add_sin_sq ((m : ℝ) * θ / 2)
    linarith
  calc (1 - Real.exp (-(m : ℝ) * r) * Real.cos ((m : ℝ) * θ)) *
          (1 - Real.exp (-(m : ℝ) * r) * Real.cos ((m : ℝ) * θ)) +
        -(Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ)) *
          -(Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ))
      = 1 - 2 * Real.exp (-(m : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
          Real.exp (-(m : ℝ) * r) ^ 2 *
            (Real.cos ((m : ℝ) * θ) ^ 2 + Real.sin ((m : ℝ) * θ) ^ 2) := by ring
    _ = 1 - 2 * Real.exp (-(m : ℝ) * r) * (1 - 2 * Real.sin ((m : ℝ) * θ / 2) ^ 2) +
          Real.exp (-(m : ℝ) * r) ^ 2 * 1 := by rw [hcs, hcos2]
    _ = (1 - Real.exp (-(m : ℝ) * r)) ^ 2 +
          4 * Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by ring

lemma norm_U_an_le_U_inf_mul_prod {r θ : ℝ} (hr0 : 0 < r) {k M : ℕ} (hMk : M ≤ k) :
    ‖U_an k (Complex.exp (-r + Complex.I * θ))‖ ≤
      ‖U_inf (Real.exp (-r) : ℂ)‖ *
        ∏ j ∈ Finset.range M,
          ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) /
            ‖1 - Complex.exp (-r + Complex.I * θ) ^ (j + 2)‖) := by
  let q : ℂ := Complex.exp (-r + Complex.I * θ)
  let x : ℝ := Real.exp (-r)
  have hx0 : 0 < x := Real.exp_pos (-r)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ = x := norm_exp_neg_add_I_mul r θ
  have hq : ‖q‖ < 1 := by rw [hq_norm]; exact hx1
  have hxr : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hx0.le] using hx1
  have hU_inf : ‖U_an k (x : ℂ)‖ ≤ ‖U_inf (x : ℂ)‖ := by
    have h := norm_U_an_le hxr k
    simpa [Real.norm_of_nonneg hx0.le] using h
  have h_pow_eq : ∀ m : ℕ, x ^ m = Real.exp (-(m : ℝ) * r) := fun m => by
    simp only [x, ← Real.exp_nat_mul]
    congr 1; ring
  have hU_eq : ‖U_an k q‖ = ‖U_an k (x : ℂ)‖ *
      ∏ j ∈ Finset.range k,
        (((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) *
          ((1 - x ^ (2 * j + 2)) / ‖1 - q ^ (2 * j + 2)‖)) := by
    unfold U_an
    rw [norm_inv, norm_inv, norm_prod, norm_prod]
    have h_real_prod : ∏ j ∈ Finset.range k,
        ‖(1 - (x : ℂ) ^ (j + 2)) * (1 - (x : ℂ) ^ (2 * j + 2))‖ =
        ∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) * (1 - x ^ (2 * j + 2))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : 1 - (x : ℂ) ^ (j + 2) = ((1 - x ^ (j + 2) : ℝ) : ℂ) := by push_cast; ring
      have h2 : 1 - (x : ℂ) ^ (2 * j + 2) = ((1 - x ^ (2 * j + 2) : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le)),
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le))]
    rw [h_real_prod]
    have hne_q : ∏ j ∈ Finset.range k, ‖(1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2))‖ ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      rw [norm_mul]
      exact mul_ne_zero
        (norm_ne_zero_iff.mpr (one_sub_pow_ne_zero hq (by omega)))
        (norm_ne_zero_iff.mpr (one_sub_pow_ne_zero hq (by omega)))
    have hx_prod_ne : ∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) * (1 - x ^ (2 * j + 2))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
        (sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (by omega))).ne'
        (sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (by omega))).ne'
    have hprod_split : ∏ j ∈ Finset.range k,
        (((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) *
          ((1 - x ^ (2 * j + 2)) / ‖1 - q ^ (2 * j + 2)‖)) =
        (∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) * (1 - x ^ (2 * j + 2)))) *
        (∏ j ∈ Finset.range k, ‖(1 - q ^ (j + 2)) * (1 - q ^ (2 * j + 2))‖)⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [norm_mul]
      ring
    rw [hprod_split]
    field_simp [hx_prod_ne, hne_q]
  have hfac1 : ∀ j : ℕ, (1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖ ≤ 1 := fun j => by
    have hpos : 0 < ‖1 - q ^ (j + 2)‖ :=
      norm_pos_iff.mpr (one_sub_pow_ne_zero hq (by omega))
    rw [div_le_one hpos]
    simpa [hq_norm] using norm_one_sub_pow_ge q (j + 2)
  have hfac2 : ∀ j : ℕ, (1 - x ^ (2 * j + 2)) / ‖1 - q ^ (2 * j + 2)‖ ≤ 1 := fun j => by
    have hpos : 0 < ‖1 - q ^ (2 * j + 2)‖ :=
      norm_pos_iff.mpr (one_sub_pow_ne_zero hq (by omega))
    rw [div_le_one hpos]
    simpa [hq_norm] using norm_one_sub_pow_ge q (2 * j + 2)
  have hfac_nonneg : ∀ m : ℕ, 0 < m → 0 ≤ (1 - x ^ m) / ‖1 - q ^ m‖ := fun m _ =>
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le)) (norm_nonneg _)
  have hdrop2 : ∏ j ∈ Finset.range k,
      (((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) *
        ((1 - x ^ (2 * j + 2)) / ‖1 - q ^ (2 * j + 2)‖)) ≤
      ∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) := by
    refine Finset.prod_le_prod (fun j _ => mul_nonneg (hfac_nonneg _ (by omega)) (hfac_nonneg _ (by omega)))
      (fun j _ => mul_le_of_le_one_right (hfac_nonneg _ (by omega)) (hfac2 j))
  have hdropM : ∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) ≤
      ∏ j ∈ Finset.range M, ((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) := by
    rw [← Finset.prod_range_mul_prod_Ico (fun j => (1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) hMk]
    refine mul_le_of_le_one_right
      (Finset.prod_nonneg fun j _ => hfac_nonneg _ (by omega)) ?_
    exact Finset.prod_le_one (fun j _ => hfac_nonneg _ (by omega)) (fun j _ => hfac1 j)
  have hprod_congr : ∏ j ∈ Finset.range M, ((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) =
      ∏ j ∈ Finset.range M, ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) /
        ‖1 - q ^ (j + 2)‖) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h_pow_eq (j + 2)]
  rw [hU_eq, ← hprod_congr]
  calc ‖U_an k (x : ℂ)‖ *
        ∏ j ∈ Finset.range k,
          (((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) *
            ((1 - x ^ (2 * j + 2)) / ‖1 - q ^ (2 * j + 2)‖))
      ≤ ‖U_inf (x : ℂ)‖ * ∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) := by
        refine mul_le_mul hU_inf hdrop2 (Finset.prod_nonneg fun j _ =>
          mul_nonneg (hfac_nonneg _ (by omega)) (hfac_nonneg _ (by omega))) (norm_nonneg _)
    _ ≤ ‖U_inf (x : ℂ)‖ * ∏ j ∈ Finset.range M, ((1 - x ^ (j + 2)) / ‖1 - q ^ (j + 2)‖) :=
        mul_le_mul_of_nonneg_left hdropM (norm_nonneg _)

lemma norm_P_an_real_le_prod {r : ℝ} (hr0 : 0 < r) (k M : ℕ) :
    ‖P_an k (Real.exp (-r) : ℂ)‖ ≤
      ∏ j ∈ Finset.range M, (1 - Real.exp (-((j + k + 2 : ℕ) : ℝ) * r)) := by
  let x : ℝ := Real.exp (-r)
  have hx0 : 0 < x := Real.exp_pos (-r)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hxr : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hx0.le] using hx1
  have ht : Tendsto (fun N : ℕ =>
      ‖∏ j ∈ Finset.range N, ((1 - (x : ℂ) ^ (j + k + 2)) * (1 - (x : ℂ) ^ (2 * (j + k) + 2)))‖)
      atTop (𝓝 ‖P_an k (x : ℂ)‖) := by
    simpa [P_an] using (multipliable_P_an hxr k).tendsto_prod_tprod_nat.norm
  have h_ev : ∀ᶠ N in atTop,
      ‖∏ j ∈ Finset.range N, ((1 - (x : ℂ) ^ (j + k + 2)) * (1 - (x : ℂ) ^ (2 * (j + k) + 2)))‖ ≤
        ∏ j ∈ Finset.range M, (1 - Real.exp (-((j + k + 2 : ℕ) : ℝ) * r)) := by
    filter_upwards [eventually_ge_atTop M] with N hMN
    have hnorm_eq : ‖∏ j ∈ Finset.range N,
        ((1 - (x : ℂ) ^ (j + k + 2)) * (1 - (x : ℂ) ^ (2 * (j + k) + 2)))‖ =
        ∏ j ∈ Finset.range N, ((1 - x ^ (j + k + 2)) * (1 - x ^ (2 * (j + k) + 2))) := by
      rw [norm_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : 1 - (x : ℂ) ^ (j + k + 2) = ((1 - x ^ (j + k + 2) : ℝ) : ℂ) := by push_cast; ring
      have h2 : 1 - (x : ℂ) ^ (2 * (j + k) + 2) = ((1 - x ^ (2 * (j + k) + 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le)),
        Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le))]
    rw [hnorm_eq]
    have h1 : ∀ m : ℕ, 0 ≤ 1 - x ^ m := fun m => sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le)
    have h2 : ∀ m : ℕ, 1 - x ^ m ≤ 1 := fun m => sub_le_self 1 (pow_nonneg hx0.le m)
    calc ∏ j ∈ Finset.range N, ((1 - x ^ (j + k + 2)) * (1 - x ^ (2 * (j + k) + 2)))
        ≤ ∏ j ∈ Finset.range N, (1 - x ^ (j + k + 2)) :=
          Finset.prod_le_prod (fun j _ => mul_nonneg (h1 _) (h1 _))
            (fun j _ => mul_le_of_le_one_right (h1 _) (h2 _))
      _ = (∏ j ∈ Finset.range M, (1 - x ^ (j + k + 2))) *
          (∏ j ∈ Finset.Ico M N, (1 - x ^ (j + k + 2))) :=
          (Finset.prod_range_mul_prod_Ico _ hMN).symm
      _ ≤ ∏ j ∈ Finset.range M, (1 - x ^ (j + k + 2)) :=
          mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => h1 _)
            (Finset.prod_le_one (fun j _ => h1 _) (fun j _ => h2 _))
      _ = ∏ j ∈ Finset.range M, (1 - Real.exp (-((j + k + 2 : ℕ) : ℝ) * r)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [x, ← Real.exp_nat_mul]
          congr 2; ring
  exact le_of_tendsto ht h_ev

lemma minor_arc_U_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hθ1 : r ^ (5 / 4 : ℝ) ≤ |θ|) (hθ2 : |θ| ≤ π) (k : ℕ) :
    ‖U_an k (Complex.exp (-r + Complex.I * θ))‖ ≤
      ‖U_inf (Real.exp (-r) : ℂ)‖ * Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by
  let q : ℂ := Complex.exp (-r + Complex.I * θ)
  let x : ℝ := Real.exp (-r)
  have hx0 : 0 < x := Real.exp_pos (-r)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq : ‖q‖ < 1 := by rw [norm_exp_neg_add_I_mul]; exact hx1
  have hxr : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hx0.le] using hx1
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi2_ge : (9 : ℝ) ≤ π ^ 2 := by nlinarith
  have hr_lt_one : r < 1 := by linarith
  have hr_half_le_inv : r ^ (-(1 / 2 : ℝ)) ≤ r⁻¹ := by
    rw [show r⁻¹ = r ^ (-1 : ℝ) by rw [Real.rpow_neg hr0.le, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr_lt_one.le (by norm_num)
  let N₂ : ℕ := Nat.floor (1 / (2 * r))
  have hN₂_le : (N₂ : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (by positivity)
  have hN₂_gt : 1 / (2 * r) - 1 < (N₂ : ℝ) := by
    have := Nat.lt_floor_add_one (1 / (2 * r))
    linarith
  have hN₂_ge50 : 50 ≤ N₂ := by
    rw [Nat.le_floor_iff (by positivity)]
    rw [le_div_iff₀ (by positivity)]
    norm_num; linarith
  by_cases hk : k < N₂
  · -- Case 1: k < N₂
    have hU_le_real : ‖U_an k q‖ ≤ ‖U_an k (x : ℂ)‖ := by
      unfold U_an
      rw [norm_inv, norm_inv, norm_prod, norm_prod]
      have h_real_eq : ∏ j ∈ Finset.range k,
          ‖(1 - (x : ℂ) ^ (j + 2)) * (1 - (x : ℂ) ^ (2 * j + 2))‖ =
          ∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) * (1 - x ^ (2 * j + 2))) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : 1 - (x : ℂ) ^ (j + 2) = ((1 - x ^ (j + 2) : ℝ) : ℂ) := by push_cast; ring
        have h2 : 1 - (x : ℂ) ^ (2 * j + 2) = ((1 - x ^ (2 * j + 2) : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, h1, h2, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le)),
          Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le))]
      rw [h_real_eq]
      have h_pos : 0 < ∏ j ∈ Finset.range k, ((1 - x ^ (j + 2)) * (1 - x ^ (2 * j + 2))) := by
        refine Finset.prod_pos fun j _ => mul_pos
          (sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (by omega)))
          (sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (by omega)))
      refine inv_anti₀ h_pos (Finset.prod_le_prod (fun j _ => mul_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le))
        (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le))) fun j _ => ?_)
      rw [norm_mul]
      have hq_norm : ‖q‖ = x := norm_exp_neg_add_I_mul r θ
      refine mul_le_mul ?_ ?_ (sub_nonneg.mpr (pow_le_one₀ hx0.le hx1.le)) (norm_nonneg _)
      · simpa [hq_norm] using norm_one_sub_pow_ge q (j + 2)
      · simpa [hq_norm] using norm_one_sub_pow_ge q (2 * j + 2)
    have hU_eq : ‖U_an k (x : ℂ)‖ = ‖U_inf (x : ℂ)‖ * ‖P_an k (x : ℂ)‖ := by
      rw [U_an_eq_U_inf_mul_P_an hxr k, norm_mul]
    have hP_le := norm_P_an_real_le_prod hr0 k N₂
    have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hfac_le : ∀ j ∈ Finset.range N₂,
        1 - Real.exp (-((j + k + 2 : ℕ) : ℝ) * r) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjkr : ((j + k + 2 : ℕ) : ℝ) * r ≤ 1 := by
        have hjk : ((j + k + 2 : ℕ) : ℝ) ≤ 2 * (N₂ : ℝ) := by
          exact_mod_cast (by omega : j + k + 2 ≤ 2 * N₂)
        calc ((j + k + 2 : ℕ) : ℝ) * r ≤ (2 * (N₂ : ℝ)) * r :=
              mul_le_mul_of_nonneg_right hjk hr0.le
          _ ≤ 2 * (1 / (2 * r)) * r := by gcongr
          _ = 1 := by field_simp
      have hexp_ge : 1 / 3 ≤ Real.exp (-((j + k + 2 : ℕ) : ℝ) * r) := by
        have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (-((j + k + 2 : ℕ) : ℝ) * r) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 1)]
          linarith
        linarith
      have h3 : 1 - (1 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      linarith
    have hprod_le : ∏ j ∈ Finset.range N₂, (1 - Real.exp (-((j + k + 2 : ℕ) : ℝ) * r)) ≤
        Real.exp (-(N₂ : ℝ) / 3) := by
      calc ∏ j ∈ Finset.range N₂, (1 - Real.exp (-((j + k + 2 : ℕ) : ℝ) * r))
          ≤ ∏ _j ∈ Finset.range N₂, Real.exp (-(1 / 3 : ℝ)) := by
            refine Finset.prod_le_prod (fun j _ => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hr0.le))) hfac_le
        _ = (Real.exp (-(1 / 3 : ℝ))) ^ N₂ := by rw [Finset.prod_const, Finset.card_range]
        _ = Real.exp (-(N₂ : ℝ) / 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_cmp : Real.exp (-(N₂ : ℝ) / 3) ≤
        Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hN_ge : 1 / (4 * r) ≤ (N₂ : ℝ) := by
        have h1 : (1 : ℝ) ≤ 1 / (4 * r) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : 1 / (2 * r) - 1 = 1 / (4 * r) + (1 / (4 * r) - 1) := by ring
        linarith
      have h12 : (1 / (24 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ)) ≤ 1 / (12 * r) := by
        have hcoeff : (1 / (24 * π ^ 2) : ℝ) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        calc (1 / (24 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ))
            ≤ (1 / 12 : ℝ) * r⁻¹ := by gcongr
          _ = 1 / (12 * r) := by ring
      have hdiv3 : 1 / (12 * r) = (1 / (4 * r)) / 3 := by ring
      linarith
    calc ‖U_an k q‖ ≤ ‖U_an k (x : ℂ)‖ := hU_le_real
      _ = ‖U_inf (x : ℂ)‖ * ‖P_an k (x : ℂ)‖ := hU_eq
      _ ≤ ‖U_inf (x : ℂ)‖ * ∏ j ∈ Finset.range N₂, (1 - Real.exp (-((j + k + 2 : ℕ) : ℝ) * r)) :=
          mul_le_mul_of_nonneg_left hP_le (norm_nonneg _)
      _ ≤ ‖U_inf (x : ℂ)‖ * Real.exp (-(N₂ : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ ≤ ‖U_inf (x : ℂ)‖ * Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_cmp (norm_nonneg _)
  · push Not at hk
    by_cases hθ_small : |θ| ≤ 8 * π * r
    · -- Case 2: N₂ ≤ k and |θ| ≤ 8 * π * r
      let M₀ : ℕ := Nat.floor (1 / (8 * r))
      let M : ℕ := M₀ - 1
      have hM₀_le : (M₀ : ℝ) ≤ 1 / (8 * r) := Nat.floor_le (by positivity)
      have hM₀_gt : 1 / (8 * r) - 1 < (M₀ : ℝ) := by
        have := Nat.lt_floor_add_one (1 / (8 * r))
        linarith
      have hM₀_ge12 : 12 ≤ M₀ := by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
        norm_num; linarith
      have hM_ge11 : 11 ≤ M := by omega
      have hM₀_le_N₂ : M₀ ≤ N₂ := Nat.floor_mono (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith)
      have hM_le_N₂ : M ≤ N₂ := by omega
      have hMk : M ≤ k := hM_le_N₂.trans hk
      have hM_ge : 1 / (10 * r) ≤ (M : ℝ) := by
        have hcast : (M : ℝ) = (M₀ : ℝ) - 1 := by
          have : 1 ≤ M₀ := by omega
          simp [M, Nat.cast_sub this]
        have h1 : (2 : ℝ) ≤ 1 / (40 * r) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : 1 / (8 * r) - 2 = 1 / (10 * r) + (1 / (40 * r) - 2) := by ring
        linarith
      let t : ℝ := (2 / π ^ 2) * r ^ (1 / 2 : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by
        have hr12 : r ^ (1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one hr0.le hr_lt_one.le (by norm_num)
        have hcoef : 2 / π ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        calc t = 2 / π ^ 2 * r ^ (1 / 2 : ℝ) := rfl
          _ ≤ 1 * 1 := mul_le_mul hcoef hr12 (by positivity) (by norm_num)
          _ = 1 := one_mul 1
      have hbase := norm_U_an_le_U_inf_mul_prod (θ := θ) hr0 hMk
      have hfac_bound : ∀ j ∈ Finset.range M,
          (1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) /
            ‖1 - q ^ (j + 2)‖ ≤ Real.exp (-t / 4) := by
        intro j hj
        rw [Finset.mem_range] at hj
        let m : ℕ := j + 2
        have hm_pos : 0 < m := by omega
        have hm_le_M₀ : m ≤ M₀ := by omega
        have hmr_le : (m : ℝ) * r ≤ 1 / 8 := by
          have hm_le' : (m : ℝ) ≤ M₀ := by exact_mod_cast hm_le_M₀
          calc (m : ℝ) * r ≤ (M₀ : ℝ) * r := mul_le_mul_of_nonneg_right hm_le' hr0.le
            _ ≤ (1 / (8 * r)) * r := mul_le_mul_of_nonneg_right hM₀_le hr0.le
            _ = 1 / 8 := by field_simp
        have hmθ_le : |(m : ℝ) * θ / 2| ≤ π / 2 := by
          rw [abs_div, abs_mul, abs_of_pos (Nat.cast_pos.mpr hm_pos), abs_of_pos (two_pos : (0 : ℝ) < 2)]
          calc (m : ℝ) * |θ| / 2 ≤ (m : ℝ) * (8 * π * r) / 2 := by gcongr
            _ = 4 * π * ((m : ℝ) * r) := by ring
            _ ≤ 4 * π * (1 / 8) := by gcongr
            _ = π / 2 := by ring
        have hsin_ge : (m : ℝ) * |θ| / π ≤ |Real.sin ((m : ℝ) * θ / 2)| := by
          have h := sin_abs_ge_of_abs_le hmθ_le
          rw [abs_div, abs_mul, abs_of_pos (Nat.cast_pos.mpr hm_pos),
            abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
          calc (m : ℝ) * |θ| / π = 2 / π * ((m : ℝ) * |θ| / 2) := by ring
            _ ≤ |Real.sin ((m : ℝ) * θ / 2)| := h
        have hsin_sq : (m : ℝ) ^ 2 * θ ^ 2 / π ^ 2 ≤ Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
          have h1 : ((m : ℝ) * |θ| / π) ^ 2 ≤ |Real.sin ((m : ℝ) * θ / 2)| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsin_ge 2
          simpa [sq_abs, mul_pow, div_pow] using h1
        have hmr_pos : 0 < (m : ℝ) * r := mul_pos (Nat.cast_pos.mpr hm_pos) hr0
        have hexp_ge_half : 1 / 2 ≤ Real.exp (-(m : ℝ) * r) := by
          have := Real.add_one_le_exp (-(m : ℝ) * r)
          linarith
        have h1m_pos : 0 < 1 - Real.exp (-(m : ℝ) * r) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        have h1m_le : 1 - Real.exp (-(m : ℝ) * r) ≤ (m : ℝ) * r := by
          linarith [Real.add_one_le_exp (-(m : ℝ) * r)]
        have h1m_sq : (1 - Real.exp (-(m : ℝ) * r)) ^ 2 ≤ ((m : ℝ) * r) ^ 2 :=
          pow_le_pow_left₀ h1m_pos.le h1m_le 2
        have htheta_sq : r ^ (5 / 2 : ℝ) ≤ θ ^ 2 := by
          have h := pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hθ1 2
          rw [sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le] at h
          norm_num at h
          exact h
        have hratio_sq : 1 + t ≤
            (‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r))) ^ 2 := by
          rw [div_pow, norm_one_sub_cexp_sq r θ m, add_div,
            div_self (pow_ne_zero 2 h1m_pos.ne')]
          have hterm1 : (2 * θ ^ 2) / (π ^ 2 * r ^ 2) ≤
              4 * Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ / 2) ^ 2 /
                (1 - Real.exp (-(m : ℝ) * r)) ^ 2 := by
            have hnum : 2 * ((m : ℝ) ^ 2 * θ ^ 2 / π ^ 2) ≤
                4 * Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
              calc 2 * ((m : ℝ) ^ 2 * θ ^ 2 / π ^ 2)
                  ≤ 2 * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by gcongr
                _ ≤ (4 * Real.exp (-(m : ℝ) * r)) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  linarith
            have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
            have hden : (2 * ((m : ℝ) ^ 2 * θ ^ 2 / π ^ 2)) / ((m : ℝ) * r) ^ 2 =
                (2 * θ ^ 2) / (π ^ 2 * r ^ 2) := by
              field_simp [hm_ne, hr0.ne', Real.pi_ne_zero]
            calc (2 * θ ^ 2) / (π ^ 2 * r ^ 2)
                = (2 * ((m : ℝ) ^ 2 * θ ^ 2 / π ^ 2)) / ((m : ℝ) * r) ^ 2 := hden.symm
              _ ≤ (4 * Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ / 2) ^ 2) /
                  ((m : ℝ) * r) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ (4 * Real.exp (-(m : ℝ) * r) * Real.sin ((m : ℝ) * θ / 2) ^ 2) /
                  (1 - Real.exp (-(m : ℝ) * r)) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1m_pos) h1m_sq
          have hterm2 : t ≤ (2 * θ ^ 2) / (π ^ 2 * r ^ 2) := by
            have hr_eq : r ^ (1 / 2 : ℝ) = r ^ (5 / 2 : ℝ) / r ^ 2 := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr0]
              congr 1; norm_num
            calc t = (2 * r ^ (5 / 2 : ℝ)) / (π ^ 2 * r ^ 2) := by
                  simp only [t, hr_eq]; ring
              _ ≤ (2 * θ ^ 2) / (π ^ 2 * r ^ 2) := by gcongr
          linarith
        have hexp_sq : (Real.exp (t / 4)) ^ 2 ≤
            (‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r))) ^ 2 := by
          have h1 : (Real.exp (t / 4)) ^ 2 = Real.exp (t / 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [h1]
          exact (exp_half_le_one_add ht0 ht1).trans hratio_sq
        have hsqrt_le : Real.exp (t / 4) ≤ ‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r)) := by
          rw [← Real.sqrt_sq (Real.exp_pos _).le,
            ← Real.sqrt_sq (div_nonneg (norm_nonneg (1 - q ^ m)) h1m_pos.le)]
          exact Real.sqrt_le_sqrt hexp_sq
        have hinv := inv_anti₀ (Real.exp_pos (t / 4)) hsqrt_le
        calc (1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖
            = (‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r)))⁻¹ := by rw [inv_div]
          _ ≤ (Real.exp (t / 4))⁻¹ := hinv
          _ = Real.exp (-t / 4) := by rw [← Real.exp_neg]; congr 1; ring
      have hprod_le : ∏ j ∈ Finset.range M,
          ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖) ≤
          Real.exp (-((M : ℝ) * t / 4)) := by
        calc ∏ j ∈ Finset.range M,
              ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖)
            ≤ ∏ _j ∈ Finset.range M, Real.exp (-t / 4) := by
              refine Finset.prod_le_prod (fun j _ => div_nonneg
                (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hr0.le)))
                (norm_nonneg _)) hfac_bound
          _ = (Real.exp (-t / 4)) ^ M := by rw [Finset.prod_const, Finset.card_range]
          _ = Real.exp (-((M : ℝ) * t / 4)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_cmp : Real.exp (-((M : ℝ) * t / 4)) ≤
          Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hpow_mul : r⁻¹ * r ^ (1 / 2 : ℝ) = r ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]
          congr 1; norm_num
        have h1 : (1 / (20 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ)) ≤ (M : ℝ) * t / 4 := by
          calc (1 / (20 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ))
              = (1 / (10 * r)) * t / 4 := by
                simp only [t]
                calc (1 / (20 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ))
                    = (1 / (20 * π ^ 2)) * (r⁻¹ * r ^ (1 / 2 : ℝ)) := by rw [hpow_mul]
                  _ = (1 / (10 * r)) * ((2 / π ^ 2) * r ^ (1 / 2 : ℝ)) / 4 := by ring
            _ ≤ (M : ℝ) * t / 4 := by gcongr
        have h2 : (1 / (24 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ)) ≤
            (1 / (20 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
          gcongr; norm_num
        linarith
      calc ‖U_an k q‖
          ≤ ‖U_inf (x : ℂ)‖ * ∏ j ∈ Finset.range M,
              ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖) := hbase
        _ ≤ ‖U_inf (x : ℂ)‖ * Real.exp (-((M : ℝ) * t / 4)) :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ ≤ ‖U_inf (x : ℂ)‖ * Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_cmp (norm_nonneg _)
    · -- Case 3: N₂ ≤ k and 8 * π * r < |θ| ≤ π
      push Not at hθ_small
      let M : ℕ := N₂ - 1
      have hM_le_N₂ : M ≤ N₂ := Nat.sub_le N₂ 1
      have hMk : M ≤ k := hM_le_N₂.trans hk
      have hM_gt : 1 / (2 * r) - 2 < (M : ℝ) := by
        have h1 : (M : ℝ) = (N₂ : ℝ) - 1 := by
          have : 1 ≤ N₂ := by omega
          simp [M, Nat.cast_sub this]
        linarith
      have hbase := norm_U_an_le_U_inf_mul_prod (θ := θ) hr0 hMk
      have hfac_bound : ∀ j ∈ Finset.range M,
          (1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖ ≤
            Real.exp (-Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 / 4) := by
        intro j hj
        rw [Finset.mem_range] at hj
        let m : ℕ := j + 2
        have hm_pos : 0 < m := by omega
        have hm_le_N₂ : m ≤ N₂ := by omega
        have hmr_le : (m : ℝ) * r ≤ 1 / 2 := by
          have hm_le' : (m : ℝ) ≤ N₂ := by exact_mod_cast hm_le_N₂
          calc (m : ℝ) * r ≤ (N₂ : ℝ) * r := mul_le_mul_of_nonneg_right hm_le' hr0.le
            _ ≤ (1 / (2 * r)) * r := mul_le_mul_of_nonneg_right hN₂_le hr0.le
            _ = 1 / 2 := by field_simp
        have hmr_pos : 0 < (m : ℝ) * r := mul_pos (Nat.cast_pos.mpr hm_pos) hr0
        have hexp_ge_half : 1 / 2 ≤ Real.exp (-(m : ℝ) * r) := by
          linarith [Real.add_one_le_exp (-(m : ℝ) * r)]
        have h1m_pos : 0 < 1 - Real.exp (-(m : ℝ) * r) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        have h1m_le : 1 - Real.exp (-(m : ℝ) * r) ≤ 1 / 2 := by linarith
        have h1m_sq_le : (1 - Real.exp (-(m : ℝ) * r)) ^ 2 ≤ 1 / 4 :=
          calc (1 - Real.exp (-(m : ℝ) * r)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
                pow_le_pow_left₀ h1m_pos.le h1m_le 2
            _ = 1 / 4 := by norm_num
        let tm : ℝ := Real.sin ((m : ℝ) * θ / 2) ^ 2
        have htm0 : 0 ≤ tm := sq_nonneg _
        have htm1 : tm ≤ 1 := Real.sin_sq_le_one _
        have hratio_sq : 1 + tm ≤ (‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r))) ^ 2 := by
          rw [div_pow, norm_one_sub_cexp_sq r θ m, add_div,
            div_self (pow_ne_zero 2 h1m_pos.ne')]
          have hcoeff : 1 ≤ 4 * Real.exp (-(m : ℝ) * r) / (1 - Real.exp (-(m : ℝ) * r)) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos h1m_pos)]
            linarith
          have hmul : tm ≤ 4 * Real.exp (-(m : ℝ) * r) * tm / (1 - Real.exp (-(m : ℝ) * r)) ^ 2 := by
            calc tm = 1 * tm := (one_mul tm).symm
              _ ≤ (4 * Real.exp (-(m : ℝ) * r) / (1 - Real.exp (-(m : ℝ) * r)) ^ 2) * tm :=
                  mul_le_mul_of_nonneg_right hcoeff htm0
              _ = 4 * Real.exp (-(m : ℝ) * r) * tm / (1 - Real.exp (-(m : ℝ) * r)) ^ 2 := by ring
          linarith
        have hexp_sq : (Real.exp (tm / 4)) ^ 2 ≤
            (‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r))) ^ 2 := by
          have h1 : (Real.exp (tm / 4)) ^ 2 = Real.exp (tm / 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [h1]
          exact (exp_half_le_one_add htm0 htm1).trans hratio_sq
        have hsqrt_le : Real.exp (tm / 4) ≤ ‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r)) := by
          rw [← Real.sqrt_sq (Real.exp_pos _).le,
            ← Real.sqrt_sq (div_nonneg (norm_nonneg (1 - q ^ m)) h1m_pos.le)]
          exact Real.sqrt_le_sqrt hexp_sq
        have hinv := inv_anti₀ (Real.exp_pos (tm / 4)) hsqrt_le
        have hcast_m : ((j + 2 : ℕ) : ℝ) = (m : ℝ) := rfl
        rw [hcast_m]
        calc (1 - Real.exp (-(m : ℝ) * r)) / ‖1 - q ^ m‖
            = (‖1 - q ^ m‖ / (1 - Real.exp (-(m : ℝ) * r)))⁻¹ := by rw [inv_div]
          _ ≤ (Real.exp (tm / 4))⁻¹ := hinv
          _ = Real.exp (-tm / 4) := by rw [← Real.exp_neg]; congr 1; ring
      have hprod_le : ∏ j ∈ Finset.range M,
          ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖) ≤
          Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2) := by
        calc ∏ j ∈ Finset.range M,
              ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖)
            ≤ ∏ j ∈ Finset.range M, Real.exp (-Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 / 4) := by
              refine Finset.prod_le_prod (fun j _ => div_nonneg
                (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hr0.le)))
                (norm_nonneg _)) hfac_bound
          _ = Real.exp (∑ j ∈ Finset.range M, (-Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 / 4)) := by
              rw [Real.exp_sum]
          _ = Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      have hsin_half_ge : 8 * r ≤ |Real.sin (θ / 2)| := by
        have hhalf : |θ / 2| ≤ π / 2 := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          linarith
        have h1 := sin_abs_ge_of_abs_le hhalf
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
        have h2 : 8 * r ≤ |θ| / π := by
          rw [le_div_iff₀ Real.pi_pos]
          linarith
        calc 8 * r ≤ |θ| / π := h2
          _ = 2 / π * (|θ| / 2) := by ring
          _ ≤ |Real.sin (θ / 2)| := h1
      have hdir_bound : |∑ m ∈ Finset.range N₂, Real.cos ((m + 1 : ℕ) * θ)| ≤ 1 / (8 * r) := by
        have hsin_pos : 0 < |Real.sin (θ / 2)| := by linarith
        have hdir := congrArg abs (dirichlet_cos_sum_eq θ N₂)
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hdir
        have hnum : |Real.sin ((N₂ + 1 / 2 : ℝ) * θ) - Real.sin (θ / 2)| ≤ 2 := by
          calc |Real.sin ((N₂ + 1 / 2 : ℝ) * θ) - Real.sin (θ / 2)|
              ≤ |Real.sin ((N₂ + 1 / 2 : ℝ) * θ)| + |Real.sin (θ / 2)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            _ = 2 := by norm_num
        have hle1 : 2 * (8 * r) * |∑ m ∈ Finset.range N₂, Real.cos ((m + 1 : ℕ) * θ)| ≤ 2 := by
          calc 2 * (8 * r) * |∑ m ∈ Finset.range N₂, Real.cos ((m + 1 : ℕ) * θ)|
              ≤ 2 * |Real.sin (θ / 2)| * |∑ m ∈ Finset.range N₂, Real.cos ((m + 1 : ℕ) * θ)| := by
                gcongr
            _ = |Real.sin ((N₂ + 1 / 2 : ℝ) * θ) - Real.sin (θ / 2)| := hdir
            _ ≤ 2 := hnum
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hcos_shift : ∑ j ∈ Finset.range M, Real.cos ((j + 2 : ℕ) * θ) =
          (∑ m ∈ Finset.range N₂, Real.cos ((m + 1 : ℕ) * θ)) - Real.cos θ := by
        have hN₂_pos : N₂ = M + 1 := by omega
        rw [hN₂_pos, Finset.sum_range_succ']
        simp only [zero_add, Nat.cast_one, one_mul]
        have hsub : ∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) + 1 : ℕ) * θ) =
            ∑ j ∈ Finset.range M, Real.cos ((j + 2 : ℕ) * θ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj2 : (((j + 1 : ℕ) + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by
            norm_cast
          rw [hj2]
        rw [hsub]
        ring
      have hcos_abs : |∑ j ∈ Finset.range M, Real.cos ((j + 2 : ℕ) * θ)| ≤ 1 / (8 * r) + 1 := by
        rw [hcos_shift]
        calc |(∑ m ∈ Finset.range N₂, Real.cos ((m + 1 : ℕ) * θ)) - Real.cos θ|
            ≤ |∑ m ∈ Finset.range N₂, Real.cos ((m + 1 : ℕ) * θ)| + |Real.cos θ| := abs_sub _ _
          _ ≤ 1 / (8 * r) + 1 := add_le_add hdir_bound (Real.abs_cos_le_one θ)
      have hsin_sum_id : ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 =
          (M : ℝ) / 2 - (1 / 2 : ℝ) * ∑ j ∈ Finset.range M, Real.cos ((j + 2 : ℕ) * θ) := by
        have hterm : ∀ j : ℕ, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 =
            1 / 2 - (1 / 2 : ℝ) * Real.cos ((j + 2 : ℕ) * θ) := fun j => by
          have h := Real.cos_two_mul ((j + 2 : ℕ) * θ / 2)
          rw [show 2 * ((j + 2 : ℕ) * θ / 2) = (j + 2 : ℕ) * θ by ring] at h
          have h1 := Real.cos_sq_add_sin_sq ((j + 2 : ℕ) * θ / 2)
          linarith
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hsin_sum_ge : 1 / (8 * r) ≤ ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 := by
        have hcos_le : ∑ j ∈ Finset.range M, Real.cos ((j + 2 : ℕ) * θ) ≤ 1 / (8 * r) + 1 :=
          (le_abs_self _).trans hcos_abs
        have hr_32 : (3 / 2 : ℝ) ≤ 1 / (16 * r) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have heq : (1 / (2 * r) - 2) / 2 - (1 / 2 : ℝ) * (1 / (8 * r) + 1) =
            1 / (8 * r) + (1 / (16 * r) - 3 / 2) := by ring
        rw [hsin_sum_id]
        linarith
      have hexp_cmp : Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2) ≤
          Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 1 / (32 * r) ≤ (1 / 4 : ℝ) * ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 :=
          calc 1 / (32 * r) = (1 / 4 : ℝ) * (1 / (8 * r)) := by ring
            _ ≤ (1 / 4 : ℝ) * ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hsin_sum_ge (by norm_num)
        have h2 : (1 / (24 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ)) ≤ 1 / (32 * r) := by
          have hcoef : (1 / (24 * π ^ 2) : ℝ) ≤ 1 / 32 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          calc (1 / (24 * π ^ 2) : ℝ) * r ^ (-(1 / 2 : ℝ))
              ≤ (1 / 32 : ℝ) * r⁻¹ := by gcongr
            _ = 1 / (32 * r) := by ring
        linarith
      calc ‖U_an k q‖
          ≤ ‖U_inf (x : ℂ)‖ * ∏ j ∈ Finset.range M,
              ((1 - Real.exp (-((j + 2 : ℕ) : ℝ) * r)) / ‖1 - q ^ (j + 2)‖) := hbase
        _ ≤ ‖U_inf (x : ℂ)‖ *
              Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range M, Real.sin ((j + 2 : ℕ) * θ / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ ≤ ‖U_inf (x : ℂ)‖ * Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_cmp (norm_nonneg _)

lemma minor_arc_U_inf_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hθ1 : r ^ (5 / 4 : ℝ) ≤ |θ|) (hθ2 : |θ| ≤ π) :
    ‖U_inf (Complex.exp (-r + Complex.I * θ))‖ ≤
      ‖U_inf (Real.exp (-r) : ℂ)‖ * Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by
  have hq : ‖Complex.exp (-r + Complex.I * θ)‖ < 1 := by
    rw [norm_exp_neg_add_I_mul]; exact Real.exp_lt_one_iff.mpr (by linarith)
  exact le_of_tendsto (tendsto_U_an_U_inf hq).norm
    (Filter.Eventually.of_forall (minor_arc_U_bound hr0 hr1 hθ1 hθ2))

lemma one_sub_exp_neg_ge_half {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    r / 2 ≤ 1 - Real.exp (-r) := by
  have h1 : 1 - r / 2 ≥ Real.exp (-r) := by
    have hpos : 0 < 1 + r := by linarith
    have hexp : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hinv : Real.exp (-r) ≤ (1 + r)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos hexp
    have h2 : (1 + r)⁻¹ ≤ 1 - r / 2 := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      nlinarith
    exact hinv.trans h2
  linarith

lemma minor_arc_B_an_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hθ1 : r ^ (5 / 4 : ℝ) ≤ |θ|) (hθ2 : |θ| ≤ π) :
    ‖B_an (Complex.exp (-r + Complex.I * θ))‖ ≤
      (2 / r) * ‖U_inf (Real.exp (-r) : ℂ)‖ *
        Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by
  let q : ℂ := Complex.exp (-r + Complex.I * θ)
  have hq : ‖q‖ < 1 := by rw [norm_exp_neg_add_I_mul]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1q_ne : 1 - q ≠ 0 := by simpa using one_sub_pow_ne_zero hq one_pos
  have hB : B_an q = U_inf q / (1 - q) := by
    unfold U_inf
    field_simp [h1q_ne]
  have h1q_ge : r / 2 ≤ ‖1 - q‖ := by
    have h1 : 1 - Real.exp (-r) ≤ ‖1 - q‖ := by
      have h := norm_one_sub_pow_ge q 1
      rw [pow_one, pow_one, norm_exp_neg_add_I_mul] at h
      exact h
    exact (one_sub_exp_neg_ge_half hr0 (by linarith)).trans h1
  have hU := minor_arc_U_inf_bound hr0 hr1 hθ1 hθ2
  rw [hB, norm_div]
  calc ‖U_inf q‖ / ‖1 - q‖
      ≤ (‖U_inf (Real.exp (-r) : ℂ)‖ * Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ)))) / (r / 2) :=
        div_le_div₀ (by positivity) hU (by positivity) h1q_ge
    _ = (2 / r) * ‖U_inf (Real.exp (-r) : ℂ)‖ *
          Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by ring

lemma minor_arc_D_an_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hθ1 : r ^ (5 / 4 : ℝ) ≤ |θ|) (hθ2 : |θ| ≤ π) :
    ‖D_an (Complex.exp (-r + Complex.I * θ))‖ ≤
      (25 / r ^ 3) * ‖U_inf (Real.exp (-r) : ℂ)‖ *
        Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by
  let q : ℂ := Complex.exp (-r + Complex.I * θ)
  have hq : ‖q‖ < 1 := by rw [norm_exp_neg_add_I_mul]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ = Real.exp (-r) := norm_exp_neg_add_I_mul r θ
  let M_u : ℝ := ‖U_inf (Real.exp (-r) : ℂ)‖ * Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ)))
  have hU_k : ∀ k : ℕ, ‖U_an k q‖ ≤ M_u := minor_arc_U_bound hr0 hr1 hθ1 hθ2
  have hdiff_k : ∀ k : ℕ, ‖U_an (k + 1) q - U_an k q‖ ≤
      M_u * (3 * Real.exp (-r) ^ (k + 2)) / (1 - Real.exp (-r)) ^ 2 := by
    intro k
    have hU : U_an (k + 1) q - U_an k q =
        U_an k q * (q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)) /
          ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2))) := by
      have hne : (1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)) ≠ 0 :=
        mul_ne_zero (one_sub_pow_ne_zero hq (by omega)) (one_sub_pow_ne_zero hq (by omega))
      have h1 : U_an (k + 1) q = U_an k q * ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)))⁻¹ := by
        unfold U_an; rw [Finset.prod_range_succ, mul_inv]
      have h2 : U_an k q = U_an k q * ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2))) *
          ((1 - q ^ (k + 2)) * (1 - q ^ (2 * k + 2)))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [h1]; nth_rw 2 [h2]; rw [div_eq_mul_inv]; ring
    rw [hU, norm_div, norm_mul, norm_mul]
    have hnum : ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖ ≤ 3 * Real.exp (-r) ^ (k + 2) := by
      calc ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖
          ≤ ‖q ^ (k + 2) + q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := norm_sub_le _ _
        _ ≤ ‖q ^ (k + 2)‖ + ‖q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := by gcongr; exact norm_add_le _ _
        _ = Real.exp (-r) ^ (k + 2) + Real.exp (-r) ^ (2 * k + 2) + Real.exp (-r) ^ (3 * k + 4) := by
            simp only [norm_pow, hq_norm]
        _ ≤ Real.exp (-r) ^ (k + 2) + Real.exp (-r) ^ (k + 2) + Real.exp (-r) ^ (k + 2) := by
            have hexp1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr0.le)
            have h2 := pow_le_pow_of_le_one (Real.exp_pos _).le hexp1 (by omega : k + 2 ≤ 2 * k + 2)
            have h3 := pow_le_pow_of_le_one (Real.exp_pos _).le hexp1 (by omega : k + 2 ≤ 3 * k + 4)
            linarith
        _ = 3 * Real.exp (-r) ^ (k + 2) := by ring
    have hden_ge : (1 - Real.exp (-r)) ^ 2 ≤ ‖1 - q ^ (k + 2)‖ * ‖1 - q ^ (2 * k + 2)‖ := by
      have hexp1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr0.le)
      have hpos : 0 ≤ 1 - Real.exp (-r) := sub_nonneg.mpr hexp1
      have hd1 : 1 - Real.exp (-r) ≤ ‖1 - q ^ (k + 2)‖ := by
        have hp := pow_le_pow_of_le_one (Real.exp_pos _).le hexp1 (by omega : 1 ≤ k + 2)
        rw [pow_one] at hp
        exact (sub_le_sub_left hp 1).trans (by simpa [hq_norm] using norm_one_sub_pow_ge q (k + 2))
      have hd2 : 1 - Real.exp (-r) ≤ ‖1 - q ^ (2 * k + 2)‖ := by
        have hp := pow_le_pow_of_le_one (Real.exp_pos _).le hexp1 (by omega : 1 ≤ 2 * k + 2)
        rw [pow_one] at hp
        exact (sub_le_sub_left hp 1).trans (by simpa [hq_norm] using norm_one_sub_pow_ge q (2 * k + 2))
      rw [sq]; exact mul_le_mul hd1 hd2 hpos (norm_nonneg _)
    exact div_le_div₀ (by positivity)
      (mul_le_mul (hU_k k) hnum (norm_nonneg _) (by positivity))
      (sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))) hden_ge
  have h1_bound : ‖(1 : ℂ)‖ ≤ M_u := by simpa [U_an] using hU_k 0
  have htsum_bound : ‖∑' k : ℕ, (-1 : ℂ) ^ k * (U_an (k + 1) q - U_an k q)‖ ≤
      M_u * 3 / (1 - Real.exp (-r)) ^ 3 := by
    have hnorm_sum : Summable fun k : ℕ => ‖(-1 : ℂ) ^ k * (U_an (k + 1) q - U_an k q)‖ := by
      refine (summable_norm_U_an_diff hq).congr fun k => ?_
      simp [norm_pow]
    have hbound_sum : Summable fun k : ℕ =>
        (3 * M_u / (1 - Real.exp (-r)) ^ 2) * Real.exp (-r) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hle1 : ‖∑' k : ℕ, (-1 : ℂ) ^ k * (U_an (k + 1) q - U_an k q)‖ ≤
        ∑' k : ℕ, (3 * M_u / (1 - Real.exp (-r)) ^ 2) * Real.exp (-r) ^ k := by
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun k => ?_) hbound_sum)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hpow : Real.exp (-r) ^ (k + 2) ≤ Real.exp (-r) ^ k :=
        pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by omega)
      calc ‖U_an (k + 1) q - U_an k q‖
          ≤ M_u * (3 * Real.exp (-r) ^ (k + 2)) / (1 - Real.exp (-r)) ^ 2 := hdiff_k k
        _ ≤ M_u * (3 * Real.exp (-r) ^ k) / (1 - Real.exp (-r)) ^ 2 := by gcongr
        _ = (3 * M_u / (1 - Real.exp (-r)) ^ 2) * Real.exp (-r) ^ k := by ring
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))] at hle1
    refine hle1.trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_succ]
    ring
  have h1mr : (r / 2) ^ 3 ≤ (1 - Real.exp (-r)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (one_sub_exp_neg_ge_half hr0 (by linarith)) 3
  have h25 : (1 + 3 / (1 - Real.exp (-r)) ^ 3) * M_u ≤ (25 / r ^ 3) * M_u := by
    have h3 : 3 / (1 - Real.exp (-r)) ^ 3 ≤ 24 / r ^ 3 := by
      calc 3 / (1 - Real.exp (-r)) ^ 3 ≤ 3 / (r / 2) ^ 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mr
        _ = 24 / r ^ 3 := by ring
    have h1le : (1 : ℝ) ≤ 1 / r ^ 3 := by
      rw [one_le_div (by positivity)]; nlinarith [sq_nonneg r]
    have hM0 : 0 ≤ M_u := by positivity
    calc (1 + 3 / (1 - Real.exp (-r)) ^ 3) * M_u
        ≤ (1 / r ^ 3 + 24 / r ^ 3) * M_u := by gcongr
      _ = (25 / r ^ 3) * M_u := by ring
  unfold D_an
  calc ‖1 - ∑' k : ℕ, (-1 : ℂ) ^ k * (U_an (k + 1) q - U_an k q)‖
      ≤ ‖(1 : ℂ)‖ + ‖∑' k : ℕ, (-1 : ℂ) ^ k * (U_an (k + 1) q - U_an k q)‖ := norm_sub_le _ _
    _ ≤ M_u + M_u * 3 / (1 - Real.exp (-r)) ^ 3 := add_le_add h1_bound htsum_bound
    _ = (1 + 3 / (1 - Real.exp (-r)) ^ 3) * M_u := by ring
    _ ≤ (25 / r ^ 3) * M_u := h25
    _ = (25 / r ^ 3) * ‖U_inf (Real.exp (-r) : ℂ)‖ *
          Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) := by simp only [M_u]; ring

/-! ### Step 5: Major-Arc Euler-Transform Bound on `H_err` -/

lemma sum_exp_neg_ge_bound {r : ℝ} (hr0 : 0 < r) (M₀ : ℕ) (f : ℕ → ℕ) (S : Finset ℕ)
    (hinj : Set.InjOn f S) (hle : ∀ j ∈ S, M₀ ≤ f j) :
    ∑ j ∈ S, Real.exp (-((f j : ℕ) : ℝ) * r) ≤
      Real.exp (-((M₀ : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) := by
  have hS : ∑ j ∈ S, Real.exp (-((f j : ℕ) : ℝ) * r) =
      ∑ m ∈ S.image f, Real.exp (-((m : ℕ) : ℝ) * r) :=
    (Finset.sum_image (f := fun m : ℕ => Real.exp (-((m : ℕ) : ℝ) * r))
      (fun a ha b hb hab => hinj ha hb hab)).symm
  let N_max : ℕ := (S.image f).sup id
  have hsub : S.image f ⊆ Finset.Icc M₀ N_max := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨j, hj, rfl⟩
    refine Finset.mem_Icc.mpr ⟨hle j hj, ?_⟩
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem f hj)
  have hsum_Icc : ∑ m ∈ S.image f, Real.exp (-((m : ℕ) : ℝ) * r) ≤
      ∑ m ∈ Finset.Icc M₀ N_max, Real.exp (-((m : ℕ) : ℝ) * r) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
  have hIcc_eq : Finset.Icc M₀ N_max = (Finset.range (N_max + 1 - M₀)).image (fun d => M₀ + d) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hm1, hm2⟩
      exact ⟨m - M₀, by omega, by omega⟩
    · rintro ⟨d, hd, rfl⟩
      omega
  have hsum_range : ∑ m ∈ Finset.Icc M₀ N_max, Real.exp (-((m : ℕ) : ℝ) * r) =
      Real.exp (-((M₀ : ℕ) : ℝ) * r) *
        ∑ d ∈ Finset.range (N_max + 1 - M₀), (Real.exp (-r)) ^ d := by
    rw [hIcc_eq, Finset.sum_image (fun a _ b _ hab => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hgeom : ∑ d ∈ Finset.range (N_max + 1 - M₀), (Real.exp (-r)) ^ d ≤ (1 - Real.exp (-r))⁻¹ := by
    have hpos : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hgs := geom_sum_mul (Real.exp (-r)) (N_max + 1 - M₀)
    have hle1 : (∑ d ∈ Finset.range (N_max + 1 - M₀), (Real.exp (-r)) ^ d) * (1 - Real.exp (-r)) ≤ 1 := by
      nlinarith [pow_nonneg (Real.exp_pos (-r)).le (N_max + 1 - M₀)]
    exact ((le_div_iff₀ hpos).mpr hle1).trans_eq (one_div _)
  calc ∑ j ∈ S, Real.exp (-((f j : ℕ) : ℝ) * r)
      = ∑ m ∈ S.image f, Real.exp (-((m : ℕ) : ℝ) * r) := hS
    _ ≤ ∑ m ∈ Finset.Icc M₀ N_max, Real.exp (-((m : ℕ) : ℝ) * r) := hsum_Icc
    _ = Real.exp (-((M₀ : ℕ) : ℝ) * r) *
          ∑ d ∈ Finset.range (N_max + 1 - M₀), (Real.exp (-r)) ^ d := hsum_range
    _ ≤ Real.exp (-((M₀ : ℕ) : ℝ) * r) * (1 - Real.exp (-r))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = Real.exp (-((M₀ : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) := by rw [div_eq_mul_inv]

lemma major_arc_P_an_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000 ^ 4)
    (hθ : |θ| ≤ r ^ (5 / 4 : ℝ)) (k : ℕ) :
    let L : ℕ := Nat.ceil (1 / r)
    let M : ℕ := Nat.floor (π / (3 * r ^ (5 / 4 : ℝ)))
    ‖P_an k (Complex.exp (-r + Complex.I * θ))‖ ≤
      2 * Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r)) := by
  intro L M
  let q : ℂ := Complex.exp (-r + Complex.I * θ)
  have hq_norm : ‖q‖ = Real.exp (-r) := norm_exp_neg_add_I_mul r θ
  have hq : ‖q‖ < 1 := by rw [hq_norm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hr14_le : r ^ (1 / 4 : ℝ) ≤ 1 / 1000 := by
    have hpow : r ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) := by linarith
    have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 1000 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hX_ge : 1000 ≤ r ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hr0.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hr0 _)]
    simpa [one_div] using hr14_le
  have hM_le : (M : ℝ) ≤ π / (3 * r ^ (5 / 4 : ℝ)) := Nat.floor_le (by positivity)
  have hMp1_gt : π / (3 * r ^ (5 / 4 : ℝ)) < ((M + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one (π / (3 * r ^ (5 / 4 : ℝ)))
  have hMp1_r : r ^ (-(1 / 4 : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) * r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have hinv : r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hr0.le _
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr0 _
    calc r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := hinv
      _ = 1 * (r ^ (1 / 4 : ℝ))⁻¹ := (one_mul _).symm
      _ ≤ (π / 3) * (r ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
      _ = π / (3 * r ^ (1 / 4 : ℝ)) := by ring
      _ = (π / (3 * r ^ (5 / 4 : ℝ))) * r := by
          rw [hr54]; field_simp [hr0.ne']
      _ ≤ ((M + 1 : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right hMp1_gt.le hr0.le
  have h1m_ge_half : r / 2 ≤ 1 - Real.exp (-r) := one_sub_exp_neg_ge_half hr0 (by linarith)
  have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg1_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hfac_small : ∀ m : ℕ, 1 ≤ m → m ≤ M → ‖1 - q ^ m‖ ≤ 1 := by
    intro m hm1 hmM
    have hmθ : |(m : ℝ) * θ| ≤ π / 3 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have hm' : (m : ℝ) ≤ M := by exact_mod_cast hmM
      calc (m : ℝ) * |θ| ≤ (M : ℝ) * r ^ (5 / 4 : ℝ) := mul_le_mul hm' hθ (abs_nonneg θ) (Nat.cast_nonneg M)
        _ ≤ (π / (3 * r ^ (5 / 4 : ℝ))) * r ^ (5 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hr0.le _)
        _ = π / 3 := by field_simp [(Real.rpow_pos_of_pos hr0 (5 / 4 : ℝ)).ne']
    have hcos_ge : 1 / 2 ≤ Real.cos ((m : ℝ) * θ) := by
      rw [← Real.cos_abs ((m : ℝ) * θ), ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hmθ
    have hsq_eq : ‖1 - q ^ m‖ ^ 2 =
        1 - 2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
          Real.exp (-((m : ℕ) : ℝ) * r) ^ 2 := by
      have hqm : q ^ m = Complex.exp (-((m : ℕ) : ℝ) * r + Complex.I * ((m : ℝ) * θ)) := by
        simp only [q, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hqm, Complex.sq_norm, Complex.normSq_apply]
      have hre : (1 - Complex.exp (-((m : ℕ) : ℝ) * r + Complex.I * ((m : ℝ) * θ))).re =
          1 - Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) := by
        simp [Complex.exp_re]
      have him : (1 - Complex.exp (-((m : ℕ) : ℝ) * r + Complex.I * ((m : ℝ) * θ))).im =
          -(Real.exp (-((m : ℕ) : ℝ) * r) * Real.sin ((m : ℝ) * θ)) := by
        simp [Complex.exp_im]
      rw [hre, him]
      have hcs := Real.cos_sq_add_sin_sq ((m : ℝ) * θ)
      calc (1 - Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ)) *
              (1 - Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ)) +
            -(Real.exp (-((m : ℕ) : ℝ) * r) * Real.sin ((m : ℝ) * θ)) *
              -(Real.exp (-((m : ℕ) : ℝ) * r) * Real.sin ((m : ℝ) * θ))
          = 1 - 2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
              Real.exp (-((m : ℕ) : ℝ) * r) ^ 2 *
                (Real.cos ((m : ℝ) * θ) ^ 2 + Real.sin ((m : ℝ) * θ) ^ 2) := by ring
        _ = 1 - 2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
              Real.exp (-((m : ℕ) : ℝ) * r) ^ 2 := by rw [hcs, mul_one]
    have hy_pos : 0 < Real.exp (-((m : ℕ) : ℝ) * r) := Real.exp_pos _
    have hy_le : Real.exp (-((m : ℕ) : ℝ) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) hr0.le)
    have hsq_le : ‖1 - q ^ m‖ ^ 2 ≤ 1 := by
      rw [hsq_eq]
      have h1 : Real.exp (-((m : ℕ) : ℝ) * r) ≤
          2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) := by
        nlinarith
      nlinarith
    nlinarith [norm_nonneg (1 - q ^ m)]
  have hfac_mid : ∀ m : ℕ, L ≤ m → m ≤ M →
      ‖1 - q ^ m‖ ≤ Real.exp (-(1 / 4 : ℝ) * Real.exp (-((m : ℕ) : ℝ) * r)) := by
    intro m hmL hmM
    have hmr_ge1 : 1 ≤ ((m : ℕ) : ℝ) * r := by
      have hL_ge : 1 / r ≤ (L : ℝ) := Nat.le_ceil (1 / r)
      have hm_ge : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmL
      calc (1 : ℝ) = (1 / r) * r := by field_simp
        _ ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_right hL_ge hr0.le
        _ ≤ (m : ℝ) * r := mul_le_mul_of_nonneg_right hm_ge hr0.le
    have hy_le_half : Real.exp (-((m : ℕ) : ℝ) * r) ≤ 1 / 2 := by
      have h := Real.exp_le_exp.mpr (by linarith : -((m : ℕ) : ℝ) * r ≤ -1)
      exact h.trans hexp_neg1_le
    have hmθ : |(m : ℝ) * θ| ≤ π / 3 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have hm' : (m : ℝ) ≤ M := by exact_mod_cast hmM
      calc (m : ℝ) * |θ| ≤ (M : ℝ) * r ^ (5 / 4 : ℝ) := mul_le_mul hm' hθ (abs_nonneg θ) (Nat.cast_nonneg M)
        _ ≤ (π / (3 * r ^ (5 / 4 : ℝ))) * r ^ (5 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hr0.le _)
        _ = π / 3 := by field_simp [(Real.rpow_pos_of_pos hr0 (5 / 4 : ℝ)).ne']
    have hcos_ge : 1 / 2 ≤ Real.cos ((m : ℝ) * θ) := by
      rw [← Real.cos_abs ((m : ℝ) * θ), ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hmθ
    have hsq_eq : ‖1 - q ^ m‖ ^ 2 =
        1 - 2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
          Real.exp (-((m : ℕ) : ℝ) * r) ^ 2 := by
      have hqm : q ^ m = Complex.exp (-((m : ℕ) : ℝ) * r + Complex.I * ((m : ℝ) * θ)) := by
        simp only [q, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hqm, Complex.sq_norm, Complex.normSq_apply]
      have hre : (1 - Complex.exp (-((m : ℕ) : ℝ) * r + Complex.I * ((m : ℝ) * θ))).re =
          1 - Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) := by
        simp [Complex.exp_re]
      have him : (1 - Complex.exp (-((m : ℕ) : ℝ) * r + Complex.I * ((m : ℝ) * θ))).im =
          -(Real.exp (-((m : ℕ) : ℝ) * r) * Real.sin ((m : ℝ) * θ)) := by
        simp [Complex.exp_im]
      rw [hre, him]
      have hcs := Real.cos_sq_add_sin_sq ((m : ℝ) * θ)
      calc (1 - Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ)) *
              (1 - Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ)) +
            -(Real.exp (-((m : ℕ) : ℝ) * r) * Real.sin ((m : ℝ) * θ)) *
              -(Real.exp (-((m : ℕ) : ℝ) * r) * Real.sin ((m : ℝ) * θ))
          = 1 - 2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
              Real.exp (-((m : ℕ) : ℝ) * r) ^ 2 *
                (Real.cos ((m : ℝ) * θ) ^ 2 + Real.sin ((m : ℝ) * θ) ^ 2) := by ring
        _ = 1 - 2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
              Real.exp (-((m : ℕ) : ℝ) * r) ^ 2 := by rw [hcs, mul_one]
    have hy_pos : 0 < Real.exp (-((m : ℕ) : ℝ) * r) := Real.exp_pos _
    have hsq_le : ‖1 - q ^ m‖ ^ 2 ≤ Real.exp (-(1 / 2 : ℝ) * Real.exp (-((m : ℕ) : ℝ) * r)) := by
      have h1 : 1 - 2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) +
          Real.exp (-((m : ℕ) : ℝ) * r) ^ 2 ≤
          1 - (1 / 2 : ℝ) * Real.exp (-((m : ℕ) : ℝ) * r) := by
        have hc : Real.exp (-((m : ℕ) : ℝ) * r) ≤
            2 * Real.exp (-((m : ℕ) : ℝ) * r) * Real.cos ((m : ℝ) * θ) := by nlinarith
        nlinarith
      have h2 := Real.add_one_le_exp (-(1 / 2 : ℝ) * Real.exp (-((m : ℕ) : ℝ) * r))
      rw [hsq_eq]
      linarith
    have hexp_sq : Real.exp (-(1 / 2 : ℝ) * Real.exp (-((m : ℕ) : ℝ) * r)) =
        (Real.exp (-(1 / 4 : ℝ) * Real.exp (-((m : ℕ) : ℝ) * r))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_sq] at hsq_le
    rw [← Real.sqrt_sq (norm_nonneg (1 - q ^ m)),
      ← Real.sqrt_sq (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt hsq_le
  have hfac_tail : ∀ m : ℕ, ‖1 - q ^ m‖ ≤ Real.exp (Real.exp (-((m : ℕ) : ℝ) * r)) := fun m => by
    calc ‖1 - q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ m‖ := norm_sub_le _ _
      _ = 1 + Real.exp (-((m : ℕ) : ℝ) * r) := by
          rw [norm_one, norm_pow, hq_norm, ← Real.exp_nat_mul]
          congr 2; ring
      _ ≤ Real.exp (Real.exp (-((m : ℕ) : ℝ) * r)) := by
          linarith [Real.add_one_le_exp (Real.exp (-((m : ℕ) : ℝ) * r))]
  have htail_half : 2 * Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) ≤ 1 / 2 := by
    let X : ℝ := r ^ (-(1 / 4 : ℝ))
    have hX_pos : 0 < X := Real.rpow_pos_of_pos hr0 _
    have hexp_tail : Real.exp (-((M + 1 : ℕ) : ℝ) * r) ≤ Real.exp (-X) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_X : Real.exp (-X) ≤ 120 / X ^ 5 := by
      have hpow := Real.pow_div_factorial_le_exp X hX_pos.le 5
      have hfact : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
      rw [hfact] at hpow
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hX_pos 5), inv_mul_le_iff₀ (Real.exp_pos X)]
      linarith
    have hX4 : X ^ 4 = r⁻¹ := by
      simp only [X, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hr0.le]
      norm_num
      exact Real.rpow_neg_one r
    calc 2 * Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))
        ≤ 2 * Real.exp (-X) / (r / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) h1m_ge_half
      _ = 4 * r⁻¹ * Real.exp (-X) := by ring
      _ ≤ 4 * X ^ 4 * (120 / X ^ 5) := by rw [hX4]; gcongr
      _ = 480 / X := by field_simp [hX_pos.ne']; norm_num
      _ ≤ 480 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX_ge
      _ ≤ 1 / 2 := by norm_num
  have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have ht : Tendsto (fun N : ℕ =>
      ‖∏ j ∈ Finset.range N, ((1 - q ^ (j + k + 2)) * (1 - q ^ (2 * (j + k) + 2)))‖)
      atTop (𝓝 ‖P_an k q‖) := by
    simpa [P_an] using (multipliable_P_an hq k).tendsto_prod_tprod_nat.norm
  have h_ev : ∀ᶠ N in atTop,
      ‖∏ j ∈ Finset.range N, ((1 - q ^ (j + k + 2)) * (1 - q ^ (2 * (j + k) + 2)))‖ ≤
        2 * Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r)) := by
    filter_upwards [eventually_gt_atTop M] with N hMN
    rw [norm_prod]
    simp_rw [norm_mul, Finset.prod_mul_distrib]
    let S1_mid := (Finset.range N).filter (fun j => max (k + 2) L ≤ j + k + 2 ∧ j + k + 2 ≤ M)
    let S1_tail := (Finset.range N).filter (fun j => M < j + k + 2)
    have hprod1 : ∏ j ∈ Finset.range N, ‖1 - q ^ (j + k + 2)‖ ≤
        Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r) +
          Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) := by
      have hpw : ∀ j ∈ Finset.range N, ‖1 - q ^ (j + k + 2)‖ ≤
          (if max (k + 2) L ≤ j + k + 2 ∧ j + k + 2 ≤ M
            then Real.exp (-(1 / 4 : ℝ) * Real.exp (-((j + k + 2 : ℕ) : ℝ) * r)) else 1) *
          (if M < j + k + 2
            then Real.exp (Real.exp (-((j + k + 2 : ℕ) : ℝ) * r)) else 1) := by
        intro j _
        by_cases h1 : max (k + 2) L ≤ j + k + 2 ∧ j + k + 2 ≤ M
        · have h2 : ¬ (M < j + k + 2) := by omega
          simp only [h1, ↓reduceIte, h2, mul_one]
          exact hfac_mid (j + k + 2) (le_trans (le_max_right _ _) h1.1) h1.2
        · by_cases h2 : M < j + k + 2
          · simp only [h1, ↓reduceIte, h2, one_mul]
            exact hfac_tail (j + k + 2)
          · simp only [h1, ↓reduceIte, h2, mul_one]
            exact hfac_small (j + k + 2) (by omega) (by omega)
      have hle_prod := Finset.prod_le_prod (fun j _ => norm_nonneg _) hpw
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter] at hle_prod
      have h_mid_eq : (∏ j ∈ S1_mid, Real.exp (-(1 / 4 : ℝ) * Real.exp (-((j + k + 2 : ℕ) : ℝ) * r))) =
          Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r)) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        congr 2
        have himg : S1_mid.image (fun j => j + k + 2) = Finset.Icc (max (k + 2) L) M := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, S1_mid]
          constructor
          · rintro ⟨j, ⟨_, hm1, hm2⟩, rfl⟩; exact ⟨hm1, hm2⟩
          · rintro ⟨hm1, hm2⟩
            exact ⟨m - (k + 2), ⟨by omega, by omega, by omega⟩, by omega⟩
        rw [← himg, Finset.sum_image (f := fun m : ℕ => Real.exp (-((m : ℕ) : ℝ) * r))
          (fun a _ b _ hab => by omega)]
      have h_tail_le : (∏ j ∈ S1_tail, Real.exp (Real.exp (-((j + k + 2 : ℕ) : ℝ) * r))) ≤
          Real.exp (Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) := by
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        exact sum_exp_neg_ge_bound hr0 (M + 1) (fun j => j + k + 2) S1_tail
          (fun a _ b _ hab => by dsimp at hab; omega) (fun j hj => by
            rw [Finset.mem_filter] at hj; omega)
      calc ∏ j ∈ Finset.range N, ‖1 - q ^ (j + k + 2)‖
          ≤ (∏ j ∈ S1_mid, Real.exp (-(1 / 4 : ℝ) * Real.exp (-((j + k + 2 : ℕ) : ℝ) * r))) *
              (∏ j ∈ S1_tail, Real.exp (Real.exp (-((j + k + 2 : ℕ) : ℝ) * r))) := hle_prod
        _ ≤ Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r)) *
              Real.exp (Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) :=
            mul_le_mul h_mid_eq.le h_tail_le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r) +
              Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) := (Real.exp_add _ _).symm
    let S2_tail := (Finset.range N).filter (fun j => M < 2 * (j + k) + 2)
    have hprod2 : ∏ j ∈ Finset.range N, ‖1 - q ^ (2 * (j + k) + 2)‖ ≤
        Real.exp (Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) := by
      have hpw : ∀ j ∈ Finset.range N, ‖1 - q ^ (2 * (j + k) + 2)‖ ≤
          if M < 2 * (j + k) + 2
            then Real.exp (Real.exp (-((2 * (j + k) + 2 : ℕ) : ℝ) * r)) else 1 := by
        intro j _
        by_cases h2 : M < 2 * (j + k) + 2
        · simp only [h2, ↓reduceIte]
          exact hfac_tail (2 * (j + k) + 2)
        · simp only [h2, ↓reduceIte]
          exact hfac_small (2 * (j + k) + 2) (by omega) (by omega)
      have hle_prod := Finset.prod_le_prod (fun j _ => norm_nonneg _) hpw
      rw [← Finset.prod_filter] at hle_prod
      refine hle_prod.trans ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      exact sum_exp_neg_ge_bound hr0 (M + 1) (fun j => 2 * (j + k) + 2) S2_tail
        (fun a _ b _ hab => by dsimp at hab; omega) (fun j hj => by
          rw [Finset.mem_filter] at hj; omega)
    calc (∏ j ∈ Finset.range N, ‖1 - q ^ (j + k + 2)‖) *
          (∏ j ∈ Finset.range N, ‖1 - q ^ (2 * (j + k) + 2)‖)
        ≤ Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r) +
              Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) *
            Real.exp (Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) :=
          mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * Real.exp (-((M + 1 : ℕ) : ℝ) * r) / (1 - Real.exp (-r))) *
            Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (1 / 2 : ℝ) *
            Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htail_half) (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc (max (k + 2) L) M, Real.exp (-((m : ℕ) : ℝ) * r)) :=
          mul_le_mul_of_nonneg_right hexp_half_le2 (Real.exp_pos _).le
  exact le_of_tendsto ht h_ev

lemma major_arc_P_an_mid_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000 ^ 4)
    (hθ : |θ| ≤ r ^ (5 / 4 : ℝ)) {k : ℕ}
    (hkM : k + 2 ≤ Nat.floor (π / (3 * r ^ (5 / 4 : ℝ))) / 2) :
    ‖P_an k (Complex.exp (-r + Complex.I * θ))‖ ≤
      2 * Real.exp (-Real.exp (-((max (k + 2) (Nat.ceil (1 / r)) : ℕ) : ℝ) * r) / (8 * r)) := by
  let L : ℕ := Nat.ceil (1 / r)
  let M : ℕ := Nat.floor (π / (3 * r ^ (5 / 4 : ℝ)))
  let k₀ : ℕ := max (k + 2) L
  have hr14_le : r ^ (1 / 4 : ℝ) ≤ 1 / 1000 := by
    have hpow : r ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) := by linarith
    have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 1000 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hX_ge : 1000 ≤ r ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hr0.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hr0 _)]
    simpa [one_div] using hr14_le
  have hMp1_gt : π / (3 * r ^ (5 / 4 : ℝ)) < ((M + 1 : ℕ) : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (π / (3 * r ^ (5 / 4 : ℝ)))
  have hMp1_r : r ^ (-(1 / 4 : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) * r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have hinv : r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hr0.le _
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr0 _
    calc r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := hinv
      _ = 1 * (r ^ (1 / 4 : ℝ))⁻¹ := (one_mul _).symm
      _ ≤ (π / 3) * (r ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
      _ = π / (3 * r ^ (1 / 4 : ℝ)) := by ring
      _ = (π / (3 * r ^ (5 / 4 : ℝ))) * r := by
          rw [hr54]; field_simp [hr0.ne']
      _ ≤ ((M + 1 : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right hMp1_gt.le hr0.le
  have hM_r_ge : 999 ≤ (M : ℝ) * r := by
    have : 1000 ≤ ((M : ℝ) + 1) * r := by simpa using hX_ge.trans hMp1_r
    linarith
  have hL_lt : (L : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_r_le : (L : ℝ) * r ≤ 2 := by
    have h1r : (1 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    have hL2 : (L : ℝ) ≤ 2 / r := by
      have h2r_eq : (2 : ℝ) / r = 1 / r + 1 / r := by ring
      linarith
    calc (L : ℝ) * r ≤ (2 / r) * r := mul_le_mul_of_nonneg_right hL2 hr0.le
      _ = 2 := by field_simp
  have hM_ge_999 : 999 ≤ M := by
    have hMr1 : (M : ℝ) * r < (M : ℝ) * 1 := mul_lt_mul_of_pos_left (by linarith) (by
      have : 0 < (M : ℝ) * r := by linarith
      exact pos_of_mul_pos_left this hr0.le)
    exact_mod_cast (by linarith : (999 : ℝ) ≤ M)
  have hL_le_M2 : L ≤ M / 2 := by
    have h1 : (L : ℝ) * r ≤ (M : ℝ) * r / 4 := by linarith
    have h2 : (L : ℝ) ≤ (M : ℝ) / 4 := (mul_le_mul_iff_of_pos_right hr0).mp (by linarith)
    have hM_div : (M : ℝ) / 4 ≤ (M / 2 : ℕ) := by
      have hM2 : M ≤ 2 * (M / 2) + 1 := by omega
      have hcast : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hM2
      have hM_ge : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
      linarith
    exact_mod_cast h2.trans hM_div
  have hk₀_le : k₀ ≤ M / 2 := max_le hkM hL_le_M2
  let D : ℕ := M + 1 - k₀
  have hD_ge : M / 2 ≤ D := by omega
  have hDr_ge1 : 1 ≤ (D : ℝ) * r := by
    have hM2 : M ≤ 2 * (M / 2) + 1 := by omega
    have h1 : (M : ℝ) / 2 - 1 ≤ ((M / 2 : ℕ) : ℝ) := by
      have : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hM2
      linarith
    have hD' : ((M / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
    have hD_cast : (M : ℝ) / 2 - 1 ≤ (D : ℝ) := h1.trans hD'
    calc (1 : ℝ) ≤ ((M : ℝ) / 2 - 1) * r := by linarith
      _ ≤ (D : ℝ) * r := mul_le_mul_of_nonneg_right hD_cast hr0.le
  have hIcc_eq : Finset.Icc k₀ M = (Finset.range D).image (fun d => k₀ + d) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hm1, hm2⟩; exact ⟨m - k₀, by omega, by omega⟩
    · rintro ⟨d, hd, rfl⟩; omega
  have hsum_eq : ∑ m ∈ Finset.Icc k₀ M, Real.exp (-((m : ℕ) : ℝ) * r) =
      Real.exp (-((k₀ : ℕ) : ℝ) * r) * ∑ d ∈ Finset.range D, (Real.exp (-r)) ^ d := by
    rw [hIcc_eq, Finset.sum_image (f := fun m : ℕ => Real.exp (-((m : ℕ) : ℝ) * r))
      (fun a _ b _ hab => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hexp_neg1_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hx_le : (Real.exp (-r)) ^ D ≤ 1 / 2 := by
    rw [← Real.exp_nat_mul]
    have h := Real.exp_le_exp.mpr (by linarith : (D : ℝ) * -r ≤ -1)
    exact h.trans hexp_neg1_le
  have h1m_le_r : 1 - Real.exp (-r) ≤ r := by linarith [Real.add_one_le_exp (-r)]
  have hgeom_ge : 1 / (2 * r) ≤ ∑ d ∈ Finset.range D, (Real.exp (-r)) ^ d := by
    have hgs := geom_sum_mul (Real.exp (-r)) D
    have h1 : 1 / 2 ≤ (∑ d ∈ Finset.range D, (Real.exp (-r)) ^ d) * (1 - Real.exp (-r)) := by
      linarith
    have h2 : (∑ d ∈ Finset.range D, (Real.exp (-r)) ^ d) * (1 - Real.exp (-r)) ≤
        (∑ d ∈ Finset.range D, (Real.exp (-r)) ^ d) * r :=
      mul_le_mul_of_nonneg_left h1m_le_r
        (Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum_ge : Real.exp (-((k₀ : ℕ) : ℝ) * r) / (2 * r) ≤
      ∑ m ∈ Finset.Icc k₀ M, Real.exp (-((m : ℕ) : ℝ) * r) := by
    rw [hsum_eq, div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hgeom_ge (Real.exp_pos _).le
  have hbase := major_arc_P_an_bound hr0 hr1 hθ k
  change ‖P_an k (Complex.exp (-r + Complex.I * θ))‖ ≤
      2 * Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc k₀ M, Real.exp (-((m : ℕ) : ℝ) * r)) at hbase
  have hexp_le : Real.exp (-(1 / 4 : ℝ) * ∑ m ∈ Finset.Icc k₀ M, Real.exp (-((m : ℕ) : ℝ) * r)) ≤
      Real.exp (-Real.exp (-((k₀ : ℕ) : ℝ) * r) / (8 * r)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    have hmul : Real.exp (-((k₀ : ℕ) : ℝ) * r) / (8 * r) =
        (1 / 4 : ℝ) * (Real.exp (-((k₀ : ℕ) : ℝ) * r) / (2 * r)) := by ring
    linarith
  exact hbase.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))

lemma major_arc_second_diff_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hθ : |θ| ≤ r) (k : ℕ) :
    let q : ℂ := Complex.exp (-r + Complex.I * θ)
    ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
      ‖P_an (k + 2) q‖ * (24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
        9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r)) := by
  intro q
  have hq_norm : ‖q‖ = Real.exp (-r) := norm_exp_neg_add_I_mul r θ
  have hq : ‖q‖ < 1 := by rw [hq_norm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h_norm_w : ‖(-r : ℂ) + Complex.I * θ‖ ≤ 2 * r := by
    have hre : ‖(-r : ℂ)‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have him : ‖Complex.I * (θ : ℂ)‖ = |θ| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(-r : ℂ) + Complex.I * θ‖ ≤ ‖(-r : ℂ)‖ + ‖Complex.I * θ‖ := norm_add_le _ _
      _ = r + |θ| := by rw [hre, him]
      _ ≤ 2 * r := by linarith
  have hq_sub1 : ‖q - 1‖ ≤ 4 * r := by
    have hw : ‖(-r : ℂ) + Complex.I * θ‖ ≤ 1 := by linarith
    have h := Complex.norm_exp_sub_one_le hw
    linarith
  have hq_sub2 : ‖q ^ 2 - 1‖ ≤ 8 * r := by
    have hid : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    have hq2 : ‖q + 1‖ ≤ 2 := by
      calc ‖q + 1‖ ≤ ‖q‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith [hq.le]
        _ = 2 := by norm_num
    rw [hid, norm_mul]
    nlinarith [norm_nonneg (q - 1), norm_nonneg (q + 1)]
  have hq_sub3 : ‖q ^ 3 - 1‖ ≤ 12 * r := by
    have hid : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by ring
    have hq3 : ‖q ^ 2 + q + 1‖ ≤ 3 := by
      calc ‖q ^ 2 + q + 1‖ ≤ ‖q ^ 2 + q‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖q ^ 2‖ + ‖q‖ + 1 := by rw [norm_one]; gcongr; exact norm_add_le _ _
        _ ≤ 1 + 1 + 1 := by rw [norm_pow]; nlinarith [hq.le, norm_nonneg q]
        _ = 3 := by norm_num
    rw [hid, norm_mul]
    nlinarith [norm_nonneg (q - 1), norm_nonneg (q ^ 2 + q + 1)]
  let eps : ℕ → ℂ := fun j => q ^ (j + 2) + q ^ (2 * j + 2) - q ^ (3 * j + 4)
  have hp1 : P_an k q = (1 - eps k) * P_an (k + 1) q := by
    rw [P_an_succ hq k]
    simp only [eps]; ring_nf
  have hp2 : P_an (k + 1) q = (1 - eps (k + 1)) * P_an (k + 2) q := by
    rw [P_an_succ hq (k + 1)]
    simp only [eps]; ring_nf
  have hid : P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q =
      P_an (k + 2) q * ((eps (k + 1) - eps k) + eps k * eps (k + 1)) := by
    rw [hp1, hp2]; ring
  have hpow_le : ∀ m : ℕ, k + 2 ≤ m → ‖q ^ m‖ ≤ Real.exp (-((k + 2 : ℕ) : ℝ) * r) := fun m hm => by
    rw [norm_pow, hq_norm, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm' : ((k + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have heps_diff : ‖eps (k + 1) - eps k‖ ≤ 24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by
    have hid_e : eps (k + 1) - eps k =
        q ^ (k + 2) * (q - 1) + q ^ (2 * k + 2) * (q ^ 2 - 1) - q ^ (3 * k + 4) * (q ^ 3 - 1) := by
      simp only [eps]; ring
    rw [hid_e]
    calc ‖q ^ (k + 2) * (q - 1) + q ^ (2 * k + 2) * (q ^ 2 - 1) - q ^ (3 * k + 4) * (q ^ 3 - 1)‖
        ≤ ‖q ^ (k + 2) * (q - 1) + q ^ (2 * k + 2) * (q ^ 2 - 1)‖ +
            ‖q ^ (3 * k + 4) * (q ^ 3 - 1)‖ := norm_sub_le _ _
      _ ≤ ‖q ^ (k + 2) * (q - 1)‖ + ‖q ^ (2 * k + 2) * (q ^ 2 - 1)‖ +
            ‖q ^ (3 * k + 4) * (q ^ 3 - 1)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖q ^ (k + 2)‖ * ‖q - 1‖ + ‖q ^ (2 * k + 2)‖ * ‖q ^ 2 - 1‖ +
            ‖q ^ (3 * k + 4)‖ * ‖q ^ 3 - 1‖ := by simp only [norm_mul]
      _ ≤ Real.exp (-((k + 2 : ℕ) : ℝ) * r) * (4 * r) +
            Real.exp (-((k + 2 : ℕ) : ℝ) * r) * (8 * r) +
            Real.exp (-((k + 2 : ℕ) : ℝ) * r) * (12 * r) := by
          gcongr
          · exact hpow_le (k + 2) (by omega)
          · exact hpow_le (2 * k + 2) (by omega)
          · exact hpow_le (3 * k + 4) (by omega)
      _ = 24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by ring
  have heps_k : ‖eps k‖ ≤ 3 * Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by
    simp only [eps]
    calc ‖q ^ (k + 2) + q ^ (2 * k + 2) - q ^ (3 * k + 4)‖
        ≤ ‖q ^ (k + 2) + q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := norm_sub_le _ _
      _ ≤ ‖q ^ (k + 2)‖ + ‖q ^ (2 * k + 2)‖ + ‖q ^ (3 * k + 4)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ Real.exp (-((k + 2 : ℕ) : ℝ) * r) + Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
            Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by
          gcongr
          · exact hpow_le (k + 2) (by omega)
          · exact hpow_le (2 * k + 2) (by omega)
          · exact hpow_le (3 * k + 4) (by omega)
      _ = 3 * Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by ring
  have heps_k1 : ‖eps (k + 1)‖ ≤ 3 * Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by
    simp only [eps]
    calc ‖q ^ (k + 1 + 2) + q ^ (2 * (k + 1) + 2) - q ^ (3 * (k + 1) + 4)‖
        ≤ ‖q ^ (k + 1 + 2) + q ^ (2 * (k + 1) + 2)‖ + ‖q ^ (3 * (k + 1) + 4)‖ := norm_sub_le _ _
      _ ≤ ‖q ^ (k + 1 + 2)‖ + ‖q ^ (2 * (k + 1) + 2)‖ + ‖q ^ (3 * (k + 1) + 4)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ Real.exp (-((k + 2 : ℕ) : ℝ) * r) + Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
            Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by
          gcongr
          · exact hpow_le (k + 1 + 2) (by omega)
          · exact hpow_le (2 * (k + 1) + 2) (by omega)
          · exact hpow_le (3 * (k + 1) + 4) (by omega)
      _ = 3 * Real.exp (-((k + 2 : ℕ) : ℝ) * r) := by ring
  have heps_prod : ‖eps k * eps (k + 1)‖ ≤ 9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r) := by
    rw [norm_mul]
    calc ‖eps k‖ * ‖eps (k + 1)‖
        ≤ (3 * Real.exp (-((k + 2 : ℕ) : ℝ) * r)) *
            (3 * Real.exp (-((k + 2 : ℕ) : ℝ) * r)) :=
          mul_le_mul heps_k heps_k1 (norm_nonneg _) (by positivity)
      _ = 9 * (Real.exp (-((k + 2 : ℕ) : ℝ) * r) * Real.exp (-((k + 2 : ℕ) : ℝ) * r)) := by ring
      _ = 9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [hid, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add heps_diff heps_prod))
    (norm_nonneg _)

lemma major_arc_tail_sum_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000 ^ 4)
    (hθ : |θ| ≤ r ^ (5 / 4 : ℝ)) :
    let q : ℂ := Complex.exp (-r + Complex.I * θ)
    let M : ℕ := Nat.floor (π / (3 * r ^ (5 / 4 : ℝ)))
    let K₀ : ℕ := M / 2 - 4
    ∑' j : ℕ, ‖P_an (j + K₀ + 2) q - 2 * P_an (j + K₀ + 1) q + P_an (j + K₀) q‖ ≤
      132 * 40320 * 6561 * r := by
  intro q M K₀
  have hq_norm : ‖q‖ = Real.exp (-r) := norm_exp_neg_add_I_mul r θ
  have hq : ‖q‖ < 1 := by rw [hq_norm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hr_le_100 : r ≤ 1 / 100 := by linarith
  have hr14_le : r ^ (1 / 4 : ℝ) ≤ 1 / 1000 := by
    have hpow : r ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) := by linarith
    have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 1000 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hX_ge : 1000 ≤ r ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hr0.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hr0 _)]
    simpa [one_div] using hr14_le
  have hθ_le_r : |θ| ≤ r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have : r * r ^ (1 / 4 : ℝ) ≤ r * (1 / 1000) := mul_le_mul_of_nonneg_left hr14_le hr0.le
    linarith
  have hMp1_gt : π / (3 * r ^ (5 / 4 : ℝ)) < ((M + 1 : ℕ) : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (π / (3 * r ^ (5 / 4 : ℝ)))
  have hMp1_r : r ^ (-(1 / 4 : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) * r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have hinv : r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hr0.le _
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr0 _
    calc r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := hinv
      _ = 1 * (r ^ (1 / 4 : ℝ))⁻¹ := (one_mul _).symm
      _ ≤ (π / 3) * (r ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
      _ = π / (3 * r ^ (1 / 4 : ℝ)) := by ring
      _ = (π / (3 * r ^ (5 / 4 : ℝ))) * r := by
          rw [hr54]; field_simp [hr0.ne']
      _ ≤ ((M + 1 : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right hMp1_gt.le hr0.le
  have hM_r_ge : 999 ≤ (M : ℝ) * r := by
    have : 1000 ≤ ((M : ℝ) + 1) * r := by simpa using hX_ge.trans hMp1_r
    linarith
  have hM_ge_999 : 999 ≤ M := by
    have : (M : ℝ) * r < (M : ℝ) * 1 := mul_lt_mul_of_pos_left (by linarith) (by
      have : 0 < (M : ℝ) * r := by linarith
      exact pos_of_mul_pos_left this hr0.le)
    exact_mod_cast (by linarith : (999 : ℝ) ≤ M)
  have hP_all : ∀ k : ℕ, ‖P_an k q‖ ≤ 2 := fun k => by
    have h := major_arc_P_an_bound hr0 hr1 hθ k
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc (max (k + 2) (Nat.ceil (1 / r))) M,
        Real.exp (-((m : ℕ) : ℝ) * r) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hexp_le1 : Real.exp (-(1 / 4 : ℝ) *
        ∑ m ∈ Finset.Icc (max (k + 2) (Nat.ceil (1 / r))) M, Real.exp (-((m : ℕ) : ℝ) * r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h1m_ge_half : r / 2 ≤ 1 - Real.exp (-r) := one_sub_exp_neg_ge_half hr0 (by linarith)
  have hdiff2 : ∀ k : ℕ, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
      ‖P_an (k + 2) q‖ * (24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
        9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r)) :=
    fun k => major_arc_second_diff_bound hr0 hr_le_100 hθ_le_r k
  have hs_diff : Summable fun k : ℕ => ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ := by
    have h1 := summable_norm_P_an_diff hq
    have h2 : Summable fun k : ℕ => ‖P_an (k + 2) q - P_an (k + 1) q‖ :=
      ((summable_nat_add_iff 1).mpr h1).congr fun k => rfl
    refine (h2.add h1).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    have hid : P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q =
        (P_an (k + 2) q - P_an (k + 1) q) - (P_an (k + 1) q - P_an k q) := by ring
    rw [hid]
    exact norm_sub_le _ _
  have hK₀_r : (1 / 3 : ℝ) * r ^ (-(1 / 4 : ℝ)) ≤ ((K₀ + 2 : ℕ) : ℝ) * r := by
    have hM_le_K : M + 1 ≤ 2 * (K₀ + 5) := by omega
    have hM_cast : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((K₀ + 5 : ℕ) : ℝ) := by exact_mod_cast hM_le_K
    have h5 : (1 / 2 : ℝ) * r ^ (-(1 / 4 : ℝ)) ≤ ((K₀ + 5 : ℕ) : ℝ) * r := by
      linarith [mul_le_mul_of_nonneg_right hM_cast hr0.le]
    have h2 : ((K₀ + 5 : ℕ) : ℝ) * r = ((K₀ + 2 : ℕ) : ℝ) * r + 3 * r := by
      push_cast; ring
    have h3r : 3 * r ≤ (1 / 6 : ℝ) * r ^ (-(1 / 4 : ℝ)) := by linarith
    linarith
  let C_tail : ℝ := 66 * Real.exp (-((K₀ + 2 : ℕ) : ℝ) * r)
  have hgeom_sum : Summable fun j : ℕ => C_tail * (Real.exp (-r)) ^ j :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C_tail
  have hpw : ∀ j : ℕ,
      ‖P_an (j + K₀ + 2) q - 2 * P_an (j + K₀ + 1) q + P_an (j + K₀) q‖ ≤
        C_tail * (Real.exp (-r)) ^ j := fun j => by
    have h1 := hdiff2 (j + K₀)
    have hP := hP_all (j + K₀ + 2)
    have hexp1 : Real.exp (-((j + K₀ + 2 : ℕ) : ℝ) * r) =
        Real.exp (-((K₀ + 2 : ℕ) : ℝ) * r) * (Real.exp (-r)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hexp2 : Real.exp (-2 * ((j + K₀ + 2 : ℕ) : ℝ) * r) ≤
        Real.exp (-((j + K₀ + 2 : ℕ) : ℝ) * r) := by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ ((j + K₀ + 2 : ℕ) : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
      linarith
    calc ‖P_an (j + K₀ + 2) q - 2 * P_an (j + K₀ + 1) q + P_an (j + K₀) q‖
        ≤ ‖P_an (j + K₀ + 2) q‖ * (24 * r * Real.exp (-((j + K₀ + 2 : ℕ) : ℝ) * r) +
            9 * Real.exp (-2 * ((j + K₀ + 2 : ℕ) : ℝ) * r)) := h1
      _ ≤ 2 * (24 * 1 * Real.exp (-((j + K₀ + 2 : ℕ) : ℝ) * r) +
            9 * Real.exp (-((j + K₀ + 2 : ℕ) : ℝ) * r)) := by gcongr; linarith
      _ = 66 * Real.exp (-((j + K₀ + 2 : ℕ) : ℝ) * r) := by ring
      _ = C_tail * (Real.exp (-r)) ^ j := by simp only [C_tail, hexp1]; ring
  have htsum_le := ((summable_nat_add_iff K₀).mpr hs_diff).tsum_le_tsum hpw hgeom_sum
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))] at htsum_le
  let X : ℝ := r ^ (-(1 / 4 : ℝ))
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hr0 _
  have hexp_K₀ : Real.exp (-((K₀ + 2 : ℕ) : ℝ) * r) ≤ Real.exp (-(X / 3)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_X8 : Real.exp (-(X / 3)) ≤ 40320 * 6561 * (X ^ 8)⁻¹ := by
    have hpow := Real.pow_div_factorial_le_exp (X / 3) (by positivity) 8
    have hfact : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num
    rw [hfact] at hpow
    have hpow' : X ^ 8 / (40320 * 6561) ≤ Real.exp (X / 3) := by
      calc X ^ 8 / (40320 * 6561) = (X / 3) ^ 8 / 40320 := by ring
        _ ≤ Real.exp (X / 3) := hpow
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hX_pos 8),
      inv_mul_le_iff₀ (Real.exp_pos (X / 3))]
    linarith
  have hX8 : X ^ 8 = r ^ (-2 : ℝ) := by
    simp only [X, ← Real.rpow_natCast _ 8, ← Real.rpow_mul hr0.le]
    congr 1; norm_num
  have hX8_inv : (X ^ 8)⁻¹ = r ^ 2 := by
    rw [hX8, Real.rpow_neg hr0.le, inv_inv, ← Real.rpow_natCast r 2]
    norm_num
  calc ∑' j : ℕ, ‖P_an (j + K₀ + 2) q - 2 * P_an (j + K₀ + 1) q + P_an (j + K₀) q‖
      ≤ C_tail * (1 - Real.exp (-r))⁻¹ := htsum_le
    _ = 66 * Real.exp (-((K₀ + 2 : ℕ) : ℝ) * r) / (1 - Real.exp (-r)) := by
        simp only [C_tail, div_eq_mul_inv]
    _ ≤ 66 * Real.exp (-(X / 3)) / (r / 2) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) h1m_ge_half
    _ = 132 * r⁻¹ * Real.exp (-(X / 3)) := by ring
    _ ≤ 132 * r⁻¹ * (40320 * 6561 * (X ^ 8)⁻¹) := by gcongr
    _ = 132 * 40320 * 6561 * (r⁻¹ * r ^ 2) := by rw [hX8_inv]; ring
    _ = 132 * 40320 * 6561 * r := by field_simp [hr0.ne']

lemma major_arc_B_pw_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000 ^ 4)
    (hθ : |θ| ≤ r ^ (5 / 4 : ℝ)) {k : ℕ}
    (hkL : Nat.ceil (1 / r) ≤ k + 4)
    (hkM : k + 4 ≤ Nat.floor (π / (3 * r ^ (5 / 4 : ℝ))) / 2) :
    let q : ℂ := Complex.exp (-r + Complex.I * θ)
    let u : ℝ := Real.exp (-((k + 4 : ℕ) : ℝ) * r) / (8 * r)
    ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
      r ^ 2 * (768 * u * Real.exp (-u) + 4608 * u ^ 2 * Real.exp (-u)) := by
  intro q u
  have hr_le_100 : r ≤ 1 / 100 := by linarith
  have hr14_le : r ^ (1 / 4 : ℝ) ≤ 1 / 1000 := by
    have hpow : r ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) := by linarith
    have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 1000 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hθ_le_r : |θ| ≤ r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have : r * r ^ (1 / 4 : ℝ) ≤ r * (1 / 1000) := mul_le_mul_of_nonneg_left hr14_le hr0.le
    linarith
  have hexp_2r_le2 : Real.exp (2 * r) ≤ 2 := by
    have h1 : Real.exp (2 * r) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hmax : max ((k + 2) + 2) (Nat.ceil (1 / r)) = k + 4 := max_eq_left hkL
  have hP := major_arc_P_an_mid_bound hr0 hr1 hθ (k := k + 2) hkM
  rw [hmax] at hP
  have hP' : ‖P_an (k + 2) q‖ ≤ 2 * Real.exp (-u) := by simpa [u, neg_div] using hP
  have hexp_k2 : Real.exp (-((k + 2 : ℕ) : ℝ) * r) ≤ 16 * r * u := by
    have hid : Real.exp (-((k + 2 : ℕ) : ℝ) * r) = Real.exp (2 * r) * (8 * r * u) := by
      simp only [u]
      rw [mul_div_cancel₀ _ (by positivity), ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hid]
    calc Real.exp (2 * r) * (8 * r * u) ≤ 2 * (8 * r * u) :=
          mul_le_mul_of_nonneg_right hexp_2r_le2 (by positivity)
      _ = 16 * r * u := by ring
  have hexp_k2_sq : Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r) ≤ (16 * r * u) ^ 2 := by
    have hid : Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r) = (Real.exp (-((k + 2 : ℕ) : ℝ) * r)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hid]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_k2 2
  calc ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖
      ≤ ‖P_an (k + 2) q‖ * (24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
          9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r)) :=
        major_arc_second_diff_bound hr0 hr_le_100 hθ_le_r k
    _ ≤ (2 * Real.exp (-u)) * (24 * r * (16 * r * u) + 9 * (16 * r * u) ^ 2) := by gcongr
    _ = r ^ 2 * (768 * u * Real.exp (-u) + 4608 * u ^ 2 * Real.exp (-u)) := by ring

lemma major_arc_A_sum_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000 ^ 4)
    (hθ : |θ| ≤ r ^ (5 / 4 : ℝ)) :
    let q : ℂ := Complex.exp (-r + Complex.I * θ)
    let M : ℕ := Nat.floor (π / (3 * r ^ (5 / 4 : ℝ)))
    let K₀ : ℕ := M / 2 - 4
    let A : Finset ℕ := (Finset.range K₀).filter (fun k => k + 4 < Nat.ceil (1 / r))
    ∑ k ∈ A, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤ 132 * 2 * 72 ^ 2 * r := by
  intro q M K₀ A
  have hr_le_100 : r ≤ 1 / 100 := by linarith
  have hr14_le : r ^ (1 / 4 : ℝ) ≤ 1 / 1000 := by
    have hpow : r ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) := by linarith
    have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 1000 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hX_ge : 1000 ≤ r ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hr0.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hr0 _)]
    simpa [one_div] using hr14_le
  have hθ_le_r : |θ| ≤ r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have : r * r ^ (1 / 4 : ℝ) ≤ r * (1 / 1000) := mul_le_mul_of_nonneg_left hr14_le hr0.le
    linarith
  let L : ℕ := Nat.ceil (1 / r)
  have hL_ge : 1 / r ≤ (L : ℝ) := Nat.le_ceil (1 / r)
  have hL_lt : (L : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_r_le : (L : ℝ) * r ≤ 2 := by
    have h1r : (1 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    have hL2 : (L : ℝ) ≤ 2 / r := by
      have h2r_eq : (2 : ℝ) / r = 1 / r + 1 / r := by ring
      linarith
    calc (L : ℝ) * r ≤ (2 / r) * r := mul_le_mul_of_nonneg_right hL2 hr0.le
      _ = 2 := by field_simp
  have hMp1_gt : π / (3 * r ^ (5 / 4 : ℝ)) < ((M + 1 : ℕ) : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (π / (3 * r ^ (5 / 4 : ℝ)))
  have hMp1_r : r ^ (-(1 / 4 : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) * r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have hinv : r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hr0.le _
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr0 _
    calc r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := hinv
      _ = 1 * (r ^ (1 / 4 : ℝ))⁻¹ := (one_mul _).symm
      _ ≤ (π / 3) * (r ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
      _ = π / (3 * r ^ (1 / 4 : ℝ)) := by ring
      _ = (π / (3 * r ^ (5 / 4 : ℝ))) * r := by
          rw [hr54]; field_simp [hr0.ne']
      _ ≤ ((M + 1 : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right hMp1_gt.le hr0.le
  have hM_r_ge : 999 ≤ (M : ℝ) * r := by
    have : 1000 ≤ ((M : ℝ) + 1) * r := by simpa using hX_ge.trans hMp1_r
    linarith
  have hM_ge_999 : 999 ≤ M := by
    have : (M : ℝ) * r < (M : ℝ) * 1 := mul_lt_mul_of_pos_left (by linarith) (by
      have : 0 < (M : ℝ) * r := by linarith
      exact pos_of_mul_pos_left this hr0.le)
    exact_mod_cast (by linarith : (999 : ℝ) ≤ M)
  have hL_le_M2 : L ≤ M / 2 := by
    have h1 : (L : ℝ) * r ≤ (M : ℝ) * r / 4 := by linarith
    have h2 : (L : ℝ) ≤ (M : ℝ) / 4 := (mul_le_mul_iff_of_pos_right hr0).mp (by linarith)
    have hM_div : (M : ℝ) / 4 ≤ (M / 2 : ℕ) := by
      have : M ≤ 2 * (M / 2) + 1 := by omega
      have hcast : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      have hM_ge : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
      linarith
    exact_mod_cast h2.trans hM_div
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp2_le9 : Real.exp 2 ≤ 9 := by
    have h : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]; nlinarith [Real.exp_pos 1]
  have hP_small : ∀ k : ℕ, k + 2 ≤ L → ‖P_an k q‖ ≤ 2 * Real.exp (-1 / (72 * r)) := by
    intro k hkL
    have hkM : k + 2 ≤ M / 2 := hkL.trans hL_le_M2
    have h1 := major_arc_P_an_mid_bound hr0 hr1 hθ hkM
    rw [show max (k + 2) L = L from max_eq_right hkL] at h1
    have hexp_L : 1 / 9 ≤ Real.exp (-((L : ℕ) : ℝ) * r) := by
      have h1' : Real.exp (-2 : ℝ) ≤ Real.exp (-((L : ℕ) : ℝ) * r) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2' : 1 / 9 ≤ Real.exp (-2 : ℝ) := by
        rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 2)]
        norm_num; exact hexp2_le9
      linarith
    have hexp_cmp : Real.exp (-Real.exp (-((L : ℕ) : ℝ) * r) / (8 * r)) ≤ Real.exp (-1 / (72 * r)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div]
      have hdiv : 1 / (72 * r) ≤ Real.exp (-((L : ℕ) : ℝ) * r) / (8 * r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_cmp (by norm_num))
  have hexp_72_2 : Real.exp (-1 / (72 * r)) ≤ 2 * 72 ^ 2 * r ^ 2 := by
    have hpos : 0 ≤ 1 / (72 * r) := by positivity
    have hpow := Real.pow_div_factorial_le_exp (1 / (72 * r)) hpos 2
    have hpow' : (1 / (72 * r)) ^ 2 / 2 ≤ Real.exp (1 / (72 * r)) := by simpa using hpow
    rw [show (-1 / (72 * r) : ℝ) = -(1 / (72 * r)) by ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    have hid : ((1 / (72 * r)) ^ 2 / 2) * (2 * 72 ^ 2 * r ^ 2) = 1 := by
      field_simp [hr0.ne']
    nlinarith
  have hA_sub : A ⊆ Finset.range L := fun k hk => by
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_range]; omega
  have hA_card : (A.card : ℝ) ≤ 2 / r := by
    have h1 : A.card ≤ L := (Finset.card_le_card hA_sub).trans_eq (Finset.card_range L)
    have h2 : (A.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
    have h1r : (1 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    have h3 : (L : ℝ) ≤ 2 / r := by
      have h2r_eq : (2 : ℝ) / r = 1 / r + 1 / r := by ring
      linarith
    exact h2.trans h3
  have hA_pw : ∀ k ∈ A, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
      66 * Real.exp (-1 / (72 * r)) := fun k hk => by
    rw [Finset.mem_filter] at hk
    have hP := hP_small (k + 2) (by omega)
    have h1 := major_arc_second_diff_bound hr0 hr_le_100 hθ_le_r k
    have hexp1 : Real.exp (-((k + 2 : ℕ) : ℝ) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hr0.le)
    have hexp2 : Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 2)]) hr0.le)
    have hsum_le33 : 24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
        9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r) ≤ 33 := by
      calc 24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
            9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r)
          ≤ 24 * 1 * 1 + 9 * 1 := by gcongr; linarith
        _ = 33 := by norm_num
    calc ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖
        ≤ ‖P_an (k + 2) q‖ * (24 * r * Real.exp (-((k + 2 : ℕ) : ℝ) * r) +
            9 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * r)) := h1
      _ ≤ (2 * Real.exp (-1 / (72 * r))) * 33 :=
          mul_le_mul hP hsum_le33 (by positivity) (by positivity)
      _ = 66 * Real.exp (-1 / (72 * r)) := by ring
  calc ∑ k ∈ A, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖
      ≤ ∑ _k ∈ A, 66 * Real.exp (-1 / (72 * r)) := Finset.sum_le_sum hA_pw
    _ = (A.card : ℝ) * (66 * Real.exp (-1 / (72 * r))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 / r) * (66 * (2 * 72 ^ 2 * r ^ 2)) := by gcongr
    _ = 132 * 2 * 72 ^ 2 * r := by field_simp [hr0.ne']; ring

lemma major_arc_B_sum_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000 ^ 4)
    (hθ : |θ| ≤ r ^ (5 / 4 : ℝ)) :
    let q : ℂ := Complex.exp (-r + Complex.I * θ)
    let M : ℕ := Nat.floor (π / (3 * r ^ (5 / 4 : ℝ)))
    let K₀ : ℕ := M / 2 - 4
    let B : Finset ℕ := (Finset.range K₀).filter (fun k => ¬ (k + 4 < Nat.ceil (1 / r)))
    ∑ k ∈ B, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤ (58368 + 10752) * r := by
  intro q M K₀ B
  have h1m_ge_half : r / 2 ≤ 1 - Real.exp (-r) := one_sub_exp_neg_ge_half hr0 (by linarith)
  let u : ℕ → ℝ := fun k => Real.exp (-((k + 4 : ℕ) : ℝ) * r) / (8 * r)
  let S : Finset ℕ := B.filter (fun k => 1 ≤ u k)
  let T : Finset ℕ := B.filter (fun k => ¬ (1 ≤ u k))
  have hST : ∑ k ∈ B, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ =
      (∑ k ∈ S, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖) +
      (∑ k ∈ T, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖) :=
    (Finset.sum_filter_add_sum_filter_not B (fun k => 1 ≤ u k) _).symm
  have hB_pw : ∀ k ∈ B, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
      r ^ 2 * (768 * u k * Real.exp (-u k) + 4608 * (u k) ^ 2 * Real.exp (-u k)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact major_arc_B_pw_bound hr0 hr1 hθ (by omega) (by omega)
  have hS_sum : ∑ k ∈ S, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤ 58368 * r := by
    by_cases hSne : S.Nonempty
    · obtain ⟨k_max, hk_max_mem, hk_max_ge⟩ : ∃ k_max ∈ S, ∀ k ∈ S, k ≤ k_max :=
        ⟨S.max' hSne, Finset.max'_mem S hSne, fun k hk => Finset.le_max' S k hk⟩
      have hk_max_u : 1 ≤ u k_max := (Finset.mem_filter.mp hk_max_mem).2
      have hexp_max_le : Real.exp (((k_max + 4 : ℕ) : ℝ) * r) ≤ 1 / (8 * r) := by
        have h1 : 8 * r ≤ Real.exp (-((k_max + 4 : ℕ) : ℝ) * r) := by
          simpa [u, le_div_iff₀ (show 0 < 8 * r by positivity)] using hk_max_u
        have h2 : Real.exp (-((k_max + 4 : ℕ) : ℝ) * r) =
            (Real.exp (((k_max + 4 : ℕ) : ℝ) * r))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [h2, le_inv_comm₀ (by positivity) (Real.exp_pos _)] at h1
        simpa [one_div] using h1
      have hS_pw : ∀ k ∈ S, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
          29184 * 8 * r ^ 3 * Real.exp (((k + 4 : ℕ) : ℝ) * r) := by
        intro k hk
        have hkB : k ∈ B := (Finset.mem_filter.mp hk).1
        have hu_pos : 0 < u k := div_pos (Real.exp_pos _) (by positivity)
        have hu1 : u k * Real.exp (-u k) ≤ 2 / u k := by
          have hpow := Real.pow_div_factorial_le_exp (u k) hu_pos.le 2
          have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
          rw [hfact] at hpow
          rw [le_div_iff₀ hu_pos, Real.exp_neg]
          calc u k * (Real.exp (u k))⁻¹ * u k = (u k) ^ 2 * (Real.exp (u k))⁻¹ := by ring
            _ ≤ 2 := by rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        have hu2 : (u k) ^ 2 * Real.exp (-u k) ≤ 6 / u k := by
          have hpow := Real.pow_div_factorial_le_exp (u k) hu_pos.le 3
          have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
          rw [hfact] at hpow
          rw [le_div_iff₀ hu_pos, Real.exp_neg]
          calc (u k) ^ 2 * (Real.exp (u k))⁻¹ * u k = (u k) ^ 3 * (Real.exp (u k))⁻¹ := by ring
            _ ≤ 6 := by rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        have hu_inv : (u k)⁻¹ = 8 * r * Real.exp (((k + 4 : ℕ) : ℝ) * r) := by
          calc (u k)⁻¹ = (Real.exp (-((k + 4 : ℕ) : ℝ) * r) / (8 * r))⁻¹ := rfl
            _ = 8 * r * (Real.exp (-((k + 4 : ℕ) : ℝ) * r))⁻¹ := by
                rw [inv_div, div_eq_mul_inv]
            _ = 8 * r * Real.exp (((k + 4 : ℕ) : ℝ) * r) := by
                rw [← Real.exp_neg]; congr 2; ring
        have h_add : 768 * (u k * Real.exp (-u k)) + 4608 * ((u k) ^ 2 * Real.exp (-u k)) ≤
            768 * (2 / u k) + 4608 * (6 / u k) :=
          add_le_add (mul_le_mul_of_nonneg_left hu1 (by norm_num))
            (mul_le_mul_of_nonneg_left hu2 (by norm_num))
        calc ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖
            ≤ r ^ 2 * (768 * (u k * Real.exp (-u k)) + 4608 * ((u k) ^ 2 * Real.exp (-u k))) := by
              have hB := hB_pw k hkB
              simpa only [mul_assoc] using hB
          _ ≤ r ^ 2 * (768 * (2 / u k) + 4608 * (6 / u k)) :=
              mul_le_mul_of_nonneg_left h_add (sq_nonneg r)
          _ = 29184 * r ^ 2 * (u k)⁻¹ := by ring
          _ = 29184 * 8 * r ^ 3 * Real.exp (((k + 4 : ℕ) : ℝ) * r) := by rw [hu_inv]; ring
      have hsum_exp : ∑ k ∈ S, Real.exp (((k + 4 : ℕ) : ℝ) * r) ≤ 1 / (4 * r ^ 2) := by
        have hterm : ∀ k ∈ S, Real.exp (((k + 4 : ℕ) : ℝ) * r) =
            Real.exp (((k_max + 4 : ℕ) : ℝ) * r) * (Real.exp (-r)) ^ (k_max - k) := by
          intro k hk
          have hk_le : k ≤ k_max := hk_max_ge k hk
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          have hcast : ((k_max - k : ℕ) : ℝ) = (k_max : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
          rw [hcast]; push_cast; ring
        have hsum_eq : ∑ k ∈ S, Real.exp (((k + 4 : ℕ) : ℝ) * r) =
            Real.exp (((k_max + 4 : ℕ) : ℝ) * r) *
              ∑ k ∈ S, (Real.exp (-r)) ^ (k_max - k) := by
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hinj : Set.InjOn (fun k => k_max - k) S := by
          intro a ha b hb hab
          dsimp at hab
          have ha' : a ≤ k_max := hk_max_ge a ha
          have hb' : b ≤ k_max := hk_max_ge b hb
          omega
        have hsub : S.image (fun k => k_max - k) ⊆ Finset.range (k_max + 1) := by
          intro d hd
          rw [Finset.mem_image] at hd
          rcases hd with ⟨k, _, rfl⟩
          rw [Finset.mem_range]; omega
        have hgeom : ∑ d ∈ Finset.range (k_max + 1), (Real.exp (-r)) ^ d ≤ (1 - Real.exp (-r))⁻¹ := by
          have hpos : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
          have hgs := geom_sum_mul (Real.exp (-r)) (k_max + 1)
          have hle1 : (∑ d ∈ Finset.range (k_max + 1), (Real.exp (-r)) ^ d) * (1 - Real.exp (-r)) ≤ 1 := by
            nlinarith [pow_nonneg (Real.exp_pos (-r)).le (k_max + 1)]
          exact ((le_div_iff₀ hpos).mpr hle1).trans_eq (one_div _)
        have hsum_d : ∑ k ∈ S, (Real.exp (-r)) ^ (k_max - k) ≤ 2 / r := by
          calc ∑ k ∈ S, (Real.exp (-r)) ^ (k_max - k)
              = ∑ d ∈ S.image (fun k => k_max - k), (Real.exp (-r)) ^ d :=
                (Finset.sum_image (f := fun d : ℕ => (Real.exp (-r)) ^ d)
                  (fun a ha b hb hab => hinj ha hb hab)).symm
            _ ≤ ∑ d ∈ Finset.range (k_max + 1), (Real.exp (-r)) ^ d :=
                Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (Real.exp (-r)) ^ d)
                  hsub (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
            _ ≤ (1 - Real.exp (-r))⁻¹ := hgeom
            _ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) h1m_ge_half
            _ = 2 / r := by rw [inv_div]
        rw [hsum_eq]
        calc Real.exp (((k_max + 4 : ℕ) : ℝ) * r) * ∑ k ∈ S, (Real.exp (-r)) ^ (k_max - k)
            ≤ (1 / (8 * r)) * (2 / r) :=
              mul_le_mul hexp_max_le hsum_d (Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _)
                (by positivity)
          _ = 1 / (4 * r ^ 2) := by ring
      calc ∑ k ∈ S, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖
          ≤ ∑ k ∈ S, (29184 * 8 * r ^ 3 * Real.exp (((k + 4 : ℕ) : ℝ) * r)) :=
            Finset.sum_le_sum hS_pw
        _ = 29184 * 8 * r ^ 3 * ∑ k ∈ S, Real.exp (((k + 4 : ℕ) : ℝ) * r) := by
            rw [← Finset.mul_sum]
        _ ≤ 29184 * 8 * r ^ 3 * (1 / (4 * r ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_exp (by positivity)
        _ = 58368 * r := by field_simp [hr0.ne']; ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]; positivity
  have hT_sum : ∑ k ∈ T, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤ 10752 * r := by
    by_cases hTne : T.Nonempty
    · obtain ⟨k_min, hk_min_mem, hk_min_le⟩ : ∃ k_min ∈ T, ∀ k ∈ T, k_min ≤ k :=
        ⟨T.min' hTne, Finset.min'_mem T hTne, fun k hk => Finset.min'_le T k hk⟩
      have hk_min_u : u k_min ≤ 1 := le_of_not_ge (Finset.mem_filter.mp hk_min_mem).2
      have hT_pw : ∀ k ∈ T, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
          5376 * r ^ 2 * u k := by
        intro k hk
        have hkB : k ∈ B := (Finset.mem_filter.mp hk).1
        have hku : u k < 1 := lt_of_not_ge (Finset.mem_filter.mp hk).2
        have hu0 : 0 ≤ u k := div_nonneg (Real.exp_pos _).le (by positivity)
        have hexp_le1 : Real.exp (-u k) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
        have hu_sq : (u k) ^ 2 ≤ u k := by
          rw [sq]; exact mul_le_of_le_one_left hu0 hku.le
        have h_t1 : 768 * u k * Real.exp (-u k) ≤ 768 * u k * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg (by norm_num) hu0)
        have h_t2 : 4608 * (u k) ^ 2 * Real.exp (-u k) ≤ 4608 * u k * 1 := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hu_sq hexp_le1 (Real.exp_pos _).le hu0) (by norm_num)
        calc ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖
            ≤ r ^ 2 * (768 * u k * Real.exp (-u k) + 4608 * (u k) ^ 2 * Real.exp (-u k)) :=
              hB_pw k hkB
          _ ≤ r ^ 2 * (768 * u k * 1 + 4608 * u k * 1) :=
              mul_le_mul_of_nonneg_left (add_le_add h_t1 h_t2) (sq_nonneg r)
          _ = 5376 * r ^ 2 * u k := by ring
      have hsum_u : ∑ k ∈ T, u k ≤ 2 / r := by
        have hterm : ∀ k ∈ T, u k ≤ (Real.exp (-r)) ^ (k - k_min) := by
          intro k hk
          have hk_ge : k_min ≤ k := hk_min_le k hk
          have hid : u k = u k_min * (Real.exp (-r)) ^ (k - k_min) := by
            simp only [u, div_eq_mul_inv]
            rw [mul_right_comm, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 2
            have hcast : ((k - k_min : ℕ) : ℝ) = (k : ℝ) - (k_min : ℝ) := Nat.cast_sub hk_ge
            rw [hcast]; push_cast; ring
          rw [hid]
          exact mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le _) hk_min_u
        have hinj : Set.InjOn (fun k => k - k_min) T := by
          intro a ha b hb hab
          dsimp at hab
          have ha' : k_min ≤ a := hk_min_le a ha
          have hb' : k_min ≤ b := hk_min_le b hb
          omega
        have hsub : T.image (fun k => k - k_min) ⊆ Finset.range (K₀ + 1) := by
          intro d hd
          rw [Finset.mem_image] at hd
          rcases hd with ⟨k, hk, rfl⟩
          simp only [T, B, Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]; omega
        have hgeom : ∑ d ∈ Finset.range (K₀ + 1), (Real.exp (-r)) ^ d ≤ (1 - Real.exp (-r))⁻¹ := by
          have hpos : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
          have hgs := geom_sum_mul (Real.exp (-r)) (K₀ + 1)
          have hle1 : (∑ d ∈ Finset.range (K₀ + 1), (Real.exp (-r)) ^ d) * (1 - Real.exp (-r)) ≤ 1 := by
            nlinarith [pow_nonneg (Real.exp_pos (-r)).le (K₀ + 1)]
          exact ((le_div_iff₀ hpos).mpr hle1).trans_eq (one_div _)
        calc ∑ k ∈ T, u k ≤ ∑ k ∈ T, (Real.exp (-r)) ^ (k - k_min) := Finset.sum_le_sum hterm
          _ = ∑ d ∈ T.image (fun k => k - k_min), (Real.exp (-r)) ^ d :=
              (Finset.sum_image (f := fun d : ℕ => (Real.exp (-r)) ^ d)
                (fun a ha b hb hab => hinj ha hb hab)).symm
          _ ≤ ∑ d ∈ Finset.range (K₀ + 1), (Real.exp (-r)) ^ d :=
              Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (Real.exp (-r)) ^ d)
                hsub (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
          _ ≤ (1 - Real.exp (-r))⁻¹ := hgeom
          _ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) h1m_ge_half
          _ = 2 / r := by rw [inv_div]
      calc ∑ k ∈ T, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖
          ≤ ∑ k ∈ T, (5376 * r ^ 2 * u k) := Finset.sum_le_sum hT_pw
        _ = 5376 * r ^ 2 * ∑ k ∈ T, u k := by rw [← Finset.mul_sum]
        _ ≤ 5376 * r ^ 2 * (2 / r) := mul_le_mul_of_nonneg_left hsum_u (by positivity)
        _ = 10752 * r := by field_simp [hr0.ne']; ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hTne]; positivity
  rw [hST]
  exact (add_le_add hS_sum hT_sum).trans_eq (by ring)

lemma major_arc_finite_sum_bound {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000 ^ 4)
    (hθ : |θ| ≤ r ^ (5 / 4 : ℝ)) :
    let q : ℂ := Complex.exp (-r + Complex.I * θ)
    let M : ℕ := Nat.floor (π / (3 * r ^ (5 / 4 : ℝ)))
    let K₀ : ℕ := M / 2 - 4
    ∑ k ∈ Finset.range K₀, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ ≤
      (132 * 2 * 72 ^ 2 + 58368 + 10752) * r := by
  intro q M K₀
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K₀) (fun k => k + 4 < Nat.ceil (1 / r))]
  exact (add_le_add (major_arc_A_sum_bound hr0 hr1 hθ)
    (major_arc_B_sum_bound hr0 hr1 hθ)).trans_eq (by ring)

lemma major_arc_H_err_bound :
    ∃ r₀ > 0, ∃ C_H > 0, ∀ r θ : ℝ, 0 < r → r ≤ r₀ → |θ| ≤ r ^ (5 / 4 : ℝ) →
      ‖H_err (Complex.exp (-r + Complex.I * θ))‖ ≤ C_H * r := by
  refine ⟨1 / 1000 ^ 4, by norm_num, 40000000000, by norm_num, fun r θ hr0 hr1 hθ => ?_⟩
  let q : ℂ := Complex.exp (-r + Complex.I * θ)
  have hq_norm : ‖q‖ = Real.exp (-r) := norm_exp_neg_add_I_mul r θ
  have hq : ‖q‖ < 1 := by rw [hq_norm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hr14_le : r ^ (1 / 4 : ℝ) ≤ 1 / 1000 := by
    have hpow : r ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) := by linarith
    have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 1000 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hX_ge : 1000 ≤ r ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hr0.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hr0 _)]
    simpa [one_div] using hr14_le
  let L : ℕ := Nat.ceil (1 / r)
  let M : ℕ := Nat.floor (π / (3 * r ^ (5 / 4 : ℝ)))
  let K₀ : ℕ := M / 2 - 4
  have hL_ge : 1 / r ≤ (L : ℝ) := Nat.le_ceil (1 / r)
  have hL_lt : (L : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_r_le : (L : ℝ) * r ≤ 2 := by
    have h1r : (1 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    have hL2 : (L : ℝ) ≤ 2 / r := by
      have h2r_eq : (2 : ℝ) / r = 1 / r + 1 / r := by ring
      linarith
    calc (L : ℝ) * r ≤ (2 / r) * r := mul_le_mul_of_nonneg_right hL2 hr0.le
      _ = 2 := by field_simp
  have hL_ge3 : 3 ≤ L := by
    have h3r : (3 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    exact_mod_cast h3r.trans hL_ge
  have hMp1_gt : π / (3 * r ^ (5 / 4 : ℝ)) < ((M + 1 : ℕ) : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (π / (3 * r ^ (5 / 4 : ℝ)))
  have hMp1_r : r ^ (-(1 / 4 : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) * r := by
    have hr54 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
      have h1 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h1, Real.rpow_add hr0, Real.rpow_one]
    have hinv : r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hr0.le _
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpos : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr0 _
    calc r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ := hinv
      _ = 1 * (r ^ (1 / 4 : ℝ))⁻¹ := (one_mul _).symm
      _ ≤ (π / 3) * (r ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
      _ = π / (3 * r ^ (1 / 4 : ℝ)) := by ring
      _ = (π / (3 * r ^ (5 / 4 : ℝ))) * r := by
          rw [hr54]; field_simp [hr0.ne']
      _ ≤ ((M + 1 : ℕ) : ℝ) * r := mul_le_mul_of_nonneg_right hMp1_gt.le hr0.le
  have hM_r_ge : 999 ≤ (M : ℝ) * r := by
    have : 1000 ≤ ((M : ℝ) + 1) * r := by simpa using hX_ge.trans hMp1_r
    linarith
  have hM_ge_999 : 999 ≤ M := by
    have : (M : ℝ) * r < (M : ℝ) * 1 := mul_lt_mul_of_pos_left (by linarith) (by
      have : 0 < (M : ℝ) * r := by linarith
      exact pos_of_mul_pos_left this hr0.le)
    exact_mod_cast (by linarith : (999 : ℝ) ≤ M)
  have hL_le_M2 : L ≤ M / 2 := by
    have h1 : (L : ℝ) * r ≤ (M : ℝ) * r / 4 := by linarith
    have h2 : (L : ℝ) ≤ (M : ℝ) / 4 := (mul_le_mul_iff_of_pos_right hr0).mp (by linarith)
    have hM_div : (M : ℝ) / 4 ≤ (M / 2 : ℕ) := by
      have : M ≤ 2 * (M / 2) + 1 := by omega
      have hcast : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      have hM_ge : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
      linarith
    exact_mod_cast h2.trans hM_div
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp2_le9 : Real.exp 2 ≤ 9 := by
    have h : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]; nlinarith [Real.exp_pos 1]
  have hP_small : ∀ k : ℕ, k + 2 ≤ L → ‖P_an k q‖ ≤ 2 * Real.exp (-1 / (72 * r)) := by
    intro k hkL
    have hkM : k + 2 ≤ M / 2 := hkL.trans hL_le_M2
    have h1 := major_arc_P_an_mid_bound hr0 hr1 hθ hkM
    rw [show max (k + 2) L = L from max_eq_right hkL] at h1
    have hexp_L : 1 / 9 ≤ Real.exp (-((L : ℕ) : ℝ) * r) := by
      have h1' : Real.exp (-2 : ℝ) ≤ Real.exp (-((L : ℕ) : ℝ) * r) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2' : 1 / 9 ≤ Real.exp (-2 : ℝ) := by
        rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 2)]
        norm_num; exact hexp2_le9
      linarith
    have hexp_cmp : Real.exp (-Real.exp (-((L : ℕ) : ℝ) * r) / (8 * r)) ≤ Real.exp (-1 / (72 * r)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div]
      have hdiv : 1 / (72 * r) ≤ Real.exp (-((L : ℕ) : ℝ) * r) / (8 * r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_cmp (by norm_num))
  have h0_bound : ‖P_an 0 q‖ ≤ 2 * Real.exp (-1 / (72 * r)) := hP_small 0 (by omega)
  have h1_bound : ‖P_an 1 q‖ ≤ 2 * Real.exp (-1 / (72 * r)) := hP_small 1 hL_ge3
  have hexp_72_1 : Real.exp (-1 / (72 * r)) ≤ 72 * r := by
    have h1 : 1 / (72 * r) ≤ Real.exp (1 / (72 * r)) := by
      linarith [Real.add_one_le_exp (1 / (72 * r))]
    rw [show (-1 / (72 * r) : ℝ) = -(1 / (72 * r)) by ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    have h2 : (1 : ℝ) = (1 / (72 * r)) * (72 * r) := by field_simp [hr0.ne']
    nlinarith
  have hs_diff : Summable fun k : ℕ => ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ := by
    have h1 := summable_norm_P_an_diff hq
    have h2 : Summable fun k : ℕ => ‖P_an (k + 2) q - P_an (k + 1) q‖ :=
      ((summable_nat_add_iff 1).mpr h1).congr fun k => rfl
    refine (h2.add h1).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    have hid : P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q =
        (P_an (k + 2) q - P_an (k + 1) q) - (P_an (k + 1) q - P_an k q) := by ring
    rw [hid]
    exact norm_sub_le _ _
  have htsum_total : ‖∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖ ≤
      (132 * 2 * 72 ^ 2 + 58368 + 10752 + 132 * 40320 * 6561) * r := by
    have hnorm_sum : Summable fun k : ℕ =>
        ‖(-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖ := by
      refine hs_diff.congr fun k => ?_
      simp [norm_pow]
    have hle1 := norm_tsum_le_tsum_norm hnorm_sum
    have hle2 : ∑' k : ℕ, ‖(-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖ =
        ∑' k : ℕ, ‖P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q‖ := by
      refine tsum_congr fun k => ?_
      simp [norm_pow]
    rw [hle2, ← hs_diff.sum_add_tsum_nat_add K₀] at hle1
    have hfin := major_arc_finite_sum_bound hr0 hr1 hθ
    have htail := major_arc_tail_sum_bound hr0 hr1 hθ
    linarith
  have h2H := congrArg norm (two_mul_H_err hq)
  have h2H_le : 2 * ‖H_err q‖ ≤ 3 * ‖P_an 0 q‖ + ‖P_an 1 q‖ +
      ‖∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖ := by
    have hnorm2 : ‖(2 : ℂ) * H_err q‖ = 2 * ‖H_err q‖ := by simp
    rw [← hnorm2, h2H]
    calc ‖3 * P_an 0 q - P_an 1 q +
            ∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖
        ≤ ‖3 * P_an 0 q - P_an 1 q‖ +
            ‖∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖ :=
          norm_add_le _ _
      _ ≤ (‖3 * P_an 0 q‖ + ‖P_an 1 q‖) +
            ‖∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 3 * ‖P_an 0 q‖ + ‖P_an 1 q‖ +
            ‖∑' k : ℕ, (-1 : ℂ) ^ k * (P_an (k + 2) q - 2 * P_an (k + 1) q + P_an k q)‖ := by
          simp
  have h01 : 3 * ‖P_an 0 q‖ + ‖P_an 1 q‖ ≤ 576 * r := by
    calc 3 * ‖P_an 0 q‖ + ‖P_an 1 q‖
        ≤ 3 * (2 * Real.exp (-1 / (72 * r))) + 2 * Real.exp (-1 / (72 * r)) := by gcongr
      _ = 8 * Real.exp (-1 / (72 * r)) := by ring
      _ ≤ 8 * (72 * r) := by gcongr
      _ = 576 * r := by ring
  have hfinal : 2 * ‖H_err q‖ ≤ 2 * (40000000000 * r) := by linarith
  linarith

/-! ### Step 6: Saddle-Point Asymptotics for `b` and `a` -/

lemma norm_cexp_sub_one_sub_le (z : ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hMz : z.re ≤ M) :
    ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp M := by
  have h_deriv_lin : ∀ t : ℝ, HasDerivAt (fun y : ℂ => y * z) z (t : ℂ) := fun t => by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const z
  have h_deriv_exp : ∀ t : ℝ,
      HasDerivAt (fun y : ℂ => Complex.exp (y * z)) (Complex.exp ((t : ℂ) * z) * z) (t : ℂ) :=
    fun t => (Complex.hasDerivAt_exp ((t : ℂ) * z)).comp (t : ℂ) (h_deriv_lin t)
  have h_re_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ((t : ℂ) * z).re ≤ M := fun t ht0 ht1 => by
    have hre : ((t : ℂ) * z).re = t * z.re := by simp [Complex.mul_re]
    rw [hre]
    rcases le_or_gt z.re 0 with hz0 | hz0
    · exact (mul_nonpos_of_nonneg_of_nonpos ht0 hz0).trans hM0
    · calc t * z.re ≤ 1 * z.re := mul_le_mul_of_nonneg_right ht1 hz0.le
        _ = z.re := one_mul _
        _ ≤ M := hMz
  have h_step1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖Complex.exp ((t : ℂ) * z) - 1‖ ≤ ‖z‖ * Real.exp M := fun t ht0 ht1 => by
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖Complex.exp ((s : ℂ) * z) * z‖ ≤ ‖z‖ * Real.exp M := by
      intro s hs
      rw [norm_mul, Complex.norm_exp, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h_re_le s hs.1 (hs.2.trans ht1)))
        (norm_nonneg z)
    have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (h_deriv_exp s).comp_ofReal.hasDerivWithinAt) hbound
      (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg ht0] at hmvt
    calc ‖Complex.exp ((t : ℂ) * z) - 1‖ ≤ ‖z‖ * Real.exp M * t := hmvt
      _ ≤ ‖z‖ * Real.exp M * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = ‖z‖ * Real.exp M := mul_one _
  have h_step2_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.exp ((t : ℂ) * z) * z - z‖ ≤ ‖z‖ ^ 2 * Real.exp M := fun t ht => by
    have hid : Complex.exp ((t : ℂ) * z) * z - z = (Complex.exp ((t : ℂ) * z) - 1) * z := by ring
    rw [hid, norm_mul, sq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h_step1 t ht.1 ht.2) (norm_nonneg z)
  have hmvt2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => ((h_deriv_exp s).sub (h_deriv_lin s)).comp_ofReal.hasDerivWithinAt)
    h_step2_bound (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [Pi.sub_apply, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one, sub_right_comm] using hmvt2

lemma pow_mul_exp_neg_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * Real.exp (-x) ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp x hx k
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
  have hfact : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfact] at h
  linarith

lemma gaussian_tail_bound {α u₀ : ℝ} (hα : 0 < α) (hu0 : 0 ≤ u₀) :
    |(∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α)| ≤
      Real.exp (-(1 / 2) * α * u₀ ^ 2) * √(2 * π / α) := by
  have hle : -u₀ ≤ u₀ := by linarith
  have hint : Integrable (fun u : ℝ => Real.exp (-α * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq hα
  have hgauss : ∫ u : ℝ, Real.exp (-α * u ^ 2) = √(π / α) := integral_gaussian α
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := -u₀) (b := u₀)) hint
  rw [← intervalIntegral.integral_of_le hle, hgauss] at hsplit
  have hsub : (∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α) =
      - ∫ u in (Set.Ioc (-u₀) u₀)ᶜ, Real.exp (-α * u ^ 2) := by linarith
  rw [hsub, abs_neg]
  have h_nonneg : 0 ≤ ∫ u in (Set.Ioc (-u₀) u₀)ᶜ, Real.exp (-α * u ^ 2) :=
    MeasureTheory.setIntegral_nonneg (measurableSet_Ioc.compl) fun _ _ => (Real.exp_pos _).le
  rw [abs_of_nonneg h_nonneg]
  have hint_half : Integrable (fun u : ℝ => Real.exp (-(α / 2) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by linarith)
  have hgauss_half : ∫ u : ℝ, Real.exp (-(α / 2) * u ^ 2) = √(2 * π / α) := by
    rw [integral_gaussian (α / 2)]
    congr 1; field_simp
  have hmono : ∫ u in (Set.Ioc (-u₀) u₀)ᶜ, Real.exp (-α * u ^ 2) ≤
      ∫ u in (Set.Ioc (-u₀) u₀)ᶜ, Real.exp (-(1 / 2) * α * u₀ ^ 2) *
        Real.exp (-(α / 2) * u ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on hint.integrableOn
      (hint_half.const_mul _).integrableOn measurableSet_Ioc.compl fun u hu => ?_
    have hu2 : u₀ ^ 2 ≤ u ^ 2 := by
      rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with h1 | h2
      · have : u₀ ≤ -u := by linarith
        simpa [sq] using mul_le_mul this this hu0 (by linarith)
      · have : u₀ ≤ u := h2.le
        exact pow_le_pow_left₀ hu0 this 2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hle_full : ∫ u in (Set.Ioc (-u₀) u₀)ᶜ, Real.exp (-(1 / 2) * α * u₀ ^ 2) *
        Real.exp (-(α / 2) * u ^ 2) ≤
      ∫ u : ℝ, Real.exp (-(1 / 2) * α * u₀ ^ 2) * Real.exp (-(α / 2) * u ^ 2) :=
    MeasureTheory.setIntegral_le_integral (hint_half.const_mul _)
      (Filter.Eventually.of_forall fun _ => by positivity)
  have hfull_eq : ∫ u : ℝ, Real.exp (-(1 / 2) * α * u₀ ^ 2) * Real.exp (-(α / 2) * u ^ 2) =
      Real.exp (-(1 / 2) * α * u₀ ^ 2) * √(2 * π / α) := by
    rw [MeasureTheory.integral_const_mul, hgauss_half]
  exact hmono.trans (hle_full.trans_eq hfull_eq)

lemma intervalIntegrable_B_an_mul_exp {r : ℝ} (hr : 0 < r) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => B_an (Complex.exp (-r + Complex.I * θ)) *
      Complex.exp (n * (r - Complex.I * θ))) volume a b := by
  have hq : ∀ θ : ℝ, ‖Complex.exp (-r + Complex.I * θ)‖ < 1 := fun θ => by
    rw [norm_exp_neg_add_I_mul]; exact Real.exp_lt_one_iff.mpr (by linarith)
  let F : ℕ → ℝ → ℂ := fun N θ =>
    B_partial N (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ))
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) (volume.restrict (Set.uIoc a b)) := fun N => by
    have hcont : Continuous (F N) := by
      unfold F B_partial
      refine Continuous.mul (Continuous.inv₀ ?_ ?_) (by continuity)
      · exact continuous_finsetProd _ fun k _ => by continuity
      · intro θ
        exact Finset.prod_ne_zero_iff.mpr fun k _ => mul_ne_zero
          (one_sub_pow_ne_zero (hq θ) (by omega)) (one_sub_pow_ne_zero (hq θ) (by omega))
    exact hcont.aestronglyMeasurable
  have hlim : ∀ᵐ θ ∂(volume.restrict (Set.uIoc a b)),
      Tendsto (fun N => F N θ) atTop
        (𝓝 (B_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ)))) :=
    Filter.Eventually.of_forall fun θ => (tendsto_B_partial (hq θ)).mul tendsto_const_nhds
  have haesm : AEStronglyMeasurable
      (fun θ : ℝ => B_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ)))
      (volume.restrict (Set.uIoc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas hlim
  have hbound : ∀ θ : ℝ,
      ‖B_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ))‖ ≤
        ‖B_an (Real.exp (-r) : ℂ)‖ * Real.exp (n * r) := fun θ => by
    rw [norm_mul]
    have hexp_norm : ‖Complex.exp (n * (r - Complex.I * θ))‖ = Real.exp (n * r) := by
      rw [Complex.norm_exp]; simp
    have hB_norm : ‖B_an (Complex.exp (-r + Complex.I * θ))‖ ≤ ‖B_an (Real.exp (-r) : ℂ)‖ := by
      refine le_of_tendsto (tendsto_B_partial (hq θ)).norm (Filter.Eventually.of_forall fun N => ?_)
      have h := norm_B_partial_le (hq θ) N
      rwa [norm_exp_neg_add_I_mul] at h
    rw [hexp_norm]
    exact mul_le_mul_of_nonneg_right hB_norm (Real.exp_pos _).le
  have hint_const : Integrable (fun _ : ℝ => ‖B_an (Real.exp (-r) : ℂ)‖ * Real.exp (n * r))
      (volume.restrict (Set.uIoc a b)) :=
    integrableOn_const (by simp)
  exact intervalIntegrable_iff.mpr (hint_const.mono' haesm (Filter.Eventually.of_forall hbound))

lemma intervalIntegrable_U_inf_mul_exp {r : ℝ} (hr : 0 < r) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => U_inf (Complex.exp (-r + Complex.I * θ)) *
      Complex.exp (n * (r - Complex.I * θ))) volume a b := by
  have hB := intervalIntegrable_B_an_mul_exp hr n a b
  have hcont : ContinuousOn (fun θ : ℝ => 1 - Complex.exp (-r + Complex.I * θ)) (Set.uIcc a b) :=
    (continuous_const.sub (by continuity)).continuousOn
  simpa [U_inf, mul_assoc] using hB.continuousOn_mul hcont

lemma intervalIntegrable_D_an_mul_exp {r : ℝ} (hr : 0 < r) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => D_an (Complex.exp (-r + Complex.I * θ)) *
      Complex.exp (n * (r - Complex.I * θ))) volume a b := by
  have hq : ∀ θ : ℝ, ‖Complex.exp (-r + Complex.I * θ)‖ < 1 := fun θ => by
    rw [norm_exp_neg_add_I_mul]; exact Real.exp_lt_one_iff.mpr (by linarith)
  let G : ℕ → ℝ → ℂ := fun M θ =>
    (1 - ∑ k ∈ Finset.range (2 * M), (-1 : ℂ) ^ k *
      (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
        U_an k (Complex.exp (-r + Complex.I * θ)))) * Complex.exp (n * (r - Complex.I * θ))
  have hG_meas : ∀ M : ℕ, AEStronglyMeasurable (G M) (volume.restrict (Set.uIoc a b)) := fun M => by
    have hUcont : ∀ k : ℕ, Continuous (fun θ : ℝ => U_an k (Complex.exp (-r + Complex.I * θ))) := fun k => by
      unfold U_an
      refine Continuous.inv₀ (continuous_finsetProd _ fun j _ => by continuity) fun θ => ?_
      exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
        (one_sub_pow_ne_zero (hq θ) (by omega)) (one_sub_pow_ne_zero (hq θ) (by omega))
    have hcont : Continuous (G M) := by
      refine Continuous.mul (Continuous.sub continuous_const ?_) (by continuity)
      exact continuous_finsetSum _ fun k _ =>
        Continuous.mul continuous_const ((hUcont (k + 1)).sub (hUcont k))
    exact hcont.aestronglyMeasurable
  have hlim : ∀ᵐ θ ∂(volume.restrict (Set.uIoc a b)),
      Tendsto (fun M => G M θ) atTop
        (𝓝 (D_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ)))) := by
    refine Filter.Eventually.of_forall fun θ => ?_
    refine Tendsto.mul ?_ tendsto_const_nhds
    have htwo : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun M hM => by omega⟩
    have hs_diff : Summable fun k : ℕ => (-1 : ℂ) ^ k *
        (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
          U_an k (Complex.exp (-r + Complex.I * θ))) := by
      rw [← summable_norm_iff]
      refine (summable_norm_U_an_diff (hq θ)).congr fun k => ?_
      simp [norm_pow]
    unfold D_an
    exact tendsto_const_nhds.sub (hs_diff.hasSum.tendsto_sum_nat.comp htwo)
  have haesm : AEStronglyMeasurable
      (fun θ : ℝ => D_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ)))
      (volume.restrict (Set.uIoc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hG_meas hlim
  let C_D : ℝ := (1 + 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 3) * Real.exp (n * r)
  have hbound : ∀ θ : ℝ,
      ‖D_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp (n * (r - Complex.I * θ))‖ ≤ C_D := by
    intro θ
    rw [norm_mul]
    have hexp_norm : ‖Complex.exp (n * (r - Complex.I * θ))‖ = Real.exp (n * r) := by
      rw [Complex.norm_exp]; simp
    have hD_norm : ‖D_an (Complex.exp (-r + Complex.I * θ))‖ ≤
        1 + 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 3 := by
      unfold D_an
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      gcongr
      have hnorm_sum : Summable fun k : ℕ => ‖(-1 : ℂ) ^ k *
          (U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
            U_an k (Complex.exp (-r + Complex.I * θ)))‖ := by
        refine (summable_norm_U_an_diff (hq θ)).congr fun k => ?_
        simp [norm_pow]
      have hgeom : Summable fun k : ℕ =>
          (3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 2) * (Real.exp (-r)) ^ k :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
      have hle := (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun k => ?_) hgeom)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))] at hle
        refine hle.trans_eq ?_
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_succ]
      · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have h := norm_U_an_diff_unif (hq θ) k
        rw [norm_exp_neg_add_I_mul] at h
        have hpow : Real.exp (-r) ^ (k + 2) ≤ Real.exp (-r) ^ k :=
          pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by omega)
        calc ‖U_an (k + 1) (Complex.exp (-r + Complex.I * θ)) -
              U_an k (Complex.exp (-r + Complex.I * θ))‖
            ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ * (3 * Real.exp (-r) ^ (k + 2)) / (1 - Real.exp (-r)) ^ 2 := h
          _ ≤ ‖U_inf (Real.exp (-r) : ℂ)‖ * (3 * Real.exp (-r) ^ k) / (1 - Real.exp (-r)) ^ 2 := by
              gcongr
          _ = 3 * ‖U_inf (Real.exp (-r) : ℂ)‖ / (1 - Real.exp (-r)) ^ 2 * Real.exp (-r) ^ k := by
              ring
    rw [hexp_norm]
    exact mul_le_mul_of_nonneg_right hD_norm (Real.exp_pos _).le
  have hint_const : Integrable (fun _ : ℝ => C_D) (volume.restrict (Set.uIoc a b)) :=
    integrableOn_const (by simp)
  exact intervalIntegrable_iff.mpr (hint_const.mono' haesm (Filter.Eventually.of_forall hbound))

lemma major_arc_z_prop {n : ℕ} (hn : 1 ≤ n) (hr100 : π / (2 * √(n : ℝ)) ≤ 1 / 100)
    {u : ℝ} (hu : |u| ≤ (π / (2 * √(n : ℝ))) ^ (1 / 4 : ℝ)) :
    let r : ℝ := π / (2 * √(n : ℝ))
    let α : ℝ := π * √(n : ℝ) / 2
    let w : ℂ := (r : ℂ) - Complex.I * (r * u)
    let z : ℂ := -Complex.I * α * u ^ 3 / (1 - Complex.I * u)
    0 < r ∧ 0 < α ∧ α⁻¹ ≤ r ∧ u ^ 2 ≤ 1 / 4 ∧
      (1 - Complex.I * (u : ℂ)) ≠ 0 ∧
      w = (r : ℂ) * (1 - Complex.I * u) ∧
      π ^ 2 / (4 * w) + (n : ℂ) * w = ((π * √(n : ℝ) : ℝ) : ℂ) - α * u ^ 2 + z ∧
      z.re ≤ (1 / 4 : ℝ) * α * u ^ 2 ∧
      (-((α : ℂ) * u ^ 2) + z).re ≤ -(1 / 2 : ℝ) * α * u ^ 2 ∧
      ‖Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)‖ ≤
        48 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
  intro r α w z
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hr0 : 0 < r := by simp only [r]; positivity
  have hα0 : 0 < α := by simp only [α]; positivity
  have hαr : α * r = π ^ 2 / 4 := by
    simp only [α, r]
    field_simp [hsqn.ne']
    ring
  have hαinv : α⁻¹ ≤ r := by
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have h1 : 1 ≤ α * r := by rw [hαr]; nlinarith
    rwa [inv_le_iff_one_le_mul₀' hα0]
  have hu0_le : r ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    have hpow : r ≤ (1 / 2 : ℝ) ^ (4 : ℕ) := by linarith
    have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hu_abs : |u| ≤ 1 / 2 := hu.trans hu0_le
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have h1u_ne : (1 - Complex.I * (u : ℂ)) ≠ 0 := by
    intro h
    have hre : (1 - Complex.I * (u : ℂ)).re = 0 := by simp [h]
    simp at hre
  have hw_eq : w = (r : ℂ) * (1 - Complex.I * u) := by
    simp only [w]; push_cast; ring
  have hnr_eq : (n : ℝ) * r = α := by
    simp only [r, α]
    have hns : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn0.le).symm
    nth_rw 1 [hns]
    field_simp [hsqn.ne']
  have hpir_eq : π ^ 2 / (4 * r) = α := by
    simp only [r, α]
    field_simp [hsqn.ne']
    ring
  have hexp_id : π ^ 2 / (4 * w) + (n : ℂ) * w = ((π * √(n : ℝ) : ℝ) : ℂ) - α * u ^ 2 + z := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have h1 : (π : ℂ) ^ 2 / (4 * w) = (α : ℂ) / (1 - Complex.I * u) := by
      rw [hw_eq, show (π : ℂ) ^ 2 / (4 * ((r : ℂ) * (1 - Complex.I * u))) =
          ((π ^ 2 / (4 * r) : ℝ) : ℂ) / (1 - Complex.I * u) by push_cast; field_simp [hr_ne, h1u_ne],
        hpir_eq]
    have h2 : (n : ℂ) * w = (α : ℂ) * (1 - Complex.I * u) := by
      rw [hw_eq, show (n : ℂ) * ((r : ℂ) * (1 - Complex.I * u)) =
          ((n * r : ℝ) : ℂ) * (1 - Complex.I * u) by push_cast; ring, hnr_eq]
    have h2α : ((π * √(n : ℝ) : ℝ) : ℂ) = 2 * (α : ℂ) := by
      simp only [α]; push_cast; ring
    rw [h1, h2, h2α]
    simp only [z]
    field_simp [h1u_ne]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hz_eq : z = ((α * u ^ 4 / (1 + u ^ 2) : ℝ) : ℂ) +
      Complex.I * ((-α * u ^ 3 / (1 + u ^ 2) : ℝ) : ℂ) := by
    have hden : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    have hdenC : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden
    simp only [z]
    rw [div_eq_iff h1u_ne]
    push_cast
    field_simp [hdenC]
    ring_nf
    simp [Complex.I_sq]
  have hz_re_eq : z.re = α * u ^ 4 / (1 + u ^ 2) := by
    rw [hz_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hz_re_le : z.re ≤ (1 / 4 : ℝ) * α * u ^ 2 := by
    rw [hz_re_eq]
    have h1u2 : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
    calc α * u ^ 4 / (1 + u ^ 2) ≤ α * u ^ 4 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one h1u2
      _ = α * u ^ 2 * u ^ 2 := by ring
      _ ≤ α * u ^ 2 * (1 / 4) := by gcongr
      _ = (1 / 4 : ℝ) * α * u ^ 2 := by ring
  have hexp_re_le : (-((α : ℂ) * u ^ 2) + z).re ≤ -(1 / 2 : ℝ) * α * u ^ 2 := by
    have hre : (-((α : ℂ) * u ^ 2) + z).re = -α * u ^ 2 + α * u ^ 4 / (1 + u ^ 2) := by
      rw [Complex.add_re, hz_re_eq,
        show -((α : ℂ) * (u : ℂ) ^ 2) = ((-α * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hden : 0 < 1 + u ^ 2 := by positivity
    have hid : -α * u ^ 2 + α * u ^ 4 / (1 + u ^ 2) = -α * u ^ 2 / (1 + u ^ 2) := by
      field_simp [hden.ne']; ring
    rw [hre, hid]
    have h1u2_le : 1 + u ^ 2 ≤ 2 := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [show 0 ≤ α * u ^ 2 by positivity]
  have hrem_le : ‖Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)‖ ≤
      48 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
    have h_mvt := norm_cexp_sub_one_sub_le z (by positivity : 0 ≤ (1 / 4 : ℝ) * α * u ^ 2) hz_re_le
    have h1u_ge : 1 ≤ ‖1 - Complex.I * (u : ℂ)‖ := by
      have h := Complex.re_le_norm (1 - Complex.I * (u : ℂ))
      simpa using h
    have hz_norm : ‖z‖ ≤ α * |u| ^ 3 := by
      simp only [z, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hα0.le, norm_pow, Real.norm_eq_abs]
      exact div_le_self (by positivity) h1u_ge
    have hz_sq : ‖z‖ ^ 2 ≤ α ^ 2 * u ^ 6 := by
      calc ‖z‖ ^ 2 ≤ (α * |u| ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        _ = α ^ 2 * (|u| ^ 2) ^ 3 := by ring
        _ = α ^ 2 * u ^ 6 := by rw [sq_abs]; ring
    have hre_exp : (-((α : ℂ) * u ^ 2)).re = -α * u ^ 2 := by
      rw [show -((α : ℂ) * (u : ℂ) ^ 2) = ((-α * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have h_tail : (α * u ^ 2) ^ 3 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ 48 := by
      have hx := pow_mul_exp_neg_le 3 (by positivity : 0 ≤ (1 / 2 : ℝ) * α * u ^ 2)
      have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      rw [hfact] at hx
      have h_eq : (α * u ^ 2) ^ 3 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) =
          8 * (((1 / 2 : ℝ) * α * u ^ 2) ^ 3 * Real.exp (-((1 / 2 : ℝ) * α * u ^ 2))) := by
        rw [show -(1 / 2 : ℝ) * α * u ^ 2 = -((1 / 2 : ℝ) * α * u ^ 2) by ring]
        ring
      linarith
    rw [norm_mul, Complex.norm_exp, hre_exp]
    calc Real.exp (-α * u ^ 2) * ‖Complex.exp z - 1 - z‖
        ≤ Real.exp (-α * u ^ 2) * (‖z‖ ^ 2 * Real.exp ((1 / 4 : ℝ) * α * u ^ 2)) := by gcongr
      _ = ‖z‖ ^ 2 * (Real.exp (-α * u ^ 2) * Real.exp ((1 / 4 : ℝ) * α * u ^ 2)) := by ring
      _ = ‖z‖ ^ 2 * Real.exp (-(3 / 4 : ℝ) * α * u ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (α ^ 2 * u ^ 6) * Real.exp (-(3 / 4 : ℝ) * α * u ^ 2) := by gcongr
      _ = α⁻¹ * ((α * u ^ 2) ^ 3 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) *
            Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
          have h1 : Real.exp (-(3 / 4 : ℝ) * α * u ^ 2) =
              Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1]
          field_simp [hα0.ne']
      _ ≤ r * 48 * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by gcongr
      _ = 48 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by ring
  exact ⟨hr0, hα0, hαinv, hu2, h1u_ne, hw_eq, hexp_id, hz_re_le, hexp_re_le, hrem_le⟩

lemma major_arc_B_an_norm_bound {n : ℕ} (hn : 1 ≤ n) (hr100 : π / (2 * √(n : ℝ)) ≤ 1 / 100)
    {u : ℝ} (hu : |u| ≤ (π / (2 * √(n : ℝ))) ^ (1 / 4 : ℝ)) :
    let r : ℝ := π / (2 * √(n : ℝ))
    let α : ℝ := π * √(n : ℝ) / 2
    let w : ℂ := (r : ℂ) - Complex.I * (r * u)
    ‖B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)‖ ≤
      (4 * r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by
  intro r α w
  obtain ⟨hr0, hα0, _, hu2, _, hw_eq, hexp_id, _, hexp_re_le, _⟩ :=
    major_arc_z_prop hn hr100 hu
  change w = (r : ℂ) * (1 - Complex.I * u) at hw_eq
  have hB := B_an_exp_neg_eq (w := w) (by simp [w]; exact hr0)
  have hθ_le : |r * u| ≤ r := by
    rw [abs_mul, abs_of_pos hr0]
    have : |u| ≤ 1 := by
      have : |u| ≤ 1 / 2 := hu.trans (by
        have hpow : r ≤ (1 / 2 : ℝ) ^ (4 : ℕ) := by linarith
        have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
        norm_num at h; exact h)
      linarith
    nlinarith
  have hmaj := B_an_major_arc hr0 (by linarith) hθ_le
  let E_fac : ℂ := Complex.exp (-w / 8) *
    (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹
  have hE_norm : ‖E_fac‖ ≤ 2 := by
    have h1 : ‖E_fac - 1‖ ≤ 20 * r := by
      simpa only [E_fac, w, Complex.ofReal_mul] using hmaj
    have h2 : ‖E_fac‖ ≤ ‖E_fac - 1‖ + 1 := by
      have := norm_add_le (E_fac - 1) 1
      simpa using this
    linarith
  have h_prod_eq : B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w) =
      ((r / (π * √2) * Real.exp (π * √(n : ℝ)) : ℝ) : ℂ) *
        ((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) +
          (-Complex.I * α * u ^ 3 / (1 - Complex.I * u))) * E_fac) := by
    rw [hB]
    have h_exp : Complex.exp (π ^ 2 / (4 * w) - w / 8) * Complex.exp ((n : ℂ) * w) =
        Complex.exp (π ^ 2 / (4 * w) + (n : ℂ) * w) * Complex.exp (-w / 8) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc (w / (π * (Real.sqrt 2 : ℂ))) * Complex.exp (π ^ 2 / (4 * w) - w / 8) *
          (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ *
          Complex.exp ((n : ℂ) * w)
        = (w / (π * (Real.sqrt 2 : ℂ))) *
            (Complex.exp (π ^ 2 / (4 * w) - w / 8) * Complex.exp ((n : ℂ) * w)) *
            (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ := by ring
      _ = (w / (π * (Real.sqrt 2 : ℂ))) *
            Complex.exp (π ^ 2 / (4 * w) + (n : ℂ) * w) * E_fac := by
          rw [h_exp]; simp only [E_fac]; ring
      _ = ((r : ℂ) / (π * (Real.sqrt 2 : ℂ))) * (1 - Complex.I * u) *
            (Complex.exp (((π * √(n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-((α : ℂ) * u ^ 2) + (-Complex.I * α * u ^ 3 / (1 - Complex.I * u)))) *
            E_fac := by
          rw [hexp_id, show ((π * √(n : ℝ) : ℝ) : ℂ) - α * u ^ 2 +
            (-Complex.I * α * u ^ 3 / (1 - Complex.I * u)) =
            ((π * √(n : ℝ) : ℝ) : ℂ) + (-((α : ℂ) * u ^ 2) +
            (-Complex.I * α * u ^ 3 / (1 - Complex.I * u))) by ring, Complex.exp_add, hw_eq]
          ring
      _ = ((r / (π * √2) * Real.exp (π * √(n : ℝ)) : ℝ) : ℂ) *
            ((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) +
              (-Complex.I * α * u ^ 3 / (1 - Complex.I * u))) * E_fac) := by
          rw [← Complex.ofReal_exp]; push_cast; ring
  have h1u_norm : ‖1 - Complex.I * (u : ℂ)‖ ≤ 2 := by
    have hsq : ‖1 - Complex.I * (u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    nlinarith [norm_nonneg (1 - Complex.I * (u : ℂ))]
  have h_pref_pos : 0 ≤ r / (π * √2) * Real.exp (π * √(n : ℝ)) := by positivity
  rw [h_prod_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_pref_pos, norm_mul, norm_mul,
    Complex.norm_exp]
  calc (r / (π * √2) * Real.exp (π * √(n : ℝ))) *
        (‖1 - Complex.I * (u : ℂ)‖ *
          Real.exp (-((α : ℂ) * u ^ 2) + (-Complex.I * α * u ^ 3 / (1 - Complex.I * u))).re * ‖E_fac‖)
      ≤ (r / (π * √2) * Real.exp (π * √(n : ℝ))) *
          (2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) * 2) := by
        gcongr
    _ = (4 * r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by
        ring

lemma major_arc_b_pointwise {n : ℕ} (hn : 1 ≤ n) (hr100 : π / (2 * √(n : ℝ)) ≤ 1 / 100)
    {u : ℝ} (hu : |u| ≤ (π / (2 * √(n : ℝ))) ^ (1 / 4 : ℝ)) :
    let r : ℝ := π / (2 * √(n : ℝ))
    let α : ℝ := π * √(n : ℝ) / 2
    let w : ℂ := (r : ℂ) - Complex.I * (r * u)
    |(B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)).re -
        (r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)| ≤
      (136 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
  intro r α w
  obtain ⟨hr0, _, _, hu2, h1u_ne, hw_eq, hexp_id, _, hexp_re_le, hrem_le⟩ :=
    major_arc_z_prop hn hr100 hu
  change w = (r : ℂ) * (1 - Complex.I * u) at hw_eq
  have hB := B_an_exp_neg_eq (w := w) (by simp [w]; exact hr0)
  have hθ_le : |r * u| ≤ r := by
    rw [abs_mul, abs_of_pos hr0]
    have : |u| ≤ 1 := by
      have : |u| ≤ 1 / 2 := hu.trans (by
        have hpow : r ≤ (1 / 2 : ℝ) ^ (4 : ℕ) := by linarith
        have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
        norm_num at h; exact h)
      linarith
    nlinarith
  have hmaj := B_an_major_arc hr0 (by linarith) hθ_le
  let z : ℂ := -Complex.I * α * u ^ 3 / (1 - Complex.I * u)
  let E_fac : ℂ := Complex.exp (-w / 8) *
    (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹
  have hE_sub : ‖E_fac - 1‖ ≤ 20 * r := by
    simpa only [E_fac, w, Complex.ofReal_mul] using hmaj
  have h_prod_eq : B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w) =
      ((r / (π * √2) * Real.exp (π * √(n : ℝ)) : ℝ) : ℂ) *
        ((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac) := by
    rw [hB]
    have h_exp : Complex.exp (π ^ 2 / (4 * w) - w / 8) * Complex.exp ((n : ℂ) * w) =
        Complex.exp (π ^ 2 / (4 * w) + (n : ℂ) * w) * Complex.exp (-w / 8) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc (w / (π * (Real.sqrt 2 : ℂ))) * Complex.exp (π ^ 2 / (4 * w) - w / 8) *
          (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ *
          Complex.exp ((n : ℂ) * w)
        = (w / (π * (Real.sqrt 2 : ℂ))) *
            (Complex.exp (π ^ 2 / (4 * w) - w / 8) * Complex.exp ((n : ℂ) * w)) *
            (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ := by ring
      _ = (w / (π * (Real.sqrt 2 : ℂ))) *
            Complex.exp (π ^ 2 / (4 * w) + (n : ℂ) * w) * E_fac := by
          rw [h_exp]; simp only [E_fac]; ring
      _ = ((r : ℂ) / (π * (Real.sqrt 2 : ℂ))) * (1 - Complex.I * u) *
            (Complex.exp (((π * √(n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-((α : ℂ) * u ^ 2) + z)) * E_fac := by
          rw [hexp_id, show ((π * √(n : ℝ) : ℝ) : ℂ) - α * u ^ 2 + z =
            ((π * √(n : ℝ) : ℝ) : ℂ) + (-((α : ℂ) * u ^ 2) + z) by ring, Complex.exp_add, hw_eq]
          ring
      _ = ((r / (π * √2) * Real.exp (π * √(n : ℝ)) : ℝ) : ℂ) *
            ((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac) := by
          rw [← Complex.ofReal_exp]; push_cast; ring
  have h1z_re : ((1 - Complex.I * (u : ℂ)) * (1 + z) *
      ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re = Real.exp (-α * u ^ 2) := by
    have h1z : (1 - Complex.I * (u : ℂ)) * (1 + z) =
        1 - Complex.I * u - Complex.I * α * u ^ 3 := by
      simp only [z]; field_simp [h1u_ne]; ring
    rw [h1z, show (1 - Complex.I * (u : ℂ) - Complex.I * (α : ℂ) * (u : ℂ) ^ 3) *
        ((Real.exp (-α * u ^ 2) : ℝ) : ℂ) =
        ((Real.exp (-α * u ^ 2) : ℝ) : ℂ) +
          Complex.I * ((((-u - α * u ^ 3) * Real.exp (-α * u ^ 2) : ℝ) : ℂ)) by push_cast; ring]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h_diff_id : (1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
      (1 - Complex.I * (u : ℂ)) * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ) =
      (1 - Complex.I * u) * (Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)) +
        (1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * (E_fac - 1) := by
    rw [Complex.exp_add, show ((Real.exp (-α * u ^ 2) : ℝ) : ℂ) =
      Complex.exp (-((α : ℂ) * u ^ 2)) by rw [Complex.ofReal_exp]; push_cast; ring]
    ring
  have h1u_norm : ‖1 - Complex.I * (u : ℂ)‖ ≤ 2 := by
    have hsq : ‖1 - Complex.I * (u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    nlinarith [norm_nonneg (1 - Complex.I * (u : ℂ))]
  have hexp_quarter : Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u, show 0 ≤ α by positivity])
  have h_inner_norm : ‖(1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
      (1 - Complex.I * (u : ℂ)) * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)‖ ≤
      136 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
    rw [h_diff_id]
    calc ‖(1 - Complex.I * u) * (Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)) +
            (1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * (E_fac - 1)‖
        ≤ ‖(1 - Complex.I * u) * (Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z))‖ +
            ‖(1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * (E_fac - 1)‖ :=
          norm_add_le _ _
      _ = ‖1 - Complex.I * (u : ℂ)‖ *
              ‖Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)‖ +
            ‖1 - Complex.I * (u : ℂ)‖ * Real.exp (-((α : ℂ) * u ^ 2) + z).re * ‖E_fac - 1‖ := by
          rw [norm_mul (1 - Complex.I * (u : ℂ)), norm_mul ((1 - Complex.I * (u : ℂ)) * _),
            norm_mul (1 - Complex.I * (u : ℂ)), Complex.norm_exp]
      _ ≤ 2 * (48 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) +
            2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) * (20 * r) := by gcongr
      _ ≤ 2 * (48 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) +
            2 * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) * (20 * r) := by gcongr
      _ = 136 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by ring
  have h_pref_pos : 0 ≤ r / (π * √2) * Real.exp (π * √(n : ℝ)) := by positivity
  rw [h_prod_eq, Complex.re_ofReal_mul]
  have hsub_eq : (r / (π * √2) * Real.exp (π * √(n : ℝ))) *
        ((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac).re -
        (r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2) =
      (r / (π * √2) * Real.exp (π * √(n : ℝ))) *
        (((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
          (1 - Complex.I * (u : ℂ)) * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re) := by
    rw [Complex.sub_re, h1z_re]; ring
  rw [hsub_eq, abs_mul, abs_of_nonneg h_pref_pos]
  calc (r / (π * √2) * Real.exp (π * √(n : ℝ))) *
        |((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
          (1 - Complex.I * (u : ℂ)) * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re|
      ≤ (r / (π * √2) * Real.exp (π * √(n : ℝ))) *
          ‖(1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
            (1 - Complex.I * (u : ℂ)) * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) h_pref_pos
    _ ≤ (r / (π * √2) * Real.exp (π * √(n : ℝ))) *
          (136 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) :=
        mul_le_mul_of_nonneg_left h_inner_norm h_pref_pos
    _ = (136 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
        ring

lemma major_arc_U_inf_norm_bound {n : ℕ} (hn : 1 ≤ n) (hr100 : π / (2 * √(n : ℝ)) ≤ 1 / 100)
    {u : ℝ} (hu : |u| ≤ (π / (2 * √(n : ℝ))) ^ (1 / 4 : ℝ)) :
    let r : ℝ := π / (2 * √(n : ℝ))
    let α : ℝ := π * √(n : ℝ) / 2
    let w : ℂ := (r : ℂ) - Complex.I * (r * u)
    ‖U_inf (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)‖ ≤
      (16 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by
  intro r α w
  obtain ⟨hr0, _, _, hu2, _, hw_eq, _, _, _, _⟩ := major_arc_z_prop hn hr100 hu
  change w = (r : ℂ) * (1 - Complex.I * u) at hw_eq
  have hw_norm : ‖-w‖ ≤ 2 * r := by
    rw [norm_neg, hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hsq : ‖1 - Complex.I * (u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h1u : ‖1 - Complex.I * (u : ℂ)‖ ≤ 2 := by nlinarith [norm_nonneg (1 - Complex.I * (u : ℂ))]
    exact (mul_le_mul_of_nonneg_left h1u hr0.le).trans_eq (mul_comm _ _)
  have h1w : ‖1 - Complex.exp (-w)‖ ≤ 4 * r := by
    have h := Complex.norm_exp_sub_one_le (hw_norm.trans (by linarith))
    rw [norm_sub_rev]
    linarith
  have hB := major_arc_B_an_norm_bound hn hr100 hu
  have hU_eq : U_inf (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w) =
      (1 - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)) := by
    unfold U_inf; ring
  rw [hU_eq, norm_mul]
  calc ‖1 - Complex.exp (-w)‖ * ‖B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)‖
      ≤ (4 * r) * ((4 * r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) :=
        mul_le_mul h1w hB (norm_nonneg _) (by positivity)
    _ = (16 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by
        ring

lemma major_arc_U_inf_pointwise {n : ℕ} (hn : 1 ≤ n) (hr100 : π / (2 * √(n : ℝ)) ≤ 1 / 100)
    {u : ℝ} (hu : |u| ≤ (π / (2 * √(n : ℝ))) ^ (1 / 4 : ℝ)) :
    let r : ℝ := π / (2 * √(n : ℝ))
    let α : ℝ := π * √(n : ℝ) / 2
    let w : ℂ := (r : ℂ) - Complex.I * (r * u)
    |(U_inf (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)).re -
        (r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)| ≤
      (154 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
  intro r α w
  obtain ⟨hr0, hα0, hαinv, hu2, h1u_ne, hw_eq, hexp_id, _, hexp_re_le, hrem_le⟩ :=
    major_arc_z_prop hn hr100 hu
  change w = (r : ℂ) * (1 - Complex.I * u) at hw_eq
  have hB := B_an_exp_neg_eq (w := w) (by simp [w]; exact hr0)
  have hθ_le : |r * u| ≤ r := by
    rw [abs_mul, abs_of_pos hr0]
    have : |u| ≤ 1 := by
      have : |u| ≤ 1 / 2 := hu.trans (by
        have hpow : r ≤ (1 / 2 : ℝ) ^ (4 : ℕ) := by linarith
        have h := Real.rpow_le_rpow hr0.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
        norm_num at h; exact h)
      linarith
    nlinarith
  have hmaj := B_an_major_arc hr0 (by linarith) hθ_le
  let z : ℂ := -Complex.I * α * u ^ 3 / (1 - Complex.I * u)
  let E_fac : ℂ := Complex.exp (-w / 8) *
    (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹
  have hE_sub : ‖E_fac - 1‖ ≤ 20 * r := by
    simpa only [E_fac, w, Complex.ofReal_mul] using hmaj
  have h_B_eq : B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w) =
      ((r / (π * √2) * Real.exp (π * √(n : ℝ)) : ℝ) : ℂ) *
        ((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac) := by
    rw [hB]
    have h_exp : Complex.exp (π ^ 2 / (4 * w) - w / 8) * Complex.exp ((n : ℂ) * w) =
        Complex.exp (π ^ 2 / (4 * w) + (n : ℂ) * w) * Complex.exp (-w / 8) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc (w / (π * (Real.sqrt 2 : ℂ))) * Complex.exp (π ^ 2 / (4 * w) - w / 8) *
          (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ *
          Complex.exp ((n : ℂ) * w)
        = (w / (π * (Real.sqrt 2 : ℂ))) *
            (Complex.exp (π ^ 2 / (4 * w) - w / 8) * Complex.exp ((n : ℂ) * w)) *
            (qProd (Complex.exp (-4 * π ^ 2 / w)) * qProd (Complex.exp (-2 * π ^ 2 / w)))⁻¹ := by ring
      _ = (w / (π * (Real.sqrt 2 : ℂ))) *
            Complex.exp (π ^ 2 / (4 * w) + (n : ℂ) * w) * E_fac := by
          rw [h_exp]; simp only [E_fac]; ring
      _ = ((r : ℂ) / (π * (Real.sqrt 2 : ℂ))) * (1 - Complex.I * u) *
            (Complex.exp (((π * √(n : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-((α : ℂ) * u ^ 2) + z)) * E_fac := by
          rw [hexp_id, show ((π * √(n : ℝ) : ℝ) : ℂ) - α * u ^ 2 + z =
            ((π * √(n : ℝ) : ℝ) : ℂ) + (-((α : ℂ) * u ^ 2) + z) by ring, Complex.exp_add, hw_eq]
          ring
      _ = ((r / (π * √2) * Real.exp (π * √(n : ℝ)) : ℝ) : ℂ) *
            ((1 - Complex.I * u) * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac) := by
          rw [← Complex.ofReal_exp]; push_cast; ring
  have hw_sq : ‖-w‖ ^ 2 ≤ 2 * r ^ 2 := by
    rw [norm_neg, hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow]
    have hsq : ‖1 - Complex.I * (u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hsq]
    nlinarith
  have hw_le1 : ‖-w‖ ≤ 1 := by
    have : 2 * r ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg (-w)]
  have herr_w_norm : ‖1 - w - Complex.exp (-w)‖ ≤ 2 * r ^ 2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le hw_le1
    have hid : 1 - w - Complex.exp (-w) = -(Complex.exp (-w) - 1 - (-w)) := by ring
    rw [hid, norm_neg]
    exact h.trans hw_sq
  have h1u_sq : ‖1 - Complex.I * (u : ℂ)‖ ^ 2 ≤ 2 := by
    have hsq : ‖1 - Complex.I * (u : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    linarith
  have hexp_quarter : Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u, show 0 ≤ α by positivity])
  have h_U_split : U_inf (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w) =
      w * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)) +
        (1 - w - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)) := by
    unfold U_inf; ring
  have h1z2_re : ((1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) *
      ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re =
      (1 - u ^ 2 - α * u ^ 4) * Real.exp (-α * u ^ 2) := by
    have h1z2 : (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) =
        ((1 - u ^ 2 - α * u ^ 4 : ℝ) : ℂ) + Complex.I * ((-2 * u - α * u ^ 3 : ℝ) : ℂ) := by
      simp only [z]; field_simp [h1u_ne]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [h1z2, show (((1 - u ^ 2 - α * u ^ 4 : ℝ) : ℂ) +
          Complex.I * ((-2 * u - α * u ^ 3 : ℝ) : ℂ)) *
          ((Real.exp (-α * u ^ 2) : ℝ) : ℂ) =
        (((1 - u ^ 2 - α * u ^ 4) * Real.exp (-α * u ^ 2) : ℝ) : ℂ) +
          Complex.I * ((((-2 * u - α * u ^ 3) * Real.exp (-α * u ^ 2) : ℝ) : ℂ)) by
        push_cast; ring]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h_poly_err : (u ^ 2 + α * u ^ 4) * Real.exp (-α * u ^ 2) ≤
      10 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
    have hx0 : 0 ≤ (1 / 2 : ℝ) * α * u ^ 2 := by positivity
    have hx1 := pow_mul_exp_neg_le 1 hx0
    have hx2 := pow_mul_exp_neg_le 2 hx0
    have hu2_le : u ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ 2 * r := by
      have h1 : α * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ 2 := by
        have hx1' : (1 / 2 : ℝ) * α * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ 1 := by
          rw [show -(1 / 2 : ℝ) * α * u ^ 2 = -((1 / 2 : ℝ) * α * u ^ 2) by ring]
          simpa using hx1
        linarith
      calc u ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)
          = α⁻¹ * (α * u ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
        _ ≤ r * 2 := by gcongr
        _ = 2 * r := by ring
    have hu4_le : α * u ^ 4 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ 8 * r := by
      have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [hfact] at hx2
      have h1 : (α * u ^ 2) ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤ 8 := by
        have h_eq : (α * u ^ 2) ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) =
            4 * (((1 / 2 : ℝ) * α * u ^ 2) ^ 2 * Real.exp (-((1 / 2 : ℝ) * α * u ^ 2))) := by
          rw [show -(1 / 2 : ℝ) * α * u ^ 2 = -((1 / 2 : ℝ) * α * u ^ 2) by ring]
          ring
        linarith
      calc α * u ^ 4 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)
          = α⁻¹ * ((α * u ^ 2) ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) := by
            field_simp [hα0.ne']
        _ ≤ r * 8 := by gcongr
        _ = 8 * r := by ring
    have hexp_split : Real.exp (-α * u ^ 2) =
        Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (u ^ 2 + α * u ^ 4) * Real.exp (-α * u ^ 2)
        = (u ^ 2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) +
            α * u ^ 4 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) *
              Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by
          rw [hexp_split]; ring
      _ ≤ (2 * r + 8 * r) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by gcongr
      _ = 10 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by ring
  have h_wB_eq : w * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)) =
      ((r ^ 2 / (π * √2) * Real.exp (π * √(n : ℝ)) : ℝ) : ℂ) *
        ((1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac) := by
    rw [h_B_eq, hw_eq]
    push_cast; ring
  have h_diff_id : (1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
      (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ) =
      (1 - Complex.I * u) ^ 2 * (Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)) +
        (1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * (E_fac - 1) := by
    rw [Complex.exp_add, show ((Real.exp (-α * u ^ 2) : ℝ) : ℂ) =
      Complex.exp (-((α : ℂ) * u ^ 2)) by rw [Complex.ofReal_exp]; push_cast; ring]
    ring
  have h_inner_norm : ‖(1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
      (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)‖ ≤
      136 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
    rw [h_diff_id]
    calc ‖(1 - Complex.I * u) ^ 2 * (Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)) +
            (1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * (E_fac - 1)‖
        ≤ ‖(1 - Complex.I * u) ^ 2 * (Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z))‖ +
            ‖(1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * (E_fac - 1)‖ :=
          norm_add_le _ _
      _ = ‖1 - Complex.I * (u : ℂ)‖ ^ 2 *
              ‖Complex.exp (-((α : ℂ) * u ^ 2)) * (Complex.exp z - 1 - z)‖ +
            ‖1 - Complex.I * (u : ℂ)‖ ^ 2 * Real.exp (-((α : ℂ) * u ^ 2) + z).re * ‖E_fac - 1‖ := by
          rw [norm_mul ((1 - Complex.I * (u : ℂ)) ^ 2),
            norm_mul (((1 - Complex.I * (u : ℂ)) ^ 2) * _),
            norm_mul ((1 - Complex.I * (u : ℂ)) ^ 2), norm_pow, Complex.norm_exp]
      _ ≤ 2 * (48 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) +
            2 * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) * (20 * r) := by gcongr
      _ ≤ 2 * (48 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) +
            2 * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) * (20 * r) := by gcongr
      _ = 136 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by ring
  have h_pref_pos : 0 ≤ r ^ 2 / (π * √2) * Real.exp (π * √(n : ℝ)) := by positivity
  have h_term1 : |(w * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re -
      (r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)| ≤
      (146 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
    rw [h_wB_eq, Complex.re_ofReal_mul]
    have hsplit : (r ^ 2 / (π * √2) * Real.exp (π * √(n : ℝ))) *
          ((1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac).re -
          (r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2) =
        (r ^ 2 / (π * √2) * Real.exp (π * √(n : ℝ))) *
          ((((1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
            (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re) -
              (u ^ 2 + α * u ^ 4) * Real.exp (-α * u ^ 2)) := by
      have hre := h1z2_re
      rw [Complex.sub_re, hre]
      ring
    rw [hsplit, abs_mul, abs_of_nonneg h_pref_pos]
    have h_abs_in : |((1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
          (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re -
          (u ^ 2 + α * u ^ 4) * Real.exp (-α * u ^ 2)| ≤
        146 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
      calc |((1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
              (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re -
              (u ^ 2 + α * u ^ 4) * Real.exp (-α * u ^ 2)|
          ≤ |((1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
                (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)).re| +
              |(u ^ 2 + α * u ^ 4) * Real.exp (-α * u ^ 2)| := abs_sub _ _
        _ ≤ ‖(1 - Complex.I * u) ^ 2 * Complex.exp (-((α : ℂ) * u ^ 2) + z) * E_fac -
                (1 - Complex.I * (u : ℂ)) ^ 2 * (1 + z) * ((Real.exp (-α * u ^ 2) : ℝ) : ℂ)‖ +
              (u ^ 2 + α * u ^ 4) * Real.exp (-α * u ^ 2) := by
            gcongr
            · exact Complex.abs_re_le_norm _
            · rw [abs_of_nonneg (by positivity)]
        _ ≤ 136 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) +
              10 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := add_le_add h_inner_norm h_poly_err
        _ = 146 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by ring
    calc (r ^ 2 / (π * √2) * Real.exp (π * √(n : ℝ))) * _
        ≤ (r ^ 2 / (π * √2) * Real.exp (π * √(n : ℝ))) *
            (146 * r * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) :=
          mul_le_mul_of_nonneg_left h_abs_in h_pref_pos
      _ = (146 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
          ring
  have h_term2 : |((1 - w - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re| ≤
      (8 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
    have hB_norm := major_arc_B_an_norm_bound hn hr100 hu
    calc |((1 - w - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re|
        ≤ ‖(1 - w - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖1 - w - Complex.exp (-w)‖ * ‖B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w)‖ :=
          norm_mul _ _
      _ ≤ (2 * r ^ 2) *
            ((4 * r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) :=
          mul_le_mul herr_w_norm hB_norm (norm_nonneg _) (by positivity)
      _ ≤ (2 * r ^ 2) *
            ((4 * r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) := by
          gcongr
      _ = (8 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
          ring
  rw [h_U_split, Complex.add_re]
  calc |(w * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re +
          ((1 - w - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re -
          (r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)|
      = |((w * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re -
            (r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)) +
          ((1 - w - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re| := by
        congr 1; ring
    _ ≤ |(w * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re -
            (r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)| +
          |((1 - w - Complex.exp (-w)) * (B_an (Complex.exp (-w)) * Complex.exp ((n : ℂ) * w))).re| :=
        abs_add_le _ _
    _ ≤ (146 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) +
          (8 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) :=
        add_le_add h_term1 h_term2
    _ = (154 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
        ring

lemma exp_neg_c_r_inv_sqrt_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Real.exp (-c * r ^ (-(1 / 2 : ℝ))) ≤ ((14 : ℕ).factorial / c ^ 14) * r ^ 7 := by
  have hx : 0 ≤ c * r ^ (-(1 / 2 : ℝ)) := by positivity
  have h := pow_mul_exp_neg_le 14 hx
  have hrpow : (r ^ (-(1 / 2 : ℝ))) ^ (14 : ℕ) = (r ^ (7 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hc14 : 0 < c ^ 14 := pow_pos hc 14
  have hr7 : 0 < r ^ 7 := pow_pos hr 7
  have h1 : c ^ 14 * (r ^ 7)⁻¹ * Real.exp (-c * r ^ (-(1 / 2 : ℝ))) ≤ ((14 : ℕ).factorial : ℝ) := by
    rw [mul_pow, hrpow, show -(c * r ^ (-(1 / 2 : ℝ))) = -c * r ^ (-(1 / 2 : ℝ)) by ring] at h
    exact h
  have hpos : 0 < c ^ 14 * (r ^ 7)⁻¹ := by positivity
  calc Real.exp (-c * r ^ (-(1 / 2 : ℝ)))
      = (c ^ 14 * (r ^ 7)⁻¹)⁻¹ * (c ^ 14 * (r ^ 7)⁻¹ * Real.exp (-c * r ^ (-(1 / 2 : ℝ)))) := by
        field_simp [hpos.ne']
    _ ≤ (c ^ 14 * (r ^ 7)⁻¹)⁻¹ * ((14 : ℕ).factorial : ℝ) := by gcongr
    _ = ((14 : ℕ).factorial / c ^ 14) * r ^ 7 := by field_simp [hc14.ne', hr7.ne']

lemma integral_exp_neg_mul_sq_le {a u₀ : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u₀) :
    ∫ u in (-u₀)..u₀, Real.exp (-a * u ^ 2) ≤ √(π / a) := by
  have hle : -u₀ ≤ u₀ := by linarith
  rw [intervalIntegral.integral_of_le hle]
  calc ∫ u in Set.Ioc (-u₀) u₀, Real.exp (-a * u ^ 2)
      ≤ ∫ u : ℝ, Real.exp (-a * u ^ 2) :=
        MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq ha)
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = √(π / a) := integral_gaussian a

lemma gaussian_tail_bound_r {n : ℕ} (hn : 1 ≤ n) :
    let r : ℝ := π / (2 * √(n : ℝ))
    let α : ℝ := π * √(n : ℝ) / 2
    let u₀ : ℝ := r ^ (1 / 4 : ℝ)
    |(∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α)| ≤
      (128 / π ^ 4) * r * √(2 * π / α) := by
  intro r α u₀
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hr0 : 0 < r := by simp only [r]; positivity
  have hα0 : 0 < α := by simp only [α]; positivity
  have hu0 : 0 ≤ u₀ := by simp only [u₀]; positivity
  have htail := gaussian_tail_bound (u₀ := u₀) hα0 hu0
  have hαr : α * r = π ^ 2 / 4 := by
    simp only [α, r]
    field_simp [hsqn.ne']
    ring
  have hu0_4 : (u₀ ^ 2) ^ 2 = r := by
    simp only [u₀]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le]
    norm_num
  let x : ℝ := (1 / 2 : ℝ) * α * u₀ ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx2 := pow_mul_exp_neg_le 2 hx0
  have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfact] at hx2
  have hx2_eq : x ^ 2 = (π ^ 4 / 64) * r⁻¹ := by
    simp only [x]
    calc ((1 / 2 : ℝ) * α * u₀ ^ 2) ^ 2
        = (1 / 4 : ℝ) * α ^ 2 * (u₀ ^ 2) ^ 2 := by ring
      _ = (1 / 4 : ℝ) * α ^ 2 * r := by rw [hu0_4]
      _ = (1 / 4 : ℝ) * (α * r) ^ 2 * r⁻¹ := by field_simp [hr0.ne']
      _ = (1 / 4 : ℝ) * (π ^ 2 / 4) ^ 2 * r⁻¹ := by rw [hαr]
      _ = (π ^ 4 / 64) * r⁻¹ := by ring
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * α * u₀ ^ 2) ≤ (128 / π ^ 4) * r := by
    rw [show -(1 / 2 : ℝ) * α * u₀ ^ 2 = -x by simp only [x]; ring]
    have h1 : (π ^ 4 / 64) * r⁻¹ * Real.exp (-x) ≤ 2 := by
      rw [← hx2_eq]; exact hx2
    have hc_pos : 0 < (π ^ 4 / 64) * r⁻¹ := by positivity
    calc Real.exp (-x)
        = ((π ^ 4 / 64) * r⁻¹)⁻¹ * ((π ^ 4 / 64) * r⁻¹ * Real.exp (-x)) := by
          field_simp [hc_pos.ne']
      _ ≤ ((π ^ 4 / 64) * r⁻¹)⁻¹ * 2 := by gcongr
      _ = (128 / π ^ 4) * r := by field_simp [Real.pi_ne_zero, hr0.ne']; ring
  calc |(∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α)|
      ≤ Real.exp (-(1 / 2) * α * u₀ ^ 2) * √(2 * π / α) := htail
    _ ≤ (128 / π ^ 4) * r * √(2 * π / α) := by
        rw [show -(1 / 2 : ℝ) * α * u₀ ^ 2 = -(1 / 2) * α * u₀ ^ 2 by ring] at hexp_le
        gcongr

lemma integral_re_sub_major_arc_le {f : ℝ → ℂ} {δ M : ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hδ0 : 0 ≤ δ) (hδπ : δ ≤ π) (hM : 0 ≤ M)
    (hminor : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → ‖f θ‖ ≤ M) :
    |(∫ θ in (-π)..π, f θ).re - ∫ θ in (-δ)..δ, (f θ).re| ≤ 2 * π * M := by
  have hre : (∫ θ in (-π)..π, f θ).re = ∫ θ in (-π)..π, (f θ).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm (hf (-π) π)).symm
  have hre_int : ∀ a b : ℝ, IntervalIntegrable (fun θ => (f θ).re) volume a b := fun a b =>
    ⟨Complex.reCLM.integrableOn_comp (hf a b).1, Complex.reCLM.integrableOn_comp (hf a b).2⟩
  have hsplit1 : (∫ θ in (-π)..(-δ), (f θ).re) + ∫ θ in (-δ)..π, (f θ).re =
      ∫ θ in (-π)..π, (f θ).re :=
    intervalIntegral.integral_add_adjacent_intervals (hre_int (-π) (-δ)) (hre_int (-δ) π)
  have hsplit2 : (∫ θ in (-δ)..δ, (f θ).re) + ∫ θ in δ..π, (f θ).re =
      ∫ θ in (-δ)..π, (f θ).re :=
    intervalIntegral.integral_add_adjacent_intervals (hre_int (-δ) δ) (hre_int δ π)
  have hdiff : (∫ θ in (-π)..π, f θ).re - ∫ θ in (-δ)..δ, (f θ).re =
      (∫ θ in (-π)..(-δ), (f θ).re) + ∫ θ in δ..π, (f θ).re := by
    linarith
  rw [hdiff]
  have h1 : |∫ θ in (-π)..(-δ), (f θ).re| ≤ M * π := by
    have hconst : |∫ θ in (-π)..(-δ), (f θ).re| ≤ M * |(-δ) - (-π)| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := -δ) (C := M)
          (f := fun θ => (f θ).re) fun θ hθ => by
          rw [Set.uIoc_of_le (by linarith)] at hθ
          have hθ_le : θ ≤ -δ := hθ.2
          have hθ_ge : -π < θ := hθ.1
          have habs1 : δ ≤ |θ| := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          have habs2 : |θ| ≤ π := by
            rw [abs_of_nonpos (by linarith)]
            linarith
          simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm (f θ)).trans (hminor θ habs1 habs2))
    have hlen : |(-δ) - (-π)| ≤ π := by
      rw [show (-δ) - (-π) = π - δ by ring, abs_of_nonneg (by linarith)]
      linarith
    exact hconst.trans (mul_le_mul_of_nonneg_left hlen hM)
  have h2 : |∫ θ in δ..π, (f θ).re| ≤ M * π := by
    have hconst : |∫ θ in δ..π, (f θ).re| ≤ M * |π - δ| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := π) (C := M)
          (f := fun θ => (f θ).re) fun θ hθ => by
          rw [Set.uIoc_of_le hδπ] at hθ
          have habs1 : δ ≤ |θ| := by
            rw [abs_of_nonneg (by linarith [hθ.1])]
            linarith [hθ.1]
          have habs2 : |θ| ≤ π := by
            rw [abs_of_nonneg (by linarith [hθ.1])]
            exact hθ.2
          simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm (f θ)).trans (hminor θ habs1 habs2))
    have hlen : |π - δ| ≤ π := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact hconst.trans (mul_le_mul_of_nonneg_left hlen hM)
  calc |(∫ θ in (-π)..(-δ), (f θ).re) + ∫ θ in δ..π, (f θ).re|
      ≤ |∫ θ in (-π)..(-δ), (f θ).re| + |∫ θ in δ..π, (f θ).re| := abs_add_le _ _
    _ ≤ M * π + M * π := add_le_add h1 h2
    _ = 2 * π * M := by ring

lemma b_asymp (b : ℕ → ℤ)
    (hb : ∀ n : ℕ, b n = PowerSeries.coeff n
      (∏ k ∈ Finset.range n, (G_ps (k + 1) * G_ps (2 * k + 2)))) :
    ∃ C_b > 0, ∀ᶠ n : ℕ in atTop,
      |(b n : ℝ) - (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))| ≤
        C_b * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
  let c : ℝ := 1 / (24 * π ^ 2)
  let K_min : ℝ := 4 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 4 / 16)
  let C_b : ℝ := 17 * π + 8 * √2 / π ^ 3 + K_min
  have hc_pos : 0 < c := by positivity
  have hCb_pos : 0 < C_b := by positivity
  refine ⟨C_b, hCb_pos, ?_⟩
  have h_tend : Tendsto (fun n : ℕ => π / (2 * √(n : ℝ))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ => 2 * √(n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hsqrt
    exact tendsto_const_nhds.div_atTop hden
  filter_upwards [eventually_ge_atTop 1, h_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))]
    with n hn hr100
  let r : ℝ := π / (2 * √(n : ℝ))
  let α : ℝ := π * √(n : ℝ) / 2
  let u₀ : ℝ := r ^ (1 / 4 : ℝ)
  let δ : ℝ := r ^ (5 / 4 : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hr0 : 0 < r := by simp only [r]; positivity
  have hα0 : 0 < α := by simp only [α]; positivity
  have hu0_nn : 0 ≤ u₀ := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hr_le1 : r ≤ 1 := by linarith
  have hδ_eq : δ = r * u₀ := by
    simp only [δ, u₀]
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hr0, Real.rpow_one]
  have hδ_le1 : δ ≤ 1 := by
    have h := Real.rpow_le_rpow hr0.le hr_le1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
    simpa using h
  have hδπ : δ ≤ π := hδ_le1.trans (by linarith [Real.pi_gt_three])
  have h_n14 : √(√(n : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num
  have h_sqrt_pa : √(π / α) = √2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : π / α = 2 / √(n : ℝ) := by simp only [α]; field_simp [Real.pi_ne_zero, hsqn.ne']
    rw [h1, Real.sqrt_div (by norm_num), h_n14]
  have h_sqrt_2pa : √(2 * π / α) = 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : 2 * π / α = 4 / √(n : ℝ) := by
      simp only [α]; field_simp [Real.pi_ne_zero, hsqn.ne']; ring
    rw [h1, Real.sqrt_div (by norm_num), h_n14, show √(4 : ℝ) = 2 by norm_num]
  have h_sqrt_qpa : √(π / ((1 / 4 : ℝ) * α)) = 2 * √2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : π / ((1 / 4 : ℝ) * α) = 8 / √(n : ℝ) := by
      simp only [α]; field_simp [Real.pi_ne_zero, hsqn.ne']; ring
    have h8 : √(8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h1, Real.sqrt_div (by norm_num), h_n14, h8]
  have h_exp_sum : Real.exp (π ^ 2 / (4 * r)) * Real.exp ((n : ℝ) * r) = Real.exp (π * √(n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    have hns : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn0.le).symm
    simp only [r]
    nth_rw 2 [hns]
    field_simp [hsqn.ne']
    ring
  have hr3_n14 : r ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ) = (π ^ 3 / 8) * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
    have hpow : (√(n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 1; norm_num
    calc r ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)
        = (π ^ 3 / 8) * ((√(n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
          simp only [r]; ring
      _ = (π ^ 3 / 8) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹ := by rw [hpow]
      _ = (π ^ 3 / 8) * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by rw [← Real.rpow_neg hn0.le]
  have hr4_le : r ^ 4 ≤ (π ^ 4 / 16) * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (√(n : ℝ)) ^ 4 = (n : ℝ) ^ (2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1; norm_num
    have hrpow : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc r ^ 4 = (π ^ 4 / 16) * ((√(n : ℝ)) ^ 4)⁻¹ := by simp only [r]; ring
      _ = (π ^ 4 / 16) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by rw [hpow]
      _ = (π ^ 4 / 16) * (n : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_neg hn0.le]
      _ ≤ (π ^ 4 / 16) * (n : ℝ) ^ (-(7 / 4 : ℝ)) := by gcongr
  let f_B : ℝ → ℂ := fun θ =>
    B_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp ((n : ℂ) * (r - Complex.I * θ))
  have hb_int := b_eq_integral b hb r hr0 n
  have hb_re : (b n : ℝ) = (2 * π)⁻¹ * (∫ θ in (-π)..π, f_B θ).re := by
    have hre := congrArg Complex.re hb_int
    rw [show ((b n : ℤ) : ℂ) = (((b n : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re,
      show ((2 * π : ℂ)⁻¹) = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul] at hre
    exact hre
  let M_minor : ℝ := 4 * ((14 : ℕ).factorial / c ^ 14) * r ^ 8 * Real.exp (π * √(n : ℝ))
  have hM_minor_nn : 0 ≤ M_minor := by positivity
  have h_minor_pt : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → ‖f_B θ‖ ≤ M_minor := by
    intro θ hθ1 hθ2
    have hB := minor_arc_B_an_bound hr0 hr100 hθ1 hθ2
    have hU : ‖U_inf (Real.exp (-r) : ℂ)‖ ≤ 2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r)) := by
      simpa [Complex.ofReal_exp] using U_inf_real_bound hr0 (by linarith)
    have hexp_tail := exp_neg_c_r_inv_sqrt_le hc_pos hr0
    have hexp_n : ‖Complex.exp ((n : ℂ) * (r - Complex.I * θ))‖ = Real.exp ((n : ℝ) * r) := by
      rw [Complex.norm_exp]
      congr 1
      rw [show (n : ℂ) * ((r : ℂ) - Complex.I * (θ : ℂ)) =
          ((n * r : ℝ) : ℂ) + Complex.I * ((-n * θ : ℝ) : ℂ) by push_cast; ring,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [show f_B θ = B_an (Complex.exp (-r + Complex.I * θ)) *
        Complex.exp ((n : ℂ) * (r - Complex.I * θ)) from rfl, norm_mul, hexp_n]
    calc ‖B_an (Complex.exp (-r + Complex.I * θ))‖ * Real.exp ((n : ℝ) * r)
        ≤ ((2 / r) * ‖U_inf (Real.exp (-r) : ℂ)‖ *
            Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ)))) * Real.exp ((n : ℝ) * r) := by
          gcongr
      _ ≤ ((2 / r) * (2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r))) *
            (((14 : ℕ).factorial / c ^ 14) * r ^ 7)) * Real.exp ((n : ℝ) * r) := by
          rw [show (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) = -c * r ^ (-(1 / 2 : ℝ)) by
            simp only [c]]
          have hU' : ‖U_inf (Real.exp (-r) : ℂ)‖ ≤ 2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r)) := by
            simpa using hU
          gcongr
      _ = 4 * ((14 : ℕ).factorial / c ^ 14) * r ^ 8 *
            (Real.exp (π ^ 2 / (4 * r)) * Real.exp ((n : ℝ) * r)) := by
          field_simp [hr0.ne']; ring
      _ = M_minor := by rw [h_exp_sum]
  have h_err_minor : (2 * π)⁻¹ * |(∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re| ≤
      K_min * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    have h1 := integral_re_sub_major_arc_le (fun a b => intervalIntegrable_B_an_mul_exp hr0 n a b)
      hδ0 hδπ hM_minor_nn h_minor_pt
    have hr8_le : r ^ 8 ≤ r ^ 4 := pow_le_pow_of_le_one hr0.le hr_le1 (by norm_num)
    calc (2 * π)⁻¹ * |(∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re|
        ≤ (2 * π)⁻¹ * (2 * π * M_minor) := by gcongr
      _ = 4 * ((14 : ℕ).factorial / c ^ 14) * r ^ 8 * Real.exp (π * √(n : ℝ)) := by
          simp only [M_minor]; field_simp [Real.pi_ne_zero]
      _ ≤ 4 * ((14 : ℕ).factorial / c ^ 14) * r ^ 4 * Real.exp (π * √(n : ℝ)) := by gcongr
      _ ≤ 4 * ((14 : ℕ).factorial / c ^ 14) * ((π ^ 4 / 16) * (n : ℝ) ^ (-(7 / 4 : ℝ))) *
            Real.exp (π * √(n : ℝ)) := by gcongr
      _ = K_min * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          simp only [K_min]; ring
  have h_sub_var : (2 * π)⁻¹ * ∫ θ in (-δ)..δ, (f_B θ).re =
      (r / (2 * π)) * ∫ u in (-u₀)..u₀, (f_B (r * u)).re := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (fun θ => (f_B θ).re) r
      (a := -u₀) (b := u₀)
    simp only [smul_eq_mul, mul_neg, ← hδ_eq] at hcomp
    rw [← hcomp]
    ring
  let g_B : ℝ → ℝ := fun u => (r / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)
  have hfB_re_int : IntervalIntegrable (fun u => (f_B (r * u)).re) volume (-u₀) u₀ := by
    have h1 := intervalIntegrable_B_an_mul_exp hr0 n (-δ) δ
    have h2 : IntervalIntegrable (fun θ => (f_B θ).re) volume (-δ) δ :=
      ⟨Complex.reCLM.integrableOn_comp h1.1, Complex.reCLM.integrableOn_comp h1.2⟩
    have h3 := h2.comp_mul_left (c := r)
    rwa [show -δ / r = -u₀ by rw [hδ_eq]; field_simp [hr0.ne'],
      show δ / r = u₀ by rw [hδ_eq]; field_simp [hr0.ne']] at h3
  have hgB_int : IntervalIntegrable g_B volume (-u₀) u₀ :=
    (Continuous.intervalIntegrable (by fun_prop) (-u₀) u₀)
  have h_err_pw : (r / (2 * π)) * |(∫ u in (-u₀)..u₀, (f_B (r * u)).re) -
        ∫ u in (-u₀)..u₀, g_B u| ≤
      17 * π * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    rw [← intervalIntegral.integral_sub hfB_re_int hgB_int]
    have h_int_le : |∫ u in (-u₀)..u₀, ((f_B (r * u)).re - g_B u)| ≤
        ∫ u in (-u₀)..u₀, (136 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
      have h_le_norm := intervalIntegral.norm_integral_le_of_norm_le (a := -u₀) (b := u₀)
        (f := fun u => (f_B (r * u)).re - g_B u)
        (g := fun u => (136 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * α * u ^ 2))
        (by linarith)
        (Filter.Eventually.of_forall fun u hu => by
          have hu_abs : |u| ≤ u₀ := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
          have hpw := major_arc_b_pointwise hn hr100 hu_abs
          have h_id : f_B (r * u) =
              B_an (Complex.exp (-((r : ℂ) - Complex.I * (r * u)))) *
                Complex.exp ((n : ℂ) * ((r : ℂ) - Complex.I * (r * u))) := by
            simp only [f_B]
            congr 2 <;> (push_cast; ring)
          rw [h_id]
          simpa only [Real.norm_eq_abs, g_B] using hpw)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (-u₀) u₀)
      simpa only [Real.norm_eq_abs] using h_le_norm
    have h_gauss_le : ∫ u in (-u₀)..u₀, (136 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) ≤
        (136 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * (2 * √2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      have hg := integral_exp_neg_mul_sq_le (u₀ := u₀) (a := (1 / 4 : ℝ) * α) (by positivity) hu0_nn
      rw [show (fun u : ℝ => Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) =
        (fun u : ℝ => Real.exp (-((1 / 4 : ℝ) * α) * u ^ 2)) by ext u; ring_nf]
      rw [h_sqrt_qpa] at hg
      gcongr
    calc (r / (2 * π)) * |∫ u in (-u₀)..u₀, ((f_B (r * u)).re - g_B u)|
        ≤ (r / (2 * π)) * ((136 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
            (2 * √2 / (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr; exact h_int_le.trans h_gauss_le
      _ = (136 / π ^ 2) * (r ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]
      _ = 17 * π * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          rw [hr3_n14]; field_simp [Real.pi_ne_zero]; ring
  have h_gB_eq : (r / (2 * π)) * ∫ u in (-u₀)..u₀, g_B u =
      (r / (2 * π)) * ((r / (π * √2)) * Real.exp (π * √(n : ℝ))) *
        ∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2) := by
    simp only [g_B, intervalIntegral.integral_const_mul]; ring
  have h_main_eq : (r / (2 * π)) * ((r / (π * √2)) * Real.exp (π * √(n : ℝ))) * √(π / α) =
      (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) := by
    rw [h_sqrt_pa]
    have hr2 : r ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) = (π ^ 2 / 4) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      have hpow : (√(n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        congr 1; norm_num
      calc r ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)
          = (π ^ 2 / 4) * ((√(n : ℝ)) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by simp only [r]; ring
        _ = (π ^ 2 / 4) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [hpow]
    calc (r / (2 * π)) * ((r / (π * √2)) * Real.exp (π * √(n : ℝ))) * (√2 / (n : ℝ) ^ (1 / 4 : ℝ))
        = (1 / (2 * π ^ 2)) * (r ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]
      _ = (1 / (2 * π ^ 2)) * ((π ^ 2 / 4) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) *
            Real.exp (π * √(n : ℝ)) := by rw [hr2]
      _ = (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; ring
  have h_err_tail : |(r / (2 * π)) * (∫ u in (-u₀)..u₀, g_B u) -
        (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))| ≤
      (8 * √2 / π ^ 3) * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    rw [h_gB_eq, ← h_main_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (r / (2 * π)) * ((r / (π * √2)) * Real.exp (π * √(n : ℝ))))]
    have hgt := gaussian_tail_bound_r hn
    change |(∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α)| ≤
      (128 / π ^ 4) * r * √(2 * π / α) at hgt
    rw [h_sqrt_2pa] at hgt
    calc (r / (2 * π)) * ((r / (π * √2)) * Real.exp (π * √(n : ℝ))) *
          |(∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α)|
        ≤ (r / (2 * π)) * ((r / (π * √2)) * Real.exp (π * √(n : ℝ))) *
            ((128 / π ^ 4) * r * (2 / (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = (128 / (π ^ 6 * √2)) * (r ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]
      _ = (16 / (π ^ 3 * √2)) * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          rw [hr3_n14]; field_simp [Real.pi_ne_zero]; ring
      _ = (8 * √2 / π ^ 3) * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h_split_total : (b n : ℝ) - (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) =
      ((2 * π)⁻¹ * ((∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re)) +
        ((r / (2 * π)) * ((∫ u in (-u₀)..u₀, (f_B (r * u)).re) - ∫ u in (-u₀)..u₀, g_B u)) +
        ((r / (2 * π)) * (∫ u in (-u₀)..u₀, g_B u) -
          (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))) := by
    rw [hb_re]
    linarith [h_sub_var]
  have h_abs1 : |(2 * π)⁻¹ * ((∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re)| =
      (2 * π)⁻¹ * |(∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have h_abs2 : |(r / (2 * π)) * ((∫ u in (-u₀)..u₀, (f_B (r * u)).re) - ∫ u in (-u₀)..u₀, g_B u)| =
      (r / (2 * π)) * |(∫ u in (-u₀)..u₀, (f_B (r * u)).re) - ∫ u in (-u₀)..u₀, g_B u| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hr0.le (by positivity))]
  rw [h_split_total]
  calc |_ + _ + _|
      ≤ |(2 * π)⁻¹ * ((∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re) +
          (r / (2 * π)) * ((∫ u in (-u₀)..u₀, (f_B (r * u)).re) - ∫ u in (-u₀)..u₀, g_B u)| +
        |(r / (2 * π)) * (∫ u in (-u₀)..u₀, g_B u) -
          (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))| := abs_add_le _ _
    _ ≤ (|(2 * π)⁻¹ * ((∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re)| +
          |(r / (2 * π)) * ((∫ u in (-u₀)..u₀, (f_B (r * u)).re) - ∫ u in (-u₀)..u₀, g_B u)|) +
        |(r / (2 * π)) * (∫ u in (-u₀)..u₀, g_B u) -
          (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))| := by
        gcongr; exact abs_add_le _ _
    _ = ((2 * π)⁻¹ * |(∫ θ in (-π)..π, f_B θ).re - ∫ θ in (-δ)..δ, (f_B θ).re| +
          (r / (2 * π)) * |(∫ u in (-u₀)..u₀, (f_B (r * u)).re) - ∫ u in (-u₀)..u₀, g_B u|) +
        |(r / (2 * π)) * (∫ u in (-u₀)..u₀, g_B u) -
          (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))| := by
        rw [h_abs1, h_abs2]
    _ ≤ (K_min * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) +
          17 * π * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ))) +
        (8 * √2 / π ^ 3) * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
        gcongr
    _ = C_b * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
        simp only [C_b]; ring

lemma a_asymp (a : ℕ → ℤ)
    (ha : ∀ n : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      PowerSeries.coeff n (∑ k ∈ Finset.range (2 * M + 1),
        (-1 : PowerSeries ℤ) ^ k * ∏ j ∈ Finset.range k, (G_ps (j + 2) * G_ps (2 * j + 2))) = a n) :
    ∃ C_a > 0, ∀ᶠ n : ℕ in atTop,
      |(a n : ℝ) - (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))| ≤
        C_a * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
  obtain ⟨r₀, hr₀_pos, C_H, hCH_pos, hH_bound⟩ := major_arc_H_err_bound
  let c : ℝ := 1 / (24 * π ^ 2)
  let K_min : ℝ := 26 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 6 / 64)
  let C_a : ℝ := 77 * π ^ 2 / 16 + 4 / (√2 * π ^ 2) + C_H * π ^ 2 / (2 * √2) + K_min
  have hc_pos : 0 < c := by positivity
  have hCa_pos : 0 < C_a := by positivity
  refine ⟨C_a, hCa_pos, ?_⟩
  have h_tend : Tendsto (fun n : ℕ => π / (2 * √(n : ℝ))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ => 2 * √(n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hsqrt
    exact tendsto_const_nhds.div_atTop hden
  have hr_thr_pos : 0 < min (1 / 100 : ℝ) r₀ := lt_min (by norm_num) hr₀_pos
  filter_upwards [eventually_ge_atTop 1, h_tend.eventually (Iic_mem_nhds hr_thr_pos)]
    with n hn hr_le
  have hr100 : π / (2 * √(n : ℝ)) ≤ 1 / 100 := hr_le.trans (min_le_left _ _)
  have hrr0 : π / (2 * √(n : ℝ)) ≤ r₀ := hr_le.trans (min_le_right _ _)
  let r : ℝ := π / (2 * √(n : ℝ))
  let α : ℝ := π * √(n : ℝ) / 2
  let u₀ : ℝ := r ^ (1 / 4 : ℝ)
  let δ : ℝ := r ^ (5 / 4 : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hr0 : 0 < r := by simp only [r]; positivity
  have hα0 : 0 < α := by simp only [α]; positivity
  have hu0_nn : 0 ≤ u₀ := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hr_le1 : r ≤ 1 := by linarith
  have hδ_eq : δ = r * u₀ := by
    simp only [δ, u₀]
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hr0, Real.rpow_one]
  have hδ_le1 : δ ≤ 1 := by
    have h := Real.rpow_le_rpow hr0.le hr_le1 (by norm_num : (0 : ℝ) ≤ 5 / 4)
    simpa using h
  have hδπ : δ ≤ π := hδ_le1.trans (by linarith [Real.pi_gt_three])
  have h_n14 : √(√(n : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num
  have h_sqrt_pa : √(π / α) = √2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : π / α = 2 / √(n : ℝ) := by simp only [α]; field_simp [Real.pi_ne_zero, hsqn.ne']
    rw [h1, Real.sqrt_div (by norm_num), h_n14]
  have h_sqrt_2pa : √(2 * π / α) = 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : 2 * π / α = 4 / √(n : ℝ) := by
      simp only [α]; field_simp [Real.pi_ne_zero, hsqn.ne']; ring
    rw [h1, Real.sqrt_div (by norm_num), h_n14, show √(4 : ℝ) = 2 by norm_num]
  have h_sqrt_qpa : √(π / ((1 / 4 : ℝ) * α)) = 2 * √2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : π / ((1 / 4 : ℝ) * α) = 8 / √(n : ℝ) := by
      simp only [α]; field_simp [Real.pi_ne_zero, hsqn.ne']; ring
    have h8 : √(8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h1, Real.sqrt_div (by norm_num), h_n14, h8]
  have h_exp_sum : Real.exp (π ^ 2 / (4 * r)) * Real.exp ((n : ℝ) * r) = Real.exp (π * √(n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    have hns : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn0.le).symm
    simp only [r]
    nth_rw 2 [hns]
    field_simp [hsqn.ne']
    ring
  have hr4_n14 : r ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ) = (π ^ 4 / 16) * (n : ℝ) ^ (-(9 / 4 : ℝ)) := by
    have hpow : (√(n : ℝ)) ^ 4 * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (9 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 1; norm_num
    calc r ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ)
        = (π ^ 4 / 16) * ((√(n : ℝ)) ^ 4 * (n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
          simp only [r]; ring
      _ = (π ^ 4 / 16) * ((n : ℝ) ^ (9 / 4 : ℝ))⁻¹ := by rw [hpow]
      _ = (π ^ 4 / 16) * (n : ℝ) ^ (-(9 / 4 : ℝ)) := by rw [← Real.rpow_neg hn0.le]
  have hr6_le : r ^ 6 ≤ (π ^ 6 / 64) * (n : ℝ) ^ (-(9 / 4 : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (√(n : ℝ)) ^ 6 = (n : ℝ) ^ (3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1; norm_num
    have hrpow : (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-(9 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc r ^ 6 = (π ^ 6 / 64) * ((√(n : ℝ)) ^ 6)⁻¹ := by simp only [r]; ring
      _ = (π ^ 6 / 64) * ((n : ℝ) ^ (3 : ℝ))⁻¹ := by rw [hpow]
      _ = (π ^ 6 / 64) * (n : ℝ) ^ (-3 : ℝ) := by rw [← Real.rpow_neg hn0.le]
      _ ≤ (π ^ 6 / 64) * (n : ℝ) ^ (-(9 / 4 : ℝ)) := by gcongr
  let f_U : ℝ → ℂ := fun θ =>
    U_inf (Complex.exp (-r + Complex.I * θ)) * Complex.exp ((n : ℂ) * (r - Complex.I * θ))
  let f_D : ℝ → ℂ := fun θ =>
    D_an (Complex.exp (-r + Complex.I * θ)) * Complex.exp ((n : ℂ) * (r - Complex.I * θ))
  have ha_int := two_mul_a_eq_integral a ha r hr0 n
  have hadd_int : (∫ θ in (-π)..π, (U_inf (Complex.exp (-r + Complex.I * θ)) +
          D_an (Complex.exp (-r + Complex.I * θ))) * Complex.exp ((n : ℂ) * (r - Complex.I * θ))) =
      (∫ θ in (-π)..π, f_U θ) + ∫ θ in (-π)..π, f_D θ := by
    have h_eq : (fun θ : ℝ => (U_inf (Complex.exp (-r + Complex.I * θ)) +
          D_an (Complex.exp (-r + Complex.I * θ))) * Complex.exp ((n : ℂ) * (r - Complex.I * θ))) =
        fun θ => f_U θ + f_D θ := by ext θ; simp only [f_U, f_D]; ring
    rw [h_eq]
    exact intervalIntegral.integral_add (intervalIntegrable_U_inf_mul_exp hr0 n (-π) π)
      (intervalIntegrable_D_an_mul_exp hr0 n (-π) π)
  have ha_re : (a n : ℝ) =
      (4 * π)⁻¹ * (∫ θ in (-π)..π, f_U θ).re + (4 * π)⁻¹ * (∫ θ in (-π)..π, f_D θ).re := by
    rw [hadd_int] at ha_int
    have hre := congrArg Complex.re ha_int
    rw [show (2 : ℂ) * (a n : ℂ) = ((2 * (a n : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re,
      show ((2 * π : ℂ)⁻¹) = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.add_re] at hre
    have h4pi : (2 * π)⁻¹ = 2 * (4 * π)⁻¹ := by field_simp [Real.pi_ne_zero]; ring
    rw [h4pi] at hre
    linarith
  have hU_real : ‖U_inf (Real.exp (-r) : ℂ)‖ ≤ 2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r)) := by
    simpa [Complex.ofReal_exp] using U_inf_real_bound hr0 (by linarith)
  have hexp_n_norm : ∀ θ : ℝ,
      ‖Complex.exp ((n : ℂ) * (r - Complex.I * θ))‖ = Real.exp ((n : ℝ) * r) := by
    intro θ
    rw [Complex.norm_exp]
    congr 1
    rw [show (n : ℂ) * ((r : ℂ) - Complex.I * (θ : ℂ)) =
        ((n * r : ℝ) : ℂ) + Complex.I * ((-n * θ : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  let M_U_min : ℝ := 2 * ((14 : ℕ).factorial / c ^ 14) * r ^ 9 * Real.exp (π * √(n : ℝ))
  have hU_minor_pt : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → ‖f_U θ‖ ≤ M_U_min := by
    intro θ hθ1 hθ2
    have hU := minor_arc_U_inf_bound hr0 hr100 hθ1 hθ2
    have hexp_tail := exp_neg_c_r_inv_sqrt_le hc_pos hr0
    rw [show f_U θ = U_inf (Complex.exp (-r + Complex.I * θ)) *
        Complex.exp ((n : ℂ) * (r - Complex.I * θ)) from rfl, norm_mul, hexp_n_norm]
    calc ‖U_inf (Complex.exp (-r + Complex.I * θ))‖ * Real.exp ((n : ℝ) * r)
        ≤ (‖U_inf (Real.exp (-r) : ℂ)‖ *
            Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ)))) * Real.exp ((n : ℝ) * r) := by
          gcongr
      _ ≤ ((2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r))) *
            (((14 : ℕ).factorial / c ^ 14) * r ^ 7)) * Real.exp ((n : ℝ) * r) := by
          rw [show (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) = -c * r ^ (-(1 / 2 : ℝ)) by
            simp only [c]]
          gcongr
      _ = 2 * ((14 : ℕ).factorial / c ^ 14) * r ^ 9 *
            (Real.exp (π ^ 2 / (4 * r)) * Real.exp ((n : ℝ) * r)) := by ring
      _ = M_U_min := by rw [h_exp_sum]
  have h_err_U_minor : (4 * π)⁻¹ * |(∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re| ≤
      1 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 6 / 64) *
        (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    have h1 := integral_re_sub_major_arc_le (fun a b => intervalIntegrable_U_inf_mul_exp hr0 n a b)
      hδ0 hδπ (by positivity) hU_minor_pt
    have hr9_le : r ^ 9 ≤ r ^ 6 := pow_le_pow_of_le_one hr0.le hr_le1 (by norm_num)
    calc (4 * π)⁻¹ * |(∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re|
        ≤ (4 * π)⁻¹ * (2 * π * M_U_min) := by gcongr
      _ = ((14 : ℕ).factorial / c ^ 14) * r ^ 9 * Real.exp (π * √(n : ℝ)) := by
          simp only [M_U_min]; field_simp [Real.pi_ne_zero]; ring
      _ ≤ ((14 : ℕ).factorial / c ^ 14) * r ^ 6 * Real.exp (π * √(n : ℝ)) := by gcongr
      _ ≤ 1 * ((14 : ℕ).factorial / c ^ 14) * ((π ^ 6 / 64) * (n : ℝ) ^ (-(9 / 4 : ℝ))) *
            Real.exp (π * √(n : ℝ)) := by
          rw [one_mul]; gcongr
      _ = 1 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 6 / 64) *
            (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by ring
  let M_D_min : ℝ := 50 * ((14 : ℕ).factorial / c ^ 14) * r ^ 6 * Real.exp (π * √(n : ℝ))
  have hD_minor_pt : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → ‖f_D θ‖ ≤ M_D_min := by
    intro θ hθ1 hθ2
    have hD := minor_arc_D_an_bound hr0 hr100 hθ1 hθ2
    have hexp_tail := exp_neg_c_r_inv_sqrt_le hc_pos hr0
    rw [show f_D θ = D_an (Complex.exp (-r + Complex.I * θ)) *
        Complex.exp ((n : ℂ) * (r - Complex.I * θ)) from rfl, norm_mul, hexp_n_norm]
    calc ‖D_an (Complex.exp (-r + Complex.I * θ))‖ * Real.exp ((n : ℝ) * r)
        ≤ ((25 / r ^ 3) * ‖U_inf (Real.exp (-r) : ℂ)‖ *
            Real.exp (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ)))) * Real.exp ((n : ℝ) * r) := by
          gcongr
      _ ≤ ((25 / r ^ 3) * (2 * r ^ 2 * Real.exp (π ^ 2 / (4 * r))) *
            (((14 : ℕ).factorial / c ^ 14) * r ^ 7)) * Real.exp ((n : ℝ) * r) := by
          rw [show (-(1 / (24 * π ^ 2)) * r ^ (-(1 / 2 : ℝ))) = -c * r ^ (-(1 / 2 : ℝ)) by
            simp only [c]]
          gcongr
      _ = 50 * ((14 : ℕ).factorial / c ^ 14) * r ^ 6 *
            (Real.exp (π ^ 2 / (4 * r)) * Real.exp ((n : ℝ) * r)) := by
          field_simp [hr0.ne']; ring
      _ = M_D_min := by rw [h_exp_sum]
  have h_err_D_minor : (4 * π)⁻¹ * |(∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re| ≤
      25 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 6 / 64) *
        (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    have h1 := integral_re_sub_major_arc_le (fun a b => intervalIntegrable_D_an_mul_exp hr0 n a b)
      hδ0 hδπ (by positivity) hD_minor_pt
    calc (4 * π)⁻¹ * |(∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re|
        ≤ (4 * π)⁻¹ * (2 * π * M_D_min) := by gcongr
      _ = 25 * ((14 : ℕ).factorial / c ^ 14) * r ^ 6 * Real.exp (π * √(n : ℝ)) := by
          simp only [M_D_min]; field_simp [Real.pi_ne_zero]; ring
      _ ≤ 25 * ((14 : ℕ).factorial / c ^ 14) * ((π ^ 6 / 64) * (n : ℝ) ^ (-(9 / 4 : ℝ))) *
            Real.exp (π * √(n : ℝ)) := by gcongr
      _ = 25 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 6 / 64) *
            (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by ring
  have h_sub_U : (4 * π)⁻¹ * ∫ θ in (-δ)..δ, (f_U θ).re =
      (r / (4 * π)) * ∫ u in (-u₀)..u₀, (f_U (r * u)).re := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (fun θ => (f_U θ).re) r
      (a := -u₀) (b := u₀)
    simp only [smul_eq_mul, mul_neg, ← hδ_eq] at hcomp
    rw [← hcomp]
    ring
  have h_sub_D : (4 * π)⁻¹ * ∫ θ in (-δ)..δ, (f_D θ).re =
      (r / (4 * π)) * ∫ u in (-u₀)..u₀, (f_D (r * u)).re := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (fun θ => (f_D θ).re) r
      (a := -u₀) (b := u₀)
    simp only [smul_eq_mul, mul_neg, ← hδ_eq] at hcomp
    rw [← hcomp]
    ring
  let g_U : ℝ → ℝ := fun u => (r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) * Real.exp (-α * u ^ 2)
  have hfU_re_int : IntervalIntegrable (fun u => (f_U (r * u)).re) volume (-u₀) u₀ := by
    have h1 := intervalIntegrable_U_inf_mul_exp hr0 n (-δ) δ
    have h2 : IntervalIntegrable (fun θ => (f_U θ).re) volume (-δ) δ :=
      ⟨Complex.reCLM.integrableOn_comp h1.1, Complex.reCLM.integrableOn_comp h1.2⟩
    have h3 := h2.comp_mul_left (c := r)
    rwa [show -δ / r = -u₀ by rw [hδ_eq]; field_simp [hr0.ne'],
      show δ / r = u₀ by rw [hδ_eq]; field_simp [hr0.ne']] at h3
  have hgU_int : IntervalIntegrable g_U volume (-u₀) u₀ :=
    (Continuous.intervalIntegrable (by fun_prop) (-u₀) u₀)
  have h_err_U_pw : (r / (4 * π)) * |(∫ u in (-u₀)..u₀, (f_U (r * u)).re) -
        ∫ u in (-u₀)..u₀, g_U u| ≤
      (77 * π ^ 2 / 16) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    rw [← intervalIntegral.integral_sub hfU_re_int hgU_int]
    have h_int_le : |∫ u in (-u₀)..u₀, ((f_U (r * u)).re - g_U u)| ≤
        ∫ u in (-u₀)..u₀, (154 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) := by
      have h_le_norm := intervalIntegral.norm_integral_le_of_norm_le (a := -u₀) (b := u₀)
        (f := fun u => (f_U (r * u)).re - g_U u)
        (g := fun u => (154 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * α * u ^ 2))
        (by linarith)
        (Filter.Eventually.of_forall fun u hu => by
          have hu_abs : |u| ≤ u₀ := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
          have hpw := major_arc_U_inf_pointwise hn hr100 hu_abs
          have h_id : f_U (r * u) =
              U_inf (Complex.exp (-((r : ℂ) - Complex.I * (r * u)))) *
                Complex.exp ((n : ℂ) * ((r : ℂ) - Complex.I * (r * u))) := by
            simp only [f_U]
            congr 2 <;> (push_cast; ring)
          rw [h_id]
          simpa only [Real.norm_eq_abs, g_U] using hpw)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (-u₀) u₀)
      simpa only [Real.norm_eq_abs] using h_le_norm
    have h_gauss_le : ∫ u in (-u₀)..u₀, (154 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * α * u ^ 2) ≤
        (154 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * (2 * √2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      have hg := integral_exp_neg_mul_sq_le (u₀ := u₀) (a := (1 / 4 : ℝ) * α) (by positivity) hu0_nn
      rw [show (fun u : ℝ => Real.exp (-(1 / 4 : ℝ) * α * u ^ 2)) =
        (fun u : ℝ => Real.exp (-((1 / 4 : ℝ) * α) * u ^ 2)) by ext u; ring_nf]
      rw [h_sqrt_qpa] at hg
      gcongr
    calc (r / (4 * π)) * |∫ u in (-u₀)..u₀, ((f_U (r * u)).re - g_U u)|
        ≤ (r / (4 * π)) * ((154 * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
            (2 * √2 / (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr; exact h_int_le.trans h_gauss_le
      _ = (77 / π ^ 2) * (r ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; ring
      _ = (77 * π ^ 2 / 16) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          rw [hr4_n14]; field_simp [Real.pi_ne_zero]
  have h_gU_eq : (r / (4 * π)) * ∫ u in (-u₀)..u₀, g_U u =
      (r / (4 * π)) * ((r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ))) *
        ∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2) := by
    simp only [g_U, intervalIntegral.integral_const_mul]; ring
  have h_main_eq : (r / (4 * π)) * ((r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ))) * √(π / α) =
      (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) := by
    rw [h_sqrt_pa]
    have hr3 : r ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ) = (π ^ 3 / 8) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹ := by
      have hpow : (√(n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        congr 1; norm_num
      calc r ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)
          = (π ^ 3 / 8) * ((√(n : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by simp only [r]; ring
        _ = (π ^ 3 / 8) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹ := by rw [hpow]
    calc (r / (4 * π)) * ((r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ))) * (√2 / (n : ℝ) ^ (1 / 4 : ℝ))
        = (1 / (4 * π ^ 2)) * (r ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]
      _ = (1 / (4 * π ^ 2)) * ((π ^ 3 / 8) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹) *
            Real.exp (π * √(n : ℝ)) := by rw [hr3]
      _ = (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; ring
  have h_err_tail : |(r / (4 * π)) * (∫ u in (-u₀)..u₀, g_U u) -
        (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))| ≤
      (4 / (√2 * π ^ 2)) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    rw [h_gU_eq, ← h_main_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (r / (4 * π)) * ((r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ))))]
    have hgt := gaussian_tail_bound_r hn
    change |(∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α)| ≤
      (128 / π ^ 4) * r * √(2 * π / α) at hgt
    rw [h_sqrt_2pa] at hgt
    calc (r / (4 * π)) * ((r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ))) *
          |(∫ u in (-u₀)..u₀, Real.exp (-α * u ^ 2)) - √(π / α)|
        ≤ (r / (4 * π)) * ((r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ))) *
            ((128 / π ^ 4) * r * (2 / (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = (64 / (√2 * π ^ 6)) * (r ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; ring
      _ = (4 / (√2 * π ^ 2)) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          rw [hr4_n14]; field_simp [Real.pi_ne_zero]; ring
  have h_err_D_maj : (r / (4 * π)) * |∫ u in (-u₀)..u₀, (f_D (r * u)).re| ≤
      (C_H * π ^ 2 / (2 * √2)) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
    have h_int_le : |∫ u in (-u₀)..u₀, (f_D (r * u)).re| ≤
        ∫ u in (-u₀)..u₀, (16 * C_H * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by
      have h_le_norm := intervalIntegral.norm_integral_le_of_norm_le (a := -u₀) (b := u₀)
        (f := fun u => (f_D (r * u)).re)
        (g := fun u => (16 * C_H * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * α * u ^ 2))
        (by linarith)
        (Filter.Eventually.of_forall fun u hu => by
          have hu_abs : |u| ≤ u₀ := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
          have hU_norm := major_arc_U_inf_norm_bound hn hr100 hu_abs
          have hru_le : |r * u| ≤ r ^ (5 / 4 : ℝ) := by
            rw [abs_mul, abs_of_pos hr0, show r ^ (5 / 4 : ℝ) = r * u₀ from hδ_eq]
            exact mul_le_mul_of_nonneg_left hu_abs hr0.le
          have hH := hH_bound r (r * u) hr0 hrr0 hru_le
          have hq : ‖Complex.exp (-r + Complex.I * ((r * u : ℝ) : ℂ))‖ < 1 := by
            rw [norm_exp_neg_add_I_mul]; exact Real.exp_lt_one_iff.mpr (by linarith)
          have hD_eq := D_an_eq_U_inf_mul_H_err hq
          have h_id : f_D (r * u) =
              (U_inf (Complex.exp (-((r : ℂ) - Complex.I * (r * u)))) *
                Complex.exp ((n : ℂ) * ((r : ℂ) - Complex.I * (r * u)))) *
                H_err (Complex.exp (-r + Complex.I * ((r * u : ℝ) : ℂ))) := by
            simp only [f_D]
            rw [show -((r : ℂ) - Complex.I * (r * u)) = -(r : ℂ) + Complex.I * ((r * u : ℝ) : ℂ) by
                push_cast; ring,
              show (n : ℂ) * ((r : ℂ) - Complex.I * (r * u)) =
                (n : ℂ) * ((r : ℂ) - Complex.I * ((r * u : ℝ) : ℂ)) by push_cast; ring]
            rw [hD_eq]
            ring
          rw [Real.norm_eq_abs]
          calc |(f_D (r * u)).re| ≤ ‖f_D (r * u)‖ := Complex.abs_re_le_norm _
            _ = ‖U_inf (Complex.exp (-((r : ℂ) - Complex.I * (r * u)))) *
                  Complex.exp ((n : ℂ) * ((r : ℂ) - Complex.I * (r * u)))‖ *
                  ‖H_err (Complex.exp (-r + Complex.I * ((r * u : ℝ) : ℂ)))‖ := by
                rw [h_id, norm_mul]
            _ ≤ ((16 * r ^ 2 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
                  Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) * (C_H * r) := by
                exact mul_le_mul hU_norm hH (norm_nonneg _) (by positivity)
            _ = (16 * C_H * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
                  Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) := by ring)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (-u₀) u₀)
      simpa only [Real.norm_eq_abs] using h_le_norm
    have h_gauss_le : ∫ u in (-u₀)..u₀, (16 * C_H * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) * α * u ^ 2) ≤
        (16 * C_H * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) * (2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      have hg := integral_exp_neg_mul_sq_le (u₀ := u₀) (a := (1 / 2 : ℝ) * α) (by positivity) hu0_nn
      rw [show (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * α * u ^ 2)) =
        (fun u : ℝ => Real.exp (-((1 / 2 : ℝ) * α) * u ^ 2)) by ext u; ring_nf]
      rw [show π / ((1 / 2 : ℝ) * α) = 2 * π / α by ring, h_sqrt_2pa] at hg
      gcongr
    calc (r / (4 * π)) * |∫ u in (-u₀)..u₀, (f_D (r * u)).re|
        ≤ (r / (4 * π)) * ((16 * C_H * r ^ 3 / (π * √2)) * Real.exp (π * √(n : ℝ)) *
            (2 / (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr; exact h_int_le.trans h_gauss_le
      _ = (8 * C_H / (π ^ 2 * √2)) * (r ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          field_simp [Real.pi_ne_zero]; ring
      _ = (C_H * π ^ 2 / (2 * √2)) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          rw [hr4_n14]; field_simp [Real.pi_ne_zero]; ring
  have h_split_total : (a n : ℝ) - (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) =
      ((4 * π)⁻¹ * ((∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re) +
        (4 * π)⁻¹ * ((∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re)) +
        ((r / (4 * π)) * ((∫ u in (-u₀)..u₀, (f_U (r * u)).re) - ∫ u in (-u₀)..u₀, g_U u) +
          ((r / (4 * π)) * (∫ u in (-u₀)..u₀, g_U u) -
            (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))) +
          (r / (4 * π)) * (∫ u in (-u₀)..u₀, (f_D (r * u)).re)) := by
    rw [ha_re]
    linarith [h_sub_U, h_sub_D]
  have h_abs1 : |(4 * π)⁻¹ * ((∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re)| =
      (4 * π)⁻¹ * |(∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have h_abs2 : |(4 * π)⁻¹ * ((∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re)| =
      (4 * π)⁻¹ * |(∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have h_abs3 : |(r / (4 * π)) * ((∫ u in (-u₀)..u₀, (f_U (r * u)).re) - ∫ u in (-u₀)..u₀, g_U u)| =
      (r / (4 * π)) * |(∫ u in (-u₀)..u₀, (f_U (r * u)).re) - ∫ u in (-u₀)..u₀, g_U u| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hr0.le (by positivity))]
  have h_abs4 : |(r / (4 * π)) * (∫ u in (-u₀)..u₀, (f_D (r * u)).re)| =
      (r / (4 * π)) * |∫ u in (-u₀)..u₀, (f_D (r * u)).re| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hr0.le (by positivity))]
  rw [h_split_total]
  calc |_ + _|
      ≤ |(4 * π)⁻¹ * ((∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re) +
          (4 * π)⁻¹ * ((∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re)| +
        |(r / (4 * π)) * ((∫ u in (-u₀)..u₀, (f_U (r * u)).re) - ∫ u in (-u₀)..u₀, g_U u) +
          ((r / (4 * π)) * (∫ u in (-u₀)..u₀, g_U u) -
            (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))) +
          (r / (4 * π)) * (∫ u in (-u₀)..u₀, (f_D (r * u)).re)| := abs_add_le _ _
    _ ≤ (|(4 * π)⁻¹ * ((∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re)| +
          |(4 * π)⁻¹ * ((∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re)|) +
        ((|(r / (4 * π)) * ((∫ u in (-u₀)..u₀, (f_U (r * u)).re) - ∫ u in (-u₀)..u₀, g_U u)| +
          |(r / (4 * π)) * (∫ u in (-u₀)..u₀, g_U u) -
            (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))|) +
          |(r / (4 * π)) * (∫ u in (-u₀)..u₀, (f_D (r * u)).re)|) := by
        refine add_le_add (abs_add_le _ _) ((abs_add_le _ _).trans ?_)
        gcongr; exact abs_add_le _ _
    _ = ((4 * π)⁻¹ * |(∫ θ in (-π)..π, f_U θ).re - ∫ θ in (-δ)..δ, (f_U θ).re| +
          (4 * π)⁻¹ * |(∫ θ in (-π)..π, f_D θ).re - ∫ θ in (-δ)..δ, (f_D θ).re|) +
        (((r / (4 * π)) * |(∫ u in (-u₀)..u₀, (f_U (r * u)).re) - ∫ u in (-u₀)..u₀, g_U u| +
          |(r / (4 * π)) * (∫ u in (-u₀)..u₀, g_U u) -
            (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))|) +
          (r / (4 * π)) * |∫ u in (-u₀)..u₀, (f_D (r * u)).re|) := by
        rw [h_abs1, h_abs2, h_abs3, h_abs4]
    _ ≤ (1 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 6 / 64) *
            (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) +
          25 * ((14 : ℕ).factorial / c ^ 14) * (π ^ 6 / 64) *
            (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ))) +
        (((77 * π ^ 2 / 16) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) +
          (4 / (√2 * π ^ 2)) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ))) +
          (C_H * π ^ 2 / (2 * √2)) * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ))) := by
        gcongr
    _ = C_a * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
        simp only [C_a, K_min]; ring

lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_ge : -(1 / 2) ≤ x := (abs_le.mp hx).1
  have hx_le : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1px_pos : 0 < 1 + x := by linarith
  have h_upper : Real.log (1 + x) ≤ 2 * |x| := by
    have h1 := Real.log_le_sub_one_of_pos h1px_pos
    have h2 : x ≤ |x| := le_abs_self x
    linarith [abs_nonneg x]
  have h_lower : -Real.log (1 + x) ≤ 2 * |x| := by
    rw [← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1px_pos)
    have h2 : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp; ring
    have h3 : -x / (1 + x) ≤ 2 * |x| := by
      have hnum : -x ≤ |x| := neg_le_abs x
      rw [div_le_iff₀ h1px_pos]
      nlinarith [abs_nonneg x]
    linarith
  exact abs_le.mpr ⟨by linarith, h_upper⟩

end A391794Proof

section
open Real Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a391794.main := by
  intro G a b ha hb
  obtain ⟨C_a, hCa_pos, ha_as⟩ := A391794Proof.a_asymp a ha
  obtain ⟨C_b, hCb_pos, hb_as⟩ := A391794Proof.b_asymp b hb
  let K_a : ℝ := 32 / π * C_a
  let K_b : ℝ := 8 * C_b
  have hKa_pos : 0 < K_a := by positivity
  have hKb_pos : 0 < K_b := by positivity
  have h_small_a : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ n ∧ K_a * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun n : ℕ => K_a * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul K_a
    filter_upwards [Filter.eventually_ge_atTop 1, ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn1 hn2
    exact ⟨by exact_mod_cast hn1, hn2⟩
  have h_small_b : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ n ∧ K_b * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun n : ℕ => K_b * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul K_b
    filter_upwards [Filter.eventually_ge_atTop 1, ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn1 hn2
    exact ⟨by exact_mod_cast hn1, hn2⟩
  refine ⟨⟨Real.log (π / 32), ?_⟩, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * K_a, ?_⟩
    filter_upwards [ha_as, h_small_a] with n hna ⟨hn1, hn_small⟩
    have hn0 : (0 : ℝ) < n := by linarith
    let M_a : ℝ := (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))
    have hMa_pos : 0 < M_a := by positivity
    let eps : ℝ := ((a n : ℝ) - M_a) / M_a
    have h_eps_bound : |eps| ≤ K_a * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simp only [eps, abs_div, abs_of_pos hMa_pos]
      rw [div_le_iff₀ hMa_pos]
      have h_eq : K_a * (n : ℝ) ^ (-(1 / 2 : ℝ)) * M_a =
          C_a * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
        simp only [K_a, M_a]
        have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹ = (n : ℝ) ^ (-(9 / 4 : ℝ)) := by
          rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
          congr 1; norm_num
        have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        calc 32 / π * C_a * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)))
            = C_a * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹) *
                Real.exp (π * √(n : ℝ)) := by field_simp [hpi_ne]
          _ = C_a * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by rw [hrpow]
      linarith
    have ha_eq : (a n : ℝ) = M_a * (1 + eps) := by
      simp only [eps]
      field_simp [hMa_pos.ne']
      ring
    have h1pe_pos : 0 < 1 + eps := by
      have := (abs_le.mp (h_eps_bound.trans hn_small)).1
      linarith
    have hlog_eq : Real.log (a n) - (π * √(n : ℝ) - 7 / 4 * Real.log n + Real.log (π / 32)) =
        Real.log (1 + eps) := by
      rw [ha_eq, Real.log_mul hMa_pos.ne' h1pe_pos.ne']
      simp only [M_a]
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
        Real.log_div Real.pi_ne_zero (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hn0,
        Real.log_div Real.pi_ne_zero (by norm_num)]
      ring
    rw [Real.norm_eq_abs, hlog_eq, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
    exact (A391794Proof.abs_log_one_add_le (h_eps_bound.trans hn_small)).trans
      (by nlinarith)
  · rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have h_tend_a : Filter.Tendsto (fun n : ℕ =>
          (a n : ℝ) / ((π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))))
          Filter.atTop (𝓝 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => K_a * (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop).const_mul K_a
        have h_err0 : Filter.Tendsto (fun n : ℕ =>
            (a n : ℝ) / ((π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))) - 1)
            Filter.atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ h0
          filter_upwards [ha_as, h_small_a] with n hna ⟨hn1, _⟩
          have hn0 : (0 : ℝ) < n := by linarith
          let M_a : ℝ := (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))
          have hMa_pos : 0 < M_a := by positivity
          rw [Real.norm_eq_abs, show (a n : ℝ) / M_a - 1 = ((a n : ℝ) - M_a) / M_a by
            field_simp [hMa_pos.ne'], abs_div, abs_of_pos hMa_pos, div_le_iff₀ hMa_pos]
          have h_eq : K_a * (n : ℝ) ^ (-(1 / 2 : ℝ)) * M_a =
              C_a * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
            simp only [K_a, M_a]
            have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹ = (n : ℝ) ^ (-(9 / 4 : ℝ)) := by
              rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; congr 1; norm_num
            calc 32 / π * C_a * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)))
                = C_a * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (7 / 4 : ℝ))⁻¹) *
                    Real.exp (π * √(n : ℝ)) := by field_simp [Real.pi_ne_zero]
              _ = C_a * (n : ℝ) ^ (-(9 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by rw [hrpow]
          linarith
        simpa using h_err0.add_const 1
      have h_tend_b : Filter.Tendsto (fun n : ℕ =>
          (b n : ℝ) / ((1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))))
          Filter.atTop (𝓝 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => K_b * (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop).const_mul K_b
        have h_err0 : Filter.Tendsto (fun n : ℕ =>
            (b n : ℝ) / ((1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))) - 1)
            Filter.atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ h0
          filter_upwards [hb_as, h_small_b] with n hnb ⟨hn1, _⟩
          have hn0 : (0 : ℝ) < n := by linarith
          let M_b : ℝ := (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))
          have hMb_pos : 0 < M_b := by positivity
          rw [Real.norm_eq_abs, show (b n : ℝ) / M_b - 1 = ((b n : ℝ) - M_b) / M_b by
            field_simp [hMb_pos.ne'], abs_div, abs_of_pos hMb_pos, div_le_iff₀ hMb_pos]
          have h_eq : K_b * (n : ℝ) ^ (-(1 / 2 : ℝ)) * M_b =
              C_b * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
            simp only [K_b, M_b]
            have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ = (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
              rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; congr 1; norm_num
            calc 8 * C_b * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)))
                = C_b * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) *
                    Real.exp (π * √(n : ℝ)) := by ring
              _ = C_b * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by rw [hrpow]
          linarith
        simpa using h_err0.add_const 1
      have hdiv := h_tend_a.div h_tend_b one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have h_eq_pre : (π / 4 * ((1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))) /
            √(n : ℝ)) =
          (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) := by
        have hrpow : (n : ℝ) ^ (5 / 4 : ℝ) * √(n : ℝ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
          congr 1; norm_num
        calc π / 4 * ((1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))) / √(n : ℝ)
            = π / (32 * ((n : ℝ) ^ (5 / 4 : ℝ) * √(n : ℝ))) * Real.exp (π * √(n : ℝ)) := by ring
          _ = (π / (32 * (n : ℝ) ^ (7 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) := by rw [hrpow]
      have hMb_ne : (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ)) ≠ 0 := by positivity
      have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      simp only [Pi.div_apply]
      rw [← h_eq_pre]
      field_simp [hMb_ne, hsqrt_ne, Real.pi_ne_zero]
    · filter_upwards [hb_as, h_small_b] with n hnb ⟨hn1, hn_small⟩
      have hn0 : (0 : ℝ) < n := by linarith
      let M_b : ℝ := (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ))) * Real.exp (π * √(n : ℝ))
      have hMb_pos : 0 < M_b := by positivity
      have hbn_pos : 0 < (b n : ℝ) := by
        have h_eq : K_b * (n : ℝ) ^ (-(1 / 2 : ℝ)) * M_b =
            C_b * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by
          simp only [K_b, M_b]
          have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ = (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; congr 1; norm_num
          calc 8 * C_b * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
                (1 / (8 * (n : ℝ) ^ (5 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)))
              = C_b * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) *
                  Real.exp (π * √(n : ℝ)) := by ring
            _ = C_b * (n : ℝ) ^ (-(7 / 4 : ℝ)) * Real.exp (π * √(n : ℝ)) := by rw [hrpow]
        have h_le : |(b n : ℝ) - M_b| ≤ (1 / 2) * M_b := by
          calc |(b n : ℝ) - M_b| ≤ K_b * (n : ℝ) ^ (-(1 / 2 : ℝ)) * M_b := by linarith
            _ ≤ (1 / 2) * M_b := by gcongr
        have := (abs_le.mp h_le).1
        linarith
      have hden_ne : π / 4 * (b n : ℝ) / √(n : ℝ) ≠ 0 := by
        refine div_ne_zero (mul_ne_zero (by positivity) hbn_pos.ne') (Real.sqrt_pos.mpr hn0).ne'
      intro h0
      exact absurd h0 hden_ne

end

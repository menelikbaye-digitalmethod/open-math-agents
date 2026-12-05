import OMAStatements.S_oeis_a010466

/-!
# A010466: the series of A210067 at q = exp(-Pi) does not sum to sqrt 8

Write `q = exp(-Pi)`, `P = phi(-q)`, `S = phi(q^2)` and `A = (P * S⁻¹)^2`, so that
`A * (S * S) = P * P` as formal power series. Suppose the series `Sum A210067(k) q^k` sums to
`sqrt 8`. In `ℝ` it is then absolutely summable, and so are the series of `P` and `S` (coefficients
bounded by 2, `q < 1/4`). Cauchy products of absolutely summable series evaluate the identity:
`P(q)^2 = sqrt 8 * S(q)^2`. But `S(q) >= 1` (nonnegative coefficients, constant term 1) and
`|P(q)| <= 1 + 2q/(1-q) <= 5/3`, so `P(q)^2 <= 25/9 < sqrt 8 <= sqrt 8 * S(q)^2`, a contradiction.
(Numerically the series sums to 0.828427... = 2*sqrt 2 - 2.)
-/

namespace A010466D

open OMA.S_oeis_a010466 PowerSeries

/-- The value at `q` of a power series, as the sum of its coefficients times powers of `q`. -/
noncomputable def ev (q : ℝ) (F : PowerSeries ℝ) : ℝ := ∑' k, coeff k F * q ^ k

/-- Absolute summability of the series of `F` at `q`. -/
def NS (q : ℝ) (F : PowerSeries ℝ) : Prop := Summable fun k => ‖coeff k F * q ^ k‖

lemma mul_ev (q : ℝ) (F G : PowerSeries ℝ) (hF : NS q F) (hG : NS q G) :
    NS q (F * G) ∧ ev q (F * G) = ev q F * ev q G := by
  have e : ∀ k, coeff k (F * G) * q ^ k =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, (coeff kl.1 F * q ^ kl.1) * (coeff kl.2 G * q ^ kl.2) := by
    intro k
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  refine ⟨?_, ?_⟩
  · unfold NS
    simp_rw [e]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun k => coeff k F * q ^ k) (g := fun k => coeff k G * q ^ k) hF hG
  · unfold ev
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun k => coeff k F * q ^ k) (g := fun k => coeff k G * q ^ k) hF hG]
    simp_rw [e]

lemma ns_of_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (F : PowerSeries ℝ)
    (hb : ∀ k, |coeff k F| ≤ 2) : NS q F := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left 2)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq0]
  exact mul_le_mul_of_nonneg_right (hb k) (pow_nonneg hq0 k)

lemma t_nonneg (n : ℕ) : 0 ≤ t n := by
  unfold t
  split_ifs <;> norm_num

lemma t_le (n : ℕ) : t n ≤ 2 := by
  unfold t
  split_ifs <;> norm_num

lemma phiNeg_bound (k : ℕ) : |coeff k phiNeg| ≤ 2 := by
  rw [phiNeg, coeff_mk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (t_nonneg k)]
  exact t_le k

lemma phiSq_nonneg (k : ℕ) : 0 ≤ coeff k phiSq := by
  rw [phiSq, coeff_mk]
  split_ifs
  · exact t_nonneg _
  · exact le_refl 0

lemma phiSq_bound (k : ℕ) : |coeff k phiSq| ≤ 2 := by
  rw [abs_of_nonneg (phiSq_nonneg k), phiSq, coeff_mk]
  split_ifs
  · exact t_le _
  · norm_num

lemma key : (phiNeg * phiSq⁻¹) ^ 2 * (phiSq * phiSq) = phiNeg * phiNeg := by
  have hc : constantCoeff phiSq ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, phiSq, coeff_mk]
    simp [t]
  have h := PowerSeries.mul_inv_cancel phiSq hc
  calc (phiNeg * phiSq⁻¹) ^ 2 * (phiSq * phiSq) = phiNeg * phiNeg * (phiSq * phiSq⁻¹) ^ 2 := by
        ring
    _ = phiNeg * phiNeg := by rw [h]; ring

theorem disproof : ¬ (type_of% @OMA.S_oeis_a010466.main) := by
  intro h
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Real.exp Real.pi)⁻¹ := ⟨_, rfl⟩
  have hE : 4 < Real.exp Real.pi := by
    linarith [Real.add_one_lt_exp Real.pi_pos.ne', Real.pi_gt_three]
  have hq0 : 0 ≤ q := by rw [hq]; exact inv_nonneg.mpr (Real.exp_pos _).le
  have hq4 : q < 1 / 4 := by
    rw [hq, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
    exact hE
  have hq1 : q < 1 := by linarith
  have hf : (fun k : ℕ => A210067 k / Real.exp (k * Real.pi)) =
      fun k => coeff k ((phiNeg * phiSq⁻¹) ^ 2) * q ^ k := by
    funext k
    rw [Real.exp_nat_mul, div_eq_mul_inv, ← inv_pow, ← hq, A210067]
  rw [hf] at h
  have hA : NS q ((phiNeg * phiSq⁻¹) ^ 2) := by
    unfold NS
    simp_rw [Real.norm_eq_abs]
    exact summable_abs_iff.mpr h.summable
  have hP := ns_of_bound q hq0 hq1 phiNeg phiNeg_bound
  have hS := ns_of_bound q hq0 hq1 phiSq phiSq_bound
  obtain ⟨hSS, eSS⟩ := mul_ev q phiSq phiSq hS hS
  obtain ⟨-, eASS⟩ := mul_ev q _ _ hA hSS
  obtain ⟨-, ePP⟩ := mul_ev q phiNeg phiNeg hP hP
  rw [key] at eASS
  have hAv : ev q ((phiNeg * phiSq⁻¹) ^ 2) = Real.sqrt 8 := h.tsum_eq
  rw [ePP, hAv, eSS] at eASS
  -- S(q) ≥ 1
  have hS1 : 1 ≤ ev q phiSq := by
    have h0 : coeff 0 phiSq * q ^ 0 = 1 := by simp [phiSq, t]
    rw [← h0]
    exact hS.of_norm.le_tsum 0 (fun j _ => mul_nonneg (phiSq_nonneg j) (pow_nonneg hq0 j))
  -- |P(q)| ≤ 5/3
  have hP1 : |ev q phiNeg| ≤ 5 / 3 := by
    have h0 : coeff 0 phiNeg * q ^ 0 = 1 := by simp [phiNeg, t]
    have hsh : Summable fun k => ‖coeff (k + 1) phiNeg * q ^ (k + 1)‖ :=
      (summable_nat_add_iff 1).mpr hP
    have htail : ‖∑' k, coeff (k + 1) phiNeg * q ^ (k + 1)‖ ≤ 2 * q * (1 - q)⁻¹ := by
      refine (norm_tsum_le_tsum_norm hsh).trans ?_
      rw [← tsum_geometric_of_lt_one hq0 hq1, ← tsum_mul_left]
      refine hsh.tsum_le_tsum (fun k => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq0, pow_succ]
      have hb := mul_le_mul_of_nonneg_right (phiNeg_bound (k + 1)) (mul_nonneg (pow_nonneg hq0 k) hq0)
      linarith [hb, show 2 * (q ^ k * q) = 2 * q * q ^ k by ring]
    have h23 : 2 * q * (1 - q)⁻¹ ≤ 2 / 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    unfold ev
    rw [hP.of_norm.tsum_eq_zero_add, h0]
    rw [Real.norm_eq_abs] at htail
    have := abs_add_le (1 : ℝ) (∑' k, coeff (k + 1) phiNeg * q ^ (k + 1))
    rw [abs_one] at this
    linarith
  have h8 : (25 / 9 : ℝ) < Real.sqrt 8 := by
    rw [show (25 / 9 : ℝ) = Real.sqrt ((25 / 9) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : ev q phiNeg * ev q phiNeg ≤ 25 / 9 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg (ev q phiNeg)]
  have h2 : Real.sqrt 8 ≤ Real.sqrt 8 * (ev q phiSq * ev q phiSq) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (by nlinarith)
  linarith

end A010466D

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a010466.main) := A010466D.disproof

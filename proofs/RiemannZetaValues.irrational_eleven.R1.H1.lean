import OMAReductions.R_RiemannZetaValues_irrational_eleven_R1
import Mathlib

/-! The Borwein–Bradley expansion for ζ(11) follows from the Markov–WZ pair of
K. and T. Hessami Pilehrood (arXiv:0801.3310, §2), specialized to one parameter.
Taking the second coefficient in the formal parameter gives an alternating series. -/

open Finset Filter Topology PowerSeries

namespace OMA.ZetaEleven

noncomputable section

private def r (n : ℕ) : ℝ := (n : ℝ) + 1

private def v (n : ℕ) : ℝ := 1 / r n ^ 4

private theorem r_pos (n : ℕ) : 0 < r n := by unfold r; positivity

private theorem v_pos (n : ℕ) : 0 < v n := by unfold v; positivity [r_pos n]

private theorem v_le_one (n : ℕ) : v n ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity [r_pos n])
  have : 1 ≤ r n := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact one_le_pow₀ this

private theorem binom_pos (n : ℕ) : 0 < (n.centralBinom : ℝ) :=
  Nat.cast_pos.mpr (Nat.centralBinom_pos n)

private theorem binom_step (n : ℕ) :
    r n * ((n + 1).centralBinom : ℝ) = 2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
  unfold r
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

private def weight (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n / (4 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ))

private theorem weight_step (n : ℕ) :
    weight (n + 1) * (2 * (2 * ((n : ℝ) + 1) + 1)) = -weight n * r n := by
  have hn := binom_pos n
  have hn' := binom_pos (n + 1)
  have hr := r_pos n
  have hb : (r n / (2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ))) =
      (1 / ((n + 1).centralBinom : ℝ)) := by
    apply (div_eq_div_iff (by positivity) hn'.ne').mpr
    simpa using binom_step n
  simp only [weight, Nat.cast_add, Nat.cast_one, pow_succ]
  calc
    _ = -((-1 : ℝ)^n / ((n + 1).centralBinom : ℝ)) / 2 := by
      field_simp
      ring
    _ = -weight n * r n := by
      rw [div_eq_mul_inv ((-1 : ℝ)^n), ← one_div, ← hb]
      unfold weight
      field_simp
      ring

private def D (j : ℕ) : ℝ⟦X⟧ := C (r j ^ 4) - X

private def I (j : ℕ) : ℝ⟦X⟧ :=
  invUnitsSub (Units.mk0 (r j ^ 4) (by positivity [r_pos j]))

private def P (j : ℕ) : ℝ⟦X⟧ := C (r j ^ 4) + 4 * X

private theorem I_mul_D (j : ℕ) : I j * D j = 1 := by
  unfold I D
  exact invUnitsSub_mul_sub _

private def W (n k : ℕ) : ℝ⟦X⟧ :=
  (∏ j ∈ range n, P j) * ∏ j ∈ range (n + 1), I (k + j)

private theorem W_succ_n (n k : ℕ) :
    W (n + 1) k * D (k + n + 1) = W n k * P n := by
  simp only [W, prod_range_succ _ n, prod_range_succ _ (n + 1), ← Nat.add_assoc]
  simp only [mul_assoc, I_mul_D, mul_one]
  ring

private theorem W_succ_k (n k : ℕ) :
    W n (k + 1) * D (k + n + 1) = W n k * D k := by
  conv_rhs => rw [W, prod_range_succ']
  conv_lhs => rw [W, prod_range_succ]
  simp only [Nat.add_comm 1, Nat.add_assoc, Nat.add_zero]
  simp only [mul_assoc, I_mul_D, mul_one]

private def F (n k : ℕ) : ℝ⟦X⟧ :=
  C (weight n * (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 2 * r k))) * W n k

private def G (n k : ℕ) : ℝ⟦X⟧ :=
  C (weight n * (2 * (k : ℝ)^2 + 6 * r n * (k : ℝ) + 5 * r n^2)) * W n k

private theorem certificate {R : Type*} [CommRing R] (x y t : R) :
    -(x * (x + 2 * y)) * (x^4 + 4*t) -
      2 * (2*x - 1) * (x + 2*y - 1) * ((x+y)^4 - t) =
    (2*y^2 + 6*x*y + 5*x^2) * (y^4 - t) -
      (2*(y-1)^2 + 6*x*(y-1) + 5*x^2) * ((x+y)^4 - t) := by
  ring

private theorem wz (n k : ℕ) :
    F (n + 1) k - F n k = G n (k + 1) - G n k := by
  have hd : D (k + n + 1) ≠ 0 := by
    intro h
    simpa [h] using I_mul_D (k + n + 1)
  apply mul_right_cancel₀ hd
  simp only [F, G, sub_mul, mul_assoc (C _), W_succ_n, W_succ_k, Nat.cast_add, Nat.cast_one]
  have hw : weight (n + 1) * (2 * (2 * ((n : ℝ) + 1) + 1) * ((n : ℝ) + 1 + 2 * r k)) =
      -weight n * (r n * (r n + 2 * r k)) := by
    rw [← mul_assoc, weight_step]
    unfold r
    ring
  rw [hw]
  have hdn : r (k + n + 1) = r n + r k := by simp [r]; ring
  have hn : (n : ℝ) = r n - 1 := by simp [r]
  have hk : (k : ℝ) = r k - 1 := by simp [r]
  unfold P D
  rw [hdn, hn, hk]
  simp only [sub_add_cancel, map_add, map_sub, map_pow, map_mul, map_neg, map_ofNat, map_one]
  linear_combination (C (weight n) * W n k) * certificate (C (r n)) (C (r k)) X

private theorem rectangle (N M : ℕ) :
    (∑ k ∈ range M, F 0 k) - (∑ n ∈ range N, G n 0) =
      (∑ k ∈ range M, F N k) - (∑ n ∈ range N, G n M) := by
  have h :
      (∑ n ∈ range N, ∑ k ∈ range M, (F (n + 1) k - F n k)) =
        ∑ n ∈ range N, (G n M - G n 0) := by
    exact sum_congr rfl fun n _ => by simp_rw [wz, sum_range_sub]
  have h' : (∑ k ∈ range M, (F N k - F 0 k)) = ∑ n ∈ range N, (G n M - G n 0) := by
    rw [sum_comm] at h
    calc
      _ = ∑ k ∈ range M, ∑ n ∈ range N, (F (n + 1) k - F n k) :=
        sum_congr rfl (fun k _ => (sum_range_sub (fun n => F n k) N).symm)
      _ = _ := h
  simp only [sum_sub_distrib] at h'
  linear_combination -h'

private theorem coeff_I (j m : ℕ) : coeff m (I j) = v j ^ (m + 1) := by
  simp [I, v, one_divp, one_div, inv_pow]

private theorem coeff_mul_one (f g : ℝ⟦X⟧) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, show HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private theorem coeff_mul_two (f g : ℝ⟦X⟧) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * coeff 0 g := by
  rw [coeff_mul, show HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} by decide]
  simp
  ring

private theorem prod_coeffs (s : Finset ℕ) (f : ℕ → ℝ⟦X⟧)
    (h : ∀ j ∈ s, coeff 0 (f j) = 1) :
    coeff 0 (∏ j ∈ s, f j) = 1 ∧
    coeff 1 (∏ j ∈ s, f j) = ∑ j ∈ s, coeff 1 (f j) ∧
    coeff 2 (∏ j ∈ s, f j) = (∑ j ∈ s, coeff 2 (f j)) +
      ((∑ j ∈ s, coeff 1 (f j))^2 - ∑ j ∈ s, coeff 1 (f j)^2) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [coeff_one]
  | insert j s hj ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    have hj0 := h j (mem_insert_self _ _)
    simp only [prod_insert hj, sum_insert hj, coeff_zero_eq_constantCoeff_apply, map_mul] at h0 ⊢
    rw [← coeff_zero_eq_constantCoeff_apply, hj0, h0]
    refine ⟨by ring, ?_, ?_⟩
    · rw [coeff_mul_one, hj0, coeff_zero_eq_constantCoeff_apply, h0, h1]
      ring
    · rw [coeff_mul_two, hj0, coeff_zero_eq_constantCoeff_apply, h0, h1, h2]
      ring

private def linearFactor (j : ℕ) : ℝ⟦X⟧ := 1 + C (4 * v j) * X

private def geomFactor (j : ℕ) : ℝ⟦X⟧ := PowerSeries.mk (fun m => v j^m)

private theorem P_normalize (j : ℕ) : P j = C (r j^4) * linearFactor j := by
  have h : r j ^ 4 * (4 * v j) = 4 := by
    unfold v
    field_simp [r_pos j |>.ne']
  rw [P, linearFactor, mul_add, mul_one, ← mul_assoc, ← map_mul, h, map_ofNat]

private theorem I_normalize (j : ℕ) : I j = C (v j) * geomFactor j := by
  ext m
  rw [coeff_I, coeff_C_mul, geomFactor, coeff_mk, pow_succ']

private def harm (p n k : ℕ) : ℝ := ∑ j ∈ range n, v (k + j)^p

private def bracket (n k : ℕ) : ℝ :=
  ((4 * harm 1 n 0 + harm 1 (n + 1) k)^2 - 16 * harm 2 n 0 + harm 2 (n + 1) k) / 2

private def scale (n k : ℕ) : ℝ :=
  (∏ j ∈ range n, r j ^ 4 * v (k + j)) * v (k + n)

private theorem W_normalize (n k : ℕ) :
    W n k = C (scale n k) *
      ((∏ j ∈ range n, linearFactor j) * ∏ j ∈ range (n + 1), geomFactor (k + j)) := by
  unfold W
  simp_rw [P_normalize, I_normalize, prod_mul_distrib, ← map_prod]
  unfold scale
  rw [prod_range_succ (fun j => v (k + j)), prod_mul_distrib]
  simp only [map_mul]
  ring

private theorem coeff_W (n k : ℕ) : coeff 2 (W n k) = scale n k * bracket n k := by
  have ha := prod_coeffs (range n) linearFactor (fun j _ => by simp [linearFactor])
  have hb := prod_coeffs (range (n + 1)) (fun j => geomFactor (k + j))
    (fun j _ => by simp [geomFactor])
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  have ha1 : coeff 1 (∏ j ∈ range n, linearFactor j) = 4 * harm 1 n 0 := by
    rw [a1, harm, mul_sum]
    simp [linearFactor, coeff_one]
  have ha2 : coeff 2 (∏ j ∈ range n, linearFactor j) =
      ((4 * harm 1 n 0)^2 - 16 * harm 2 n 0) / 2 := by
    rw [a2, harm, harm, mul_sum, mul_sum]
    simp only [linearFactor, map_add, coeff_C_mul, coeff_one, coeff_X, Nat.reduceEqDiff,
      if_false, if_true, mul_zero, mul_one, add_zero, zero_add, sum_const_zero, zero_add,
      zero_add, pow_one]
    rw [show (∑ j ∈ range n, (4 * v j)^2) = ∑ j ∈ range n, 16 * v j^2 by
      apply sum_congr rfl
      intro j _
      ring]
  have hg (j m : ℕ) : coeff m (geomFactor j) = v j ^ m := coeff_mk _ _
  simp only [hg, pow_one] at b1 b2
  rw [W_normalize, coeff_C_mul, coeff_mul_two, a0, b0, ha1, ha2, b1, b2]
  simp only [bracket, harm, pow_one]
  ring

private theorem summable_shifted_pow (p : ℕ) (hp : 1 < p) :
    Summable (fun n => 1 / r n ^ p) := by
  simpa only [r, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)

private theorem v_monotone (i j : ℕ) (h : i ≤ j) : v j ≤ v i := by
  have hr : r i ≤ r j := by unfold r; gcongr
  unfold v
  gcongr <;> positivity [r_pos i]

private def mass : ℝ := ∑' n, v n

private theorem harm_bounds (p n k : ℕ) (hp : 1 ≤ p) : 0 ≤ harm p n k ∧ harm p n k ≤ mass := by
  constructor
  · exact sum_nonneg fun j _ => pow_nonneg (v_pos _).le _
  · have hs : Summable v := summable_shifted_pow 4 (by decide)
    calc
      harm p n k ≤ ∑ j ∈ range n, v j := by
        apply sum_le_sum
        intro j _
        exact (by simpa using pow_le_pow_of_le_one (v_pos (k + j)).le (v_le_one _) hp :
          v (k + j)^p ≤ v (k + j)).trans
          (v_monotone j (k + j) (by omega))
      _ ≤ mass := hs.sum_le_tsum _ (fun j _ => (v_pos j).le)

private def bound : ℝ := ((5 * mass)^2 + 17 * mass) / 2

private theorem bound_nonneg : 0 ≤ bound := by
  have hm := (harm_bounds 1 0 0 (by decide)).1.trans (harm_bounds 1 0 0 (by decide)).2
  unfold bound
  positivity

private theorem bracket_abs_le (n k : ℕ) : |bracket n k| ≤ bound := by
  obtain ⟨ha, ha'⟩ := harm_bounds 1 n 0 (by decide)
  obtain ⟨hb, hb'⟩ := harm_bounds 2 n 0 (by decide)
  obtain ⟨hc, hc'⟩ := harm_bounds 1 (n + 1) k (by decide)
  obtain ⟨he, he'⟩ := harm_bounds 2 (n + 1) k (by decide)
  let t := 4 * harm 1 n 0 + harm 1 (n + 1) k
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 5 * mass := by dsimp [t]; linarith
  have ht2 : t^2 ≤ (5 * mass)^2 := by gcongr
  unfold bracket bound
  change |(t^2 - 16 * harm 2 n 0 + harm 2 (n + 1) k) / 2| ≤ _
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), abs_le]
  constructor <;> linarith [sq_nonneg t]

private theorem scale_bounds (n k : ℕ) : 0 ≤ scale n k ∧ scale n k ≤ v (k + n) := by
  have hnonneg (j : ℕ) : 0 ≤ r j ^ 4 * v (k + j) := by positivity [v_pos (k + j)]
  have hone (j : ℕ) : r j ^ 4 * v (k + j) ≤ 1 := by
    have h := v_monotone j (k + j) (by omega)
    calc
      _ ≤ r j ^ 4 * v j := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by unfold v; exact mul_one_div_cancel (by positivity [r_pos j])
  have hp0 : 0 ≤ ∏ j ∈ range n, r j ^ 4 * v (k + j) := prod_nonneg fun j _ => hnonneg j
  have hp1 : (∏ j ∈ range n, r j ^ 4 * v (k + j)) ≤ 1 := by
    simpa using (prod_le_prod (fun j _ => hnonneg j) (fun j _ => hone j) :
      (∏ j ∈ range n, r j ^ 4 * v (k + j)) ≤ ∏ _j ∈ range n, (1 : ℝ))
  exact ⟨mul_nonneg hp0 (v_pos _).le, mul_le_of_le_one_left (v_pos _).le hp1⟩

private theorem coeff_W_abs_le (n k : ℕ) : |coeff 2 (W n k)| ≤ bound * v (k + n) := by
  obtain ⟨h0, h1⟩ := scale_bounds n k
  rw [coeff_W, abs_mul, abs_of_nonneg h0, mul_comm bound]
  exact mul_le_mul h1 (bracket_abs_le n k) (abs_nonneg _) (v_pos _).le

private theorem weight_abs_mul_le (n : ℕ) : |weight n| * (2 * (2 * (n : ℝ) + 1)) ≤ 1 := by
  have hb : (1 : ℝ) ≤ n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  unfold weight
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity [binom_pos n])]
  rw [div_mul_eq_mul_div, div_le_one (by positivity [binom_pos n])]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hb)]

private theorem coeff_CW_abs_le (n k : ℕ) {c : ℝ} (hc : |c| ≤ 13 * r (k + n)^2) :
    |coeff 2 (C c * W n k)| ≤ 13 * bound / r (k + n)^2 := by
  rw [coeff_C_mul, abs_mul]
  calc
    _ ≤ (13 * r (k + n)^2) * (bound * v (k + n)) :=
      mul_le_mul hc (coeff_W_abs_le n k) (abs_nonneg _) (by positivity)
    _ = _ := by
      unfold v
      field_simp [(r_pos (k + n)).ne']

private theorem coeff_F_abs_le (n k : ℕ) :
    |coeff 2 (F n k)| ≤ 13 * bound / r (k + n)^2 := by
  unfold F
  apply coeff_CW_abs_le
  have h0 : 0 ≤ (n : ℝ) + 2 * r k := by positivity [r_pos k]
  have h1 : 1 ≤ r (k + n) := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) (k + n)]
  have h2 : (n : ℝ) + 2 * r k ≤ 2 * r (k + n) := by
    simp only [r, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac : 0 ≤ 2 * (2 * (n : ℝ) + 1) := by positivity
  rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hfac]
  calc
    _ ≤ 1 * ((n : ℝ) + 2 * r k) := mul_le_mul_of_nonneg_right (weight_abs_mul_le n) h0
    _ ≤ 2 * r (k + n) := by simpa using h2
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (r_pos (k + n)).le]

private theorem coeff_G_abs_le (n k : ℕ) :
    |coeff 2 (G n k)| ≤ 13 * bound / r (k + n)^2 := by
  unfold G
  apply coeff_CW_abs_le
  have hw : |weight n| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (weight_abs_mul_le n)
  have hkn : (k : ℝ) ≤ r (k + n) := by
    simp only [r, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnn : r n ≤ r (k + n) := by simp [r]
  have hp : 0 ≤ 2 * (k : ℝ)^2 + 6 * r n * (k : ℝ) + 5 * r n^2 := by
    positivity [r_pos n]
  rw [abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ 1 * (2 * (k : ℝ)^2 + 6 * r n * (k : ℝ) + 5 * r n^2) :=
      mul_le_mul_of_nonneg_right hw (by positivity [r_pos n])
    _ ≤ 1 * (2 * r (k + n)^2 + 6 * r (k + n) * r (k + n) + 5 * r (k + n)^2) := by
      gcongr <;> positivity [r_pos n, r_pos (k + n)]
    _ = _ := by ring

/-- On the boundary of the square, each coefficient is bounded by an inverse square. -/
private theorem boundary {b : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n k, |b n k| ≤ M / r (n + k)^2) :
    Tendsto (fun n => ∑ k ∈ range n, b n k) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun n => M / r n)
  · filter_upwards with n
    have hnr : (n : ℝ) ≤ r n := by unfold r; linarith
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∑ k ∈ range n, |b n k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range n, M / r n^2 := by
        apply sum_le_sum
        intro k _
        refine (hb n k).trans ?_
        have h : r n ≤ r (n + k) := by
          simp only [r, Nat.cast_add]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        gcongr <;> positivity [r_pos n]
      _ = (n : ℝ) * (M / r n^2) := by simp [nsmul_eq_mul]
      _ ≤ r n * (M / r n^2) := mul_le_mul_of_nonneg_right hnr (by positivity)
      _ = M / r n := by field_simp [r_pos n |>.ne']
  · simpa only [r, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M)

private def z (n : ℕ) : ℝ := 1 / r n ^ 11

private def denom (n : ℕ) : ℝ := 2 * r n ^ 3 * ((n + 1).centralBinom : ℝ)

private theorem denom_pos (n : ℕ) : 0 < denom n := by
  unfold denom
  positivity [r_pos n, binom_pos (n + 1)]

private def amp (n : ℕ) : ℝ := 5 * bracket n 0 / denom n

private theorem coeff_F_zero (k : ℕ) : coeff 2 (F 0 k) = z k := by
  rw [F, coeff_C_mul, show W 0 k = I k by simp [W], coeff_I]
  norm_num [weight, z, v]
  field_simp [(r_pos k).ne']
  ring

private theorem scale_zero (n : ℕ) : scale n 0 = v n := by
  have hp (j : ℕ) : r j ^ 4 * v j = 1 := by
    unfold v
    exact mul_one_div_cancel (by positivity [r_pos j])
  simp [scale, hp]

private theorem coeff_G_zero (n : ℕ) : coeff 2 (G n 0) = (-1 : ℝ)^n * amp n := by
  rw [G, coeff_C_mul, coeff_W, scale_zero, amp, denom]
  simp only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
  have hw : weight n = (-1 : ℝ)^n / (2 * r n * ((n + 1).centralBinom : ℝ)) := by
    unfold weight
    rw [mul_assoc (2 : ℝ), binom_step]
    ring
  rw [hw]
  unfold v
  field_simp [(r_pos n).ne', (binom_pos (n + 1)).ne']

private theorem series_limit :
    Tendsto (fun N => ∑ n ∈ range N, (-1 : ℝ)^n * amp n) atTop (𝓝 (∑' n, z n)) := by
  have hF := boundary (b := fun n k => coeff 2 (F n k)) (M := 13 * bound)
    (by positivity [bound_nonneg]) (fun n k => by simpa [Nat.add_comm] using coeff_F_abs_le n k)
  have hG := boundary (b := fun n k => coeff 2 (G k n)) (M := 13 * bound)
    (by positivity [bound_nonneg]) (fun n k => coeff_G_abs_le k n)
  have hz : Summable z := summable_shifted_pow 11 (by decide)
  have hlim := hz.tendsto_sum_tsum_nat.sub (hF.sub hG)
  simp only [sub_zero] at hlim
  refine hlim.congr fun N => ?_
  have h := congrArg (coeff 2 : ℝ⟦X⟧ → ℝ) (rectangle N N)
  simp only [map_sub, map_sum, coeff_F_zero, coeff_G_zero] at h
  linarith

private theorem bracket_zero (n : ℕ) : bracket n 0 =
    v n^2 + 5 * v n * harm 1 n 0 + (25 * (harm 1 n 0)^2 - 15 * harm 2 n 0) / 2 := by
  have hs (p : ℕ) : harm p (n + 1) 0 = harm p n 0 + v n^p := by
    simp [harm, sum_range_succ]
  simp only [bracket, hs, pow_one]
  ring

private theorem harm_sq_le (n : ℕ) : harm 2 n 0 ≤ (harm 1 n 0)^2 := by
  simp only [harm, zero_add, pow_one]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    have h : 0 ≤ ∑ j ∈ range n, v j := sum_nonneg fun j _ => (v_pos j).le
    nlinarith [mul_nonneg h (v_pos n).le]

private theorem five_mul_harm_le_bracket (n : ℕ) : 5 * harm 2 n 0 ≤ bracket n 0 := by
  rw [bracket_zero]
  have h := (harm_bounds 1 n 0 (by decide)).1
  nlinarith [harm_sq_le n, mul_nonneg (v_pos n).le h, sq_nonneg (v n)]

private theorem bracket_nonneg (n : ℕ) : 0 ≤ bracket n 0 :=
  (mul_nonneg (by norm_num) (harm_bounds 2 n 0 (by decide)).1).trans (five_mul_harm_le_bracket n)

private theorem bracket_limit :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => bracket n 0) atTop (𝓝 L) := by
  have hv : Summable v := summable_shifted_pow 4 (by decide)
  have hv2 : Summable (fun n => v n^2) :=
    hv.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n =>
      pow_le_of_le_one (v_pos n).le (v_le_one n) (by decide))
  have hA : Tendsto (fun n => harm 1 n 0) atTop (𝓝 mass) := by
    simpa only [harm, zero_add, pow_one, mass] using hv.tendsto_sum_tsum_nat
  have hB : Tendsto (fun n => harm 2 n 0) atTop (𝓝 (∑' n, v n^2)) := by
    simpa only [harm, zero_add] using hv2.tendsto_sum_tsum_nat
  have h0 := hv.tendsto_atTop_zero
  have hlim : Tendsto (fun n => bracket n 0) atTop (𝓝 ((25 * mass^2 - 15 * ∑' n, v n^2) / 2)) := by
    simpa only [bracket_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
      zero_add] using (((h0.pow 2).add ((h0.const_mul 5).mul hA)).add
        ((((hA.pow 2).const_mul 25).sub (hB.const_mul 15)).div_const 2))
  refine ⟨_, ?_, hlim⟩
  have hL : 5 ≤ (25 * mass^2 - 15 * ∑' n, v n^2) / 2 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : 1 ≤ harm 2 n 0 := by
      unfold harm
      calc
        1 = v (0 + 0)^2 := by norm_num [v, r]
        _ ≤ _ := single_le_sum (fun j _ => sq_nonneg (v (0 + j))) (mem_range.mpr hn)
    linarith [five_mul_harm_le_bracket n]
  linarith

private theorem denom_step (n : ℕ) : 2 * denom n ≤ denom (n + 1) := by
  have hr : r n ≤ r (n + 1) := by simp [r]
  have hb : 2 * ((n + 1).centralBinom : ℝ) ≤ ((n + 1 + 1).centralBinom : ℝ) := by
    apply (mul_le_mul_iff_right₀ (r_pos (n + 1))).mp
    rw [binom_step (n + 1)]
    have hp := binom_pos (n + 1)
    simp only [r, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]
  unfold denom
  calc
    _ = 2 * r n ^ 3 * (2 * ((n + 1).centralBinom : ℝ)) := by ring
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r_pos n).le hr 3) (by norm_num))
        hb (by positivity [binom_pos (n + 1)]) (by positivity [r_pos (n + 1)])

private theorem amp_eventually_decreasing : ∀ᶠ n in atTop, amp (n + 1) < amp n := by
  obtain ⟨L, hL, hlim⟩ := bracket_limit
  have hshift : Tendsto (fun n => bracket (n + 1) 0) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n => 2 * bracket n 0 - bracket (n + 1) 0) atTop (𝓝 L) := by
    simpa only [show 2 * L - L = L by ring] using (hlim.const_mul 2).sub hshift
  filter_upwards [hd.eventually_const_lt hL] with n hn
  have hN : bracket (n + 1) 0 < 2 * bracket n 0 := sub_pos.mp hn
  calc
    amp (n + 1) < 5 * (2 * bracket n 0) / denom (n + 1) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hN (by norm_num)) (denom_pos _)
    _ ≤ 5 * (2 * bracket n 0) / (2 * denom n) :=
      div_le_div_of_nonneg_left (by positivity [bracket_nonneg n]) (by positivity [denom_pos n])
        (denom_step n)
    _ = amp n := by unfold amp; ring

private theorem amp_le_geometric (n : ℕ) : amp n ≤ 5 * bound * (1 / 4 : ℝ)^n := by
  have hr : 1 ≤ r n := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : (4 : ℝ)^(n + 1) ≤ 2 * r n * ((n + 1).centralBinom : ℝ) := by
    unfold r
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom (n + 1) (Nat.succ_pos n)
  have hdenom : (4 : ℝ)^n ≤ denom n := by
    calc
      _ ≤ (4 : ℝ)^(n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      _ ≤ _ := hb
      _ ≤ _ := by
        unfold denom
        gcongr
        exact (by simpa using pow_le_pow_right₀ hr (show 1 ≤ (3 : ℕ) by decide))
  calc
    amp n ≤ 5 * bound / denom n := by
      unfold amp
      have h := (le_abs_self (bracket n 0)).trans (bracket_abs_le n 0)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (denom_pos n).le
    _ ≤ 5 * bound / (4 : ℝ)^n := by
      gcongr
      positivity [bound_nonneg]
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow, one_div]

private def partialSum (n : ℕ) : ℝ := ∑ j ∈ range n, (-1 : ℝ)^j * amp j

/-- Two successive omitted terms give a strict lower bound on the error. -/
private theorem error_even (n : ℕ) (h : ∀ m ≥ 2 * n, amp (m + 1) < amp m) :
    0 < (∑' j, z j) - partialSum (2 * n) ∧ (∑' j, z j) - partialSum (2 * n) ≤ amp (2 * n) := by
  let f (j : ℕ) := amp (2 * n + j)
  have hf : Antitone f := antitone_nat_of_succ_le fun j => by
    exact (h (2 * n + j) (by omega)).le
  have hlim : Tendsto (fun m => ∑ j ∈ range m, (-1 : ℝ)^j * f j) atTop
      (𝓝 ((∑' j, z j) - partialSum (2 * n))) := by
    have hcomp : Tendsto (fun m => m + 2 * n) atTop atTop := tendsto_add_atTop_nat _
    refine ((series_limit.comp hcomp).sub_const (partialSum (2 * n))).congr fun m => ?_
    change partialSum (m + 2 * n) - partialSum (2 * n) = _
    simp only [partialSum]
    rw [add_comm m, sum_range_add, add_sub_cancel_left]
    apply sum_congr rfl
    intro j _
    simp [pow_add, f, pow_mul]
  have hlo := hf.alternating_series_le_tendsto hlim 1
  have hhi := hf.tendsto_le_alternating_series hlim 0
  norm_num [sum_range_succ, f] at hlo hhi
  have hfirst := h (2 * n) le_rfl
  constructor <;> linarith

private theorem eventual_tail :
    ∀ᶠ n : ℕ in atTop, 0 < (∑' j, z j) - partialSum (2 * n) ∧
      (∑' j, z j) - partialSum (2 * n) ≤ (1 / 8 : ℝ)^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp amp_eventually_decreasing
  have hlimit : Tendsto (fun n : ℕ => 5 * bound * (1 / 2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (5 * bound)
  filter_upwards [eventually_ge_atTop N, hlimit.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with n hn hs
  obtain ⟨hlo, hhi⟩ := error_even n (fun m hm => hN m (by omega))
  refine ⟨hlo, hhi.trans ?_⟩
  calc
    _ ≤ 5 * bound * (1 / 4 : ℝ)^(2 * n) := amp_le_geometric _
    _ = (1 / 8 : ℝ)^n * (5 * bound * (1 / 2 : ℝ)^n) := by
      rw [pow_mul, show (1 / 4 : ℝ)^2 = (1 / 8) * (1 / 2) by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs.le

private theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ j ∈ Icc 1 n, f j) = ∑ j ∈ range n, f (j + 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [add_comm 1]

private theorem harm_four (n : ℕ) : harm 1 n 0 =
    ∑ j ∈ Icc 1 n, (1 : ℝ) / (j : ℝ)^4 := by
  rw [sum_Icc_one]
  simp only [harm, zero_add, pow_one, v, r, Nat.cast_add, Nat.cast_one]

private theorem harm_eight (n : ℕ) : harm 2 n 0 =
    ∑ j ∈ Icc 1 n, (1 : ℝ) / (j : ℝ)^8 := by
  rw [sum_Icc_one]
  simp only [harm, zero_add, v, r, Nat.cast_add, Nat.cast_one, div_pow, one_pow, ← pow_mul,
    Nat.reduceMul]

private def rationalTerm (k : ℕ) : ℚ :=
  let v : ℚ := 1 / (k : ℚ)^4
  let A := ∑ j ∈ Icc 1 (k - 1), 1 / (j : ℚ)^4
  let B := ∑ j ∈ Icc 1 (k - 1), 1 / (j : ℚ)^8
  5 * (-1 : ℚ)^(k + 1) / (2 * (k : ℚ)^3 * ((2 * k).choose k : ℚ)) *
    (v^2 + 5 * v * A + (25 * A^2 - 15 * B) / 2)

private theorem cast_rationalTerm_succ (n : ℕ) :
    (rationalTerm (n + 1) : ℝ) = (-1 : ℝ)^n * amp n := by
  rw [amp, bracket_zero, harm_four, harm_eight]
  unfold rationalTerm denom v r
  push_cast
  simp only [Nat.centralBinom_eq_two_mul_choose]
  have hsgn : (-1 : ℝ)^(n + 1 + 1) = (-1 : ℝ)^n := by simp [pow_succ]
  rw [hsgn]
  ring

private theorem cast_truncation (n : ℕ) :
    ((∑ k ∈ Icc 1 n, rationalTerm k : ℚ) : ℝ) = partialSum n := by
  rw [Rat.cast_sum, sum_Icc_one, partialSum]
  exact sum_congr rfl fun j _ => cast_rationalTerm_succ j

/-- Conversion of the Dirichlet series to real terms as in
`RiemannZetaValues.apery_central_binomial_series.lean`. -/
private theorem zeta_real : riemannZeta 11 = ((∑' j, z j : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (11 : ℂ).re)]
  refine tsum_congr fun j => ?_
  rw [show (11 : ℂ) = ((11 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  simp only [z, r, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast]

end

end OMA.ZetaEleven

open OMA.ZetaEleven in
theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R1.H1 := by
  change ∃ x : ℝ, riemannZeta 11 = (x : ℂ) ∧ ∀ᶠ n : ℕ in atTop,
    0 < x - ((∑ k ∈ Icc 1 (2 * n), rationalTerm k : ℚ) : ℝ) ∧
      x - ((∑ k ∈ Icc 1 (2 * n), rationalTerm k : ℚ) : ℝ) ≤ (1 / 8 : ℝ)^n
  exact ⟨∑' j, z j, zeta_real, by simpa only [cast_truncation] using eventual_tail⟩

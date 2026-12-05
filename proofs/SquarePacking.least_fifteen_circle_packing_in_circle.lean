import FormalConjectures.Wikipedia.SquarePacking
/-!
# Optimal Packing of 15 Unit Circles in a Circle
-/
open scoped NNReal Real EuclideanGeometry
namespace SP15
noncomputable def s5 : ℝ := Real.sqrt 5
noncomputable def t15 : ℝ := Real.sqrt (1 + 2 / s5)
noncomputable def rIn : ℝ := Real.sqrt (2 + 2 / s5)
noncomputable def rho15 : ℝ := Real.sqrt (6 + 2 / s5 + 4 * t15)
lemma s5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s5_bounds : (223606797 / 100000000 : ℝ) < s5 ∧ s5 < 223606798 / 100000000 := by
  constructor
  · rw [s5, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [s5, Real.sqrt_lt' (by norm_num)]; norm_num
lemma t15_sq : t15 ^ 2 = 1 + 2 / s5 := by
  apply Real.sq_sqrt
  have := s5_pos; positivity
lemma t15_pos : 0 < t15 := by
  apply Real.sqrt_pos.mpr
  have := s5_pos; positivity
lemma t15_bounds : (137638192 / 100000000 : ℝ) < t15 ∧ t15 < 137638193 / 100000000 := by
  have ⟨hs1, hs2⟩ := s5_bounds
  have hs0 : 0 < s5 := s5_pos
  constructor
  · rw [t15, Real.lt_sqrt (by norm_num)]
    have h1 : (2 : ℝ) / s5 > 2 / (223606798 / 100000000) :=
      div_lt_div_of_pos_left (by norm_num) hs0 hs2
    linarith
  · rw [t15, Real.sqrt_lt' (by norm_num)]
    have h1 : (2 : ℝ) / s5 < 2 / (223606797 / 100000000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs1
    linarith
lemma rIn_sq : rIn ^ 2 = 2 + 2 / s5 := by
  apply Real.sq_sqrt
  have := s5_pos; positivity
lemma rIn_sq_eq : rIn ^ 2 = t15 ^ 2 + 1 := by
  rw [rIn_sq, t15_sq]; ring
lemma rIn_pos : 0 < rIn := by
  apply Real.sqrt_pos.mpr
  have := s5_pos; positivity
lemma rIn_bounds : (17013016 / 10000000 : ℝ) < rIn ∧ rIn < 17013017 / 10000000 := by
  have ⟨ht1, ht2⟩ := t15_bounds
  have hr2 : rIn ^ 2 = t15 ^ 2 + 1 := rIn_sq_eq
  have hr0 : 0 < rIn := rIn_pos
  constructor <;> nlinarith
lemma rho15_sq : rho15 ^ 2 = 6 + 2 / s5 + 4 * t15 := by
  apply Real.sq_sqrt
  have := s5_pos; have := t15_pos; positivity
lemma rho15_sq_eq : rho15 ^ 2 = (t15 + 2) ^ 2 + 1 := by
  have h1 := rho15_sq
  have h2 := t15_sq
  linarith
lemma rho15_pos : 0 < rho15 := by
  apply Real.sqrt_pos.mpr
  have := s5_pos; have := t15_pos; positivity
lemma rho15_bounds : (35213569 / 10000000 : ℝ) < rho15 ∧ rho15 < 35213570 / 10000000 := by
  have ⟨ht1, ht2⟩ := t15_bounds
  have hsq : rho15 ^ 2 = (t15 + 2) ^ 2 + 1 := rho15_sq_eq
  have hr0 : 0 < rho15 := rho15_pos
  constructor <;> nlinarith
lemma coe_nnreal_sqrt (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = Real.sqrt (x : ℝ) := by
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq x.coe_nonneg (NNReal.sqrt x).coe_nonneg]
  exact_mod_cast (NNReal.mul_self_sqrt x).symm
noncomputable def ansNN : ℝ≥0 :=
  1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 + 4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))
lemma ansNN_coe : (ansNN : ℝ) = 1 + rho15 := by
  simp only [ansNN, rho15, t15, s5, NNReal.coe_add, NNReal.coe_one, coe_nnreal_sqrt,
    NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
noncomputable def c72 : ℝ := (s5 - 1) / 4
noncomputable def s72 : ℝ := Real.sqrt (10 + 2 * s5) / 4
noncomputable def c144 : ℝ := -(s5 + 1) / 4
noncomputable def s144 : ℝ := Real.sqrt (10 - 2 * s5) / 4
lemma s72_sq : s72 ^ 2 = (10 + 2 * s5) / 16 := by
  rw [s72, div_pow, Real.sq_sqrt (by have := s5_pos; linarith)]; norm_num
lemma s144_sq : s144 ^ 2 = (10 - 2 * s5) / 16 := by
  have ⟨_, hs2⟩ := s5_bounds
  rw [s144, div_pow, Real.sq_sqrt (by linarith)]; norm_num
lemma cs72_sq : c72 ^ 2 + s72 ^ 2 = 1 := by
  rw [c72, s72_sq]; have h5 := s5_sq; nlinarith
lemma cs144_sq : c144 ^ 2 + s144 ^ 2 = 1 := by
  rw [c144, s144_sq]; have h5 := s5_sq; nlinarith
lemma s72_pos : 0 < s72 := by
  rw [s72]; have := s5_pos; positivity
lemma s144_pos : 0 < s144 := by
  rw [s144]; have ⟨_, hs2⟩ := s5_bounds
  apply div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
lemma s72_bounds : (9510565 / 10000000 : ℝ) < s72 ∧ s72 < 9510566 / 10000000 := by
  have ⟨hs1, hs2⟩ := s5_bounds
  have hsq := s72_sq
  have hp := s72_pos
  constructor <;> nlinarith
lemma s144_bounds : (5877852 / 10000000 : ℝ) < s144 ∧ s144 < 5877853 / 10000000 := by
  have ⟨hs1, hs2⟩ := s5_bounds
  have hsq := s144_sq
  have hp := s144_pos
  constructor <;> nlinarith
lemma s72_mul_s144 : s72 * s144 = s5 / 4 := by
  have h1 : (s72 * s144) ^ 2 = (s5 / 4) ^ 2 := by
    calc (s72 * s144) ^ 2 = s72 ^ 2 * s144 ^ 2 := by ring
      _ = ((10 + 2 * s5) / 16) * ((10 - 2 * s5) / 16) := by rw [s72_sq, s144_sq]
      _ = (100 - 4 * s5 ^ 2) / 256 := by ring
      _ = s5 ^ 2 / 16 := by rw [s5_sq]; ring
      _ = (s5 / 4) ^ 2 := by ring
  have hp1 : 0 ≤ s72 * s144 := mul_nonneg s72_pos.le s144_pos.le
  have hp2 : 0 ≤ s5 / 4 := by have := s5_pos; positivity
  nlinarith
lemma c72_mul_rIn_sq : (1 - c72) * rIn ^ 2 = 2 := by
  rw [c72, rIn_sq]
  have hs0 : s5 ≠ 0 := s5_pos.ne'
  have h5 := s5_sq
  field_simp
  nlinarith
lemma s72_mul_t15 : s72 * t15 = 1 + c72 := by
  have h1 : (s72 * t15) ^ 2 = (1 + c72) ^ 2 := by
    rw [mul_pow, s72_sq, t15_sq, c72]
    have hs0 : s5 ≠ 0 := s5_pos.ne'
    have h5 := s5_sq
    field_simp
    nlinarith
  have hp1 : 0 ≤ s72 * t15 := mul_nonneg s72_pos.le t15_pos.le
  have hp2 : 0 ≤ 1 + c72 := by rw [c72]; have := s5_pos; linarith
  nlinarith
lemma c72_mul_t15_add_s72 : c72 * t15 + s72 = t15 := by
  have hsq : (c72 * t15 + s72) ^ 2 = t15 ^ 2 := by
    have h5 := s5_sq
    have hst := s72_mul_t15
    have ht2 := t15_sq
    have hs2 := s72_sq
    have hu := cs72_sq
    have hs0 : s5 ≠ 0 := s5_pos.ne'
    have : (c72 * t15 + s72) ^ 2 = c72 ^ 2 * t15 ^ 2 + 2 * c72 * (s72 * t15) + s72 ^ 2 := by ring
    rw [this, hst]
    have h_rel : (1 - c72 ^ 2) * t15 ^ 2 = 2 * c72 * (1 + c72) + s72 ^ 2 := by
      rw [ht2, hs2, c72]
      field_simp
      nlinarith
    nlinarith
  have hp1 : 0 ≤ c72 * t15 + s72 := by
    have ⟨hs1, _⟩ := s5_bounds
    have : 0 < c72 := by rw [c72]; linarith
    have := t15_pos; have := s72_pos; nlinarith
  have hp2 : 0 ≤ t15 := t15_pos.le
  nlinarith
noncomputable def rotC : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => c72
  | ⟨2, _⟩ => c144
  | ⟨3, _⟩ => c144
  | ⟨4, _⟩ => c72
noncomputable def rotS : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => s72
  | ⟨2, _⟩ => s144
  | ⟨3, _⟩ => -s144
  | ⟨4, _⟩ => -s72
lemma rot_unit (k : Fin 5) : rotC k ^ 2 + rotS k ^ 2 = 1 := by
  fin_cases k
  · simp [rotC, rotS]
  · simpa [rotC, rotS] using cs72_sq
  · simpa [rotC, rotS] using cs144_sq
  · simpa [rotC, rotS] using cs144_sq
  · simpa [rotC, rotS] using cs72_sq
lemma rot_mul_cos (j k : Fin 5) :
    rotC j * rotC k + rotS j * rotS k = rotC (k - j) := by
  have h5 := s5_sq
  have hs72 := s72_sq
  have hs144 := s144_sq
  have hprod := s72_mul_s144
  have h1 : c72 * c72 + s72 * s72 = 1 := by linarith [cs72_sq]
  have h2 : c144 * c144 + s144 * s144 = 1 := by linarith [cs144_sq]
  have h3 : c72 * c72 - s72 * s72 = c144 := by rw [c72, c144]; nlinarith only [h5, hs72, hs144]
  have h4 : c144 * c144 - s144 * s144 = c72 := by rw [c72, c144]; nlinarith only [h5, hs72, hs144]
  have h5a : c72 * c144 + s72 * s144 = c72 := by rw [c72, c144]; nlinarith only [h5, hs72, hs144, hprod]
  have h5b : c72 * c144 - s72 * s144 = c144 := by rw [c72, c144]; nlinarith only [h5, hs72, hs144, hprod]
  clear h5 hs72 hs144 hprod
  fin_cases j <;> fin_cases k
  all_goals first | change _ = rotC 0 | change _ = rotC 1 | change _ = rotC 2
  all_goals dsimp only [rotC, rotS]; linarith
lemma rot_mul_sin (j k : Fin 5) :
    rotC j * rotS k - rotS j * rotC k = rotS (k - j) := by
  have h5 := s5_sq
  have hs72 := s72_sq
  have hs144 := s144_sq
  have hprod := s72_mul_s144
  have ⟨hs72_lo, _⟩ := s72_bounds
  have ⟨hs144_lo, _⟩ := s144_bounds
  have ⟨h5_lo, h5_hi⟩ := s5_bounds
  have hc72_pos : 0 < c72 := by rw [c72]; linarith
  have hc144_neg : c144 < 0 := by rw [c144]; linarith
  have h_c72s144_add : c72 * s144 + s72 * c144 = -s144 := by
    have hsq : (c72 * s144 + s72 * c144) ^ 2 = (-s144) ^ 2 := by
      rw [c72, c144]; nlinarith only [h5, hs72, hs144, hprod]
    have hneg : c72 * s144 + s72 * c144 ≤ 0 := by
      have h1 : c72 * s144 < 31 / 100 * 6 / 10 := by
        have := s144_bounds; rw [c72]; nlinarith only [h5_lo, h5_hi, this.1, this.2]
      have h2 : s72 * c144 < -(9 / 10 * 8 / 10) := by
        rw [c144]; nlinarith only [h5_lo, h5_hi, hs72_lo]
      linarith
    nlinarith only [hsq, hneg, hs144_lo]
  have h_c72s144_sub : c72 * s144 - s72 * c144 = s72 := by
    have hsq : (c72 * s144 - s72 * c144) ^ 2 = s72 ^ 2 := by
      rw [c72, c144]; nlinarith only [h5, hs72, hs144, hprod]
    have hpos : 0 ≤ c72 * s144 - s72 * c144 := by
      nlinarith only [hc72_pos, hc144_neg, hs72_lo, hs144_lo]
    nlinarith only [hsq, hpos, hs72_lo]
  have h_2cs72 : 2 * c72 * s72 = s144 := by
    have hsq : (2 * c72 * s72) ^ 2 = s144 ^ 2 := by
      rw [c72]; nlinarith only [h5, hs72, hs144]
    have hpos : 0 ≤ 2 * c72 * s72 := by nlinarith only [hc72_pos, hs72_lo]
    nlinarith only [hsq, hpos, hs144_lo]
  have h_2cs144 : 2 * c144 * s144 = -s72 := by
    have hsq : (2 * c144 * s144) ^ 2 = (-s72) ^ 2 := by
      rw [c144]; nlinarith only [h5, hs72, hs144]
    have hneg : 2 * c144 * s144 ≤ 0 := by nlinarith only [hc144_neg, hs144_lo]
    nlinarith only [hsq, hneg, hs72_lo]
  clear h5 hs72 hs144 hprod hs72_lo hs144_lo h5_lo h5_hi hc72_pos hc144_neg
  fin_cases j <;> fin_cases k
  all_goals first
    | change _ = rotS 0 | change _ = rotS 1 | change _ = rotS 2 | change _ = rotS 3 | change _ = rotS 4
  all_goals dsimp only [rotC, rotS]; linarith
noncomputable def rotPt (k : Fin 5) (x y : ℝ) : ℝ × ℝ :=
  (rotC k * x - rotS k * y, rotS k * x + rotC k * y)
lemma rotPt_norm_sq (k : Fin 5) (x y : ℝ) :
    (rotPt k x y).1 ^ 2 + (rotPt k x y).2 ^ 2 = x ^ 2 + y ^ 2 := by
  have hu := rot_unit k
  simp only [rotPt]
  nlinarith
lemma rotPt_dist_sq (j k : Fin 5) (x1 y1 x2 y2 : ℝ) :
    ((rotPt j x1 y1).1 - (rotPt k x2 y2).1) ^ 2 +
    ((rotPt j x1 y1).2 - (rotPt k x2 y2).2) ^ 2 =
    (x1 - (rotPt (k - j) x2 y2).1) ^ 2 + (y1 - (rotPt (k - j) x2 y2).2) ^ 2 := by
  have hu1 := rot_unit j
  have hu2 := rot_unit k
  have hu3 := rot_unit (k - j)
  have hmc := rot_mul_cos j k
  have hms := rot_mul_sin j k
  simp only [rotPt]
  linear_combination
    (x1 ^ 2 + y1 ^ 2) * hu1 + (x2 ^ 2 + y2 ^ 2) * (hu2 - hu3)
    - 2 * (x1 * x2 + y1 * y2) * hmc + 2 * (x1 * y2 - y1 * x2) * hms
noncomputable def baseX : Fin 3 → ℝ
  | ⟨0, _⟩ => t15
  | ⟨1, _⟩ => t15 + 2
  | ⟨2, _⟩ => t15 + 2
noncomputable def baseY : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
lemma sq_sum_ge4_x_ge {x y : ℝ} (h : 2 ≤ x) : 4 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
lemma sq_sum_ge4_x_le {x y : ℝ} (h : x ≤ -2) : 4 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
lemma sq_sum_ge4_y_ge {x y : ℝ} (h : 2 ≤ y) : 4 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x]
lemma sq_sum_ge4_y_le {x y : ℝ} (h : y ≤ -2) : 4 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x]
lemma sq_sum_ge4_both_pos {x y : ℝ} (hx : 13 / 10 ≤ x) (hy : 18 / 10 ≤ y) : 4 ≤ x ^ 2 + y ^ 2 := by
  nlinarith
lemma sq_sum_ge4_pos_neg {x y : ℝ} (hx : 13 / 10 ≤ x) (hy : y ≤ -18 / 10) : 4 ≤ x ^ 2 + y ^ 2 := by
  nlinarith
lemma base_dist_ge_two (a b : Fin 3) (m : Fin 5) (h : a ≠ b ∨ m ≠ 0) :
    4 ≤ (baseX a - (rotPt m (baseX b) (baseY b)).1) ^ 2 +
        (baseY a - (rotPt m (baseX b) (baseY b)).2) ^ 2 := by
  have ⟨ht1, ht2⟩ : (1376 / 1000 : ℝ) < t15 ∧ t15 < 1377 / 1000 := by
    have ⟨h1, h2⟩ := t15_bounds; constructor <;> linarith
  have ⟨hc1, hc2⟩ : (309 / 1000 : ℝ) < c72 ∧ c72 < 310 / 1000 := by
    have ⟨h1, h2⟩ := s5_bounds; rw [c72]; constructor <;> linarith
  have ⟨hs1, hs2⟩ : (951 / 1000 : ℝ) < s72 ∧ s72 < 952 / 1000 := by
    have ⟨h1, h2⟩ := s72_bounds; constructor <;> linarith
  have ⟨hd1, hd2⟩ : (-810 / 1000 : ℝ) < c144 ∧ c144 < -809 / 1000 := by
    have ⟨h1, h2⟩ := s5_bounds; rw [c144]; constructor <;> linarith
  have ⟨he1, he2⟩ : (587 / 1000 : ℝ) < s144 ∧ s144 < 588 / 1000 := by
    have ⟨h1, h2⟩ := s144_bounds; constructor <;> linarith
  have ⟨h_ct1, h_ct2⟩ : (425 / 1000 : ℝ) < c72 * t15 ∧ c72 * t15 < 427 / 1000 := by
    constructor <;> nlinarith only [hc1, hc2, ht1, ht2]
  have ⟨h_st1, h_st2⟩ : (1308 / 1000 : ℝ) < s72 * t15 ∧ s72 * t15 < 1311 / 1000 := by
    constructor <;> nlinarith only [hs1, hs2, ht1, ht2]
  have ⟨h_dt1, h_dt2⟩ : (-1116 / 1000 : ℝ) < c144 * t15 ∧ c144 * t15 < -1113 / 1000 := by
    constructor <;> nlinarith only [hd1, hd2, ht1, ht2]
  have ⟨h_et1, h_et2⟩ : (807 / 1000 : ℝ) < s144 * t15 ∧ s144 * t15 < 810 / 1000 := by
    constructor <;> nlinarith only [he1, he2, ht1, ht2]
  have h_id1 : c72 * t15 + s72 = t15 := c72_mul_t15_add_s72
  have h_in1 : 4 ≤ (t15 - (c72 * t15 - s72 * 1)) ^ 2 + (1 - (s72 * t15 + c72 * 1)) ^ 2 := by
    have h1 := c72_mul_rIn_sq; have hu := cs72_sq; have hr := rIn_sq_eq
    have hid : (t15 - (c72 * t15 - s72 * 1)) ^ 2 + (1 - (s72 * t15 + c72 * 1)) ^ 2 =
        (t15 ^ 2 + 1) * (1 + (c72 ^ 2 + s72 ^ 2) - 2 * c72) := by ring
    rw [hid, hu, ← hr]; linarith
  have h_in4 : 4 ≤ (t15 - (c72 * t15 - -s72 * 1)) ^ 2 + (1 - (-s72 * t15 + c72 * 1)) ^ 2 := by
    have h1 := c72_mul_rIn_sq; have hu := cs72_sq; have hr := rIn_sq_eq
    have hid : (t15 - (c72 * t15 - -s72 * 1)) ^ 2 + (1 - (-s72 * t15 + c72 * 1)) ^ 2 =
        (t15 ^ 2 + 1) * (1 + (c72 ^ 2 + s72 ^ 2) - 2 * c72) := by ring
    rw [hid, hu, ← hr]; linarith
  have h_in_q2_1 :
      4 ≤ (t15 - (c72 * (t15 + 2) - s72 * -1)) ^ 2 + (1 - (s72 * (t15 + 2) + c72 * -1)) ^ 2 := by
    have h_st' := s72_mul_t15; have hu := cs72_sq
    have e1 : t15 - (c72 * (t15 + 2) - s72 * -1) = -2 * c72 := by linarith
    have e2 : 1 - (s72 * (t15 + 2) + c72 * -1) = -2 * s72 := by linarith
    rw [e1, e2]; nlinarith only [hu]
  have h_q2_in_4 :
      4 ≤ (t15 + 2 - (c72 * t15 - -s72 * 1)) ^ 2 + (-1 - (-s72 * t15 + c72 * 1)) ^ 2 := by
    have h_st' := s72_mul_t15
    have e1 : t15 + 2 - (c72 * t15 - -s72 * 1) = 2 := by linarith
    have e2 : -1 - (-s72 * t15 + c72 * 1) = 0 := by linarith
    rw [e1, e2]; norm_num
  match a, b, m with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exfalso; exact h.elim (fun ha => ha rfl) (fun hm => hm rfl)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact h_in1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, he1]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_y_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_et1, hd2]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨4, _⟩ => exact h_in4
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    apply sq_sum_ge4_x_le; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    apply sq_sum_ge4_y_le; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_st1, hs1, hc1]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he1]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he2]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨4, _⟩ =>
    apply sq_sum_ge4_y_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_st1, hs1, hc2]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    apply sq_sum_ge4_x_le; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact h_in_q2_1
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he2]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he1]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨4, _⟩ =>
    apply sq_sum_ge4_y_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_st1, hs1, hc1]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hs1]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, he1]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, he2]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨4, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_id1]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exfalso; exact h.elim (fun ha => ha rfl) (fun hm => hm rfl)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hc2, hs1]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he1]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he2]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨4, _⟩ =>
    apply sq_sum_ge4_y_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_st1, hs1, hc2]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    apply sq_sum_ge4_y_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    apply sq_sum_ge4_pos_neg
    · dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hc2, hs2]
    · dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_st1, hs1, hc2]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he2]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he1]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨4, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hc2, hs1]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hs1]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, he1]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, he2]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨4, _⟩ => exact h_q2_in_4
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    apply sq_sum_ge4_y_le; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hc2, hs1]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he1]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he2]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨4, _⟩ =>
    apply sq_sum_ge4_both_pos
    · dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hc2, hs2]
    · dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_st1, hs1, hc2]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exfalso; exact h.elim (fun ha => ha rfl) (fun hm => hm rfl)
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    apply sq_sum_ge4_y_le; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [h_st1, hs1, hc2]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he2]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨3, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_dt2, hd2, he1]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨4, _⟩ =>
    apply sq_sum_ge4_x_ge; dsimp only [baseX, baseY, rotPt, rotC, rotS]; linarith only [ht1, h_ct2, hc2, hs1]
noncomputable def center15 (i : Fin 15) : ℝ² :=
  let a : Fin 3 := ⟨i.1 / 5, by omega⟩
  let k : Fin 5 := ⟨i.1 % 5, by omega⟩
  let p := rotPt k (baseX a) (baseY a)
  WithLp.toLp 2 ![p.1, p.2]
lemma norm_sq_r2 (p : ℝ²) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]
lemma toLp2_zero (x y : ℝ) : (WithLp.toLp 2 ![x, y] : ℝ²) 0 = x := rfl
lemma toLp2_one (x y : ℝ) : (WithLp.toLp 2 ![x, y] : ℝ²) 1 = y := rfl
lemma base_norm_sq_le (a : Fin 3) : baseX a ^ 2 + baseY a ^ 2 ≤ (t15 + 2) ^ 2 + 1 := by
  have ht : 0 < t15 := t15_pos
  fin_cases a <;> simp only [baseX, baseY] <;> nlinarith
lemma center15_norm_le (i : Fin 15) : ‖center15 i‖ ≤ rho15 := by
  have hsq : ‖center15 i‖ ^ 2 ≤ rho15 ^ 2 := by
    rw [norm_sq_r2]
    change (rotPt ⟨i.1 % 5, _⟩ (baseX ⟨i.1 / 5, _⟩) (baseY ⟨i.1 / 5, _⟩)).1 ^ 2 +
      (rotPt ⟨i.1 % 5, _⟩ (baseX ⟨i.1 / 5, _⟩) (baseY ⟨i.1 / 5, _⟩)).2 ^ 2 ≤ rho15 ^ 2
    rw [rotPt_norm_sq, rho15_sq_eq]
    exact base_norm_sq_le ⟨i.1 / 5, by omega⟩
  have h0 : 0 ≤ ‖center15 i‖ := norm_nonneg _
  have hr : 0 ≤ rho15 := rho15_pos.le
  nlinarith
lemma center15_dist_ge (i j : Fin 15) (hij : i ≠ j) : 2 ≤ ‖center15 i - center15 j‖ := by
  have hsq : 4 ≤ ‖center15 i - center15 j‖ ^ 2 := by
    rw [norm_sq_r2]
    change ((rotPt ⟨i.1 % 5, _⟩ (baseX ⟨i.1 / 5, _⟩) (baseY ⟨i.1 / 5, _⟩)).1 -
            (rotPt ⟨j.1 % 5, _⟩ (baseX ⟨j.1 / 5, _⟩) (baseY ⟨j.1 / 5, _⟩)).1) ^ 2 +
           ((rotPt ⟨i.1 % 5, _⟩ (baseX ⟨i.1 / 5, _⟩) (baseY ⟨i.1 / 5, _⟩)).2 -
            (rotPt ⟨j.1 % 5, _⟩ (baseX ⟨j.1 / 5, _⟩) (baseY ⟨j.1 / 5, _⟩)).2) ^ 2 ≥ 4
    rw [rotPt_dist_sq]
    apply base_dist_ge_two
    by_contra hcon
    push Not at hcon
    have h1 : i.1 / 5 = j.1 / 5 := congrArg Fin.val hcon.1
    have h2 : i.1 % 5 = j.1 % 5 := by
      have hm := congrArg Fin.val hcon.2
      simp only [Fin.val_sub, Fin.val_zero] at hm
      omega
    exact hij (Fin.ext (by omega))
  have h0 : 0 ≤ ‖center15 i - center15 j‖ := norm_nonneg _
  nlinarith
theorem exists_packing_15 :
    Nonempty (SquarePacking.Packing 15 SquarePacking.UnitCircle (SquarePacking.Circle ansNN)) := by
  refine ⟨⟨fun i => IsometryEquiv.vaddConst (center15 i), ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    simp only [IsometryEquiv.vaddConst_apply, vadd_eq_add] at hEq
    have hu1 : ‖u‖ < 1 := by
      have h1 : u 0 ^ 2 + u 1 ^ 2 < (1 : ℝ≥0) ^ 2 := hu
      have h2 : ‖u‖ ^ 2 < 1 := by rw [norm_sq_r2]; simpa using h1
      nlinarith [norm_nonneg u]
    have hv1 : ‖v‖ < 1 := by
      have h1 : v 0 ^ 2 + v 1 ^ 2 < (1 : ℝ≥0) ^ 2 := hv
      have h2 : ‖v‖ ^ 2 < 1 := by rw [norm_sq_r2]; simpa using h1
      nlinarith [norm_nonneg v]
    have hdiff : center15 i - center15 j = v - u := by
      have := congrArg (fun x => x - (u + center15 j)) hEq
      abel_nf at this ⊢
      simpa using this.symm
    have hd := center15_dist_ge i j hij
    have htri : ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
    rw [hdiff] at hd
    linarith
  · intro i p ⟨u, hu, hp⟩
    subst hp
    simp only [IsometryEquiv.vaddConst_apply, vadd_eq_add]
    show (u + center15 i) 0 ^ 2 + (u + center15 i) 1 ^ 2 < (ansNN : ℝ) ^ 2
    rw [← norm_sq_r2, ansNN_coe]
    have hu1 : ‖u‖ < 1 := by
      have h1 : u 0 ^ 2 + u 1 ^ 2 < (1 : ℝ≥0) ^ 2 := hu
      have h2 : ‖u‖ ^ 2 < 1 := by rw [norm_sq_r2]; simpa using h1
      nlinarith [norm_nonneg u]
    have hc := center15_norm_le i
    have htri : ‖u + center15 i‖ ≤ ‖u‖ + ‖center15 i‖ := norm_add_le u (center15 i)
    have hlt : ‖u + center15 i‖ < 1 + rho15 := by linarith
    nlinarith [norm_nonneg (u + center15 i), rho15_pos]
lemma packing_to_centers {r : ℝ≥0}
    (P : SquarePacking.Packing 15 SquarePacking.UnitCircle (SquarePacking.Circle r)) :
    ∃ p : Fin 15 → ℝ², (1 : ℝ) ≤ (r : ℝ) ∧
      (∀ i, ‖p i‖ ≤ (r : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ ‖p i - p j‖) := by
  let p : Fin 15 → ℝ² := fun i => P.embeddings i 0
  have hmem_norm : ∀ x : ℝ², x ∈ SquarePacking.UnitCircle ↔ ‖x‖ < 1 := by
    intro x
    change x 0 ^ 2 + x 1 ^ 2 < (1 : ℝ≥0) ^ 2 ↔ ‖x‖ < 1
    rw [← norm_sq_r2]
    simp only [NNReal.coe_one, one_pow]
    constructor
    · intro h; nlinarith [norm_nonneg x]
    · intro h; nlinarith [norm_nonneg x]
  have hmem_r : ∀ x : ℝ², x ∈ SquarePacking.Circle r → ‖x‖ < (r : ℝ) := by
    intro x hx
    have h1 : x 0 ^ 2 + x 1 ^ 2 < (r : ℝ) ^ 2 := hx
    rw [← norm_sq_r2] at h1
    nlinarith [norm_nonneg x, r.coe_nonneg]
  have hrad : ∀ i, ‖p i‖ + 1 ≤ (r : ℝ) := by
    intro i
    by_contra hlt
    push Not at hlt
    set δ : ℝ := ‖p i‖ + 1 - (r : ℝ) with hδ_def
    have hδ_pos : 0 < δ := by linarith
    set t : ℝ := max 0 (1 - δ / 2)
    have ht_lt1 : t < 1 := by
      simp only [t, max_lt_iff]
      exact ⟨by norm_num, by linarith⟩
    have ht_nn : 0 ≤ t := le_max_left _ _
    by_cases h0 : p i = 0
    · let e0 : ℝ² := WithLp.toLp 2 ![t, 0]
      have he0_norm : ‖e0‖ = t := by
        have hsq : ‖e0‖ ^ 2 = t ^ 2 := by rw [norm_sq_r2]; simp [e0]
        nlinarith [norm_nonneg e0]
      have hu : e0 ∈ SquarePacking.UnitCircle := (hmem_norm e0).mpr (by rw [he0_norm]; exact ht_lt1)
      have him : P.embeddings i e0 ∈ SquarePacking.Circle r := P.inside i ⟨e0, hu, rfl⟩
      have hnr := hmem_r _ him
      have hiso : ‖P.embeddings i e0‖ = t := by
        calc ‖P.embeddings i e0‖ = dist (P.embeddings i e0) (P.embeddings i 0) := by
              rw [show P.embeddings i 0 = 0 from h0, dist_zero_right]
          _ = dist e0 0 := (P.embeddings i).dist_eq e0 0
          _ = ‖e0‖ := dist_zero_right e0
          _ = t := he0_norm
      have ht_ge : 1 - δ / 2 ≤ t := le_max_right _ _
      rw [h0, norm_zero] at hδ_def
      linarith
    · have hp_pos : 0 < ‖p i‖ := norm_pos_iff.mpr h0
      let q : ℝ² := (1 + t / ‖p i‖) • p i
      let u : ℝ² := (P.embeddings i).symm q
      have hu_norm : ‖u‖ = t := by
        calc ‖u‖ = dist u 0 := (dist_zero_right u).symm
          _ = dist (P.embeddings i u) (P.embeddings i 0) := ((P.embeddings i).dist_eq u 0).symm
          _ = dist q (p i) := by simp [u, p]
          _ = ‖q - p i‖ := dist_eq_norm q (p i)
          _ = ‖(t / ‖p i‖) • p i‖ := by
              congr 1; simp only [q, add_smul, one_smul]; abel
          _ = |t / ‖p i‖| * ‖p i‖ := norm_smul _ _
          _ = (t / ‖p i‖) * ‖p i‖ := by rw [abs_of_nonneg (div_nonneg ht_nn hp_pos.le)]
          _ = t := div_mul_cancel₀ t hp_pos.ne'
      have hu_mem : u ∈ SquarePacking.UnitCircle := (hmem_norm u).mpr (by rw [hu_norm]; exact ht_lt1)
      have hq_mem : q ∈ SquarePacking.Circle r :=
        P.inside i ⟨u, hu_mem, (P.embeddings i).apply_symm_apply q⟩
      have hq_norm := hmem_r q hq_mem
      have hq_eq : ‖q‖ = ‖p i‖ + t := by
        rw [show q = (1 + t / ‖p i‖) • p i from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ t hp_pos.ne']
      have ht_ge : 1 - δ / 2 ≤ t := le_max_right _ _
      linarith
  have h1r : (1 : ℝ) ≤ (r : ℝ) := by
    have := hrad ⟨0, by omega⟩
    linarith [norm_nonneg (p ⟨0, by omega⟩)]
  refine ⟨p, h1r, fun i => by linarith [hrad i], ?_⟩
  intro i j hij
  by_contra hlt
  push Not at hlt
  let m : ℝ² := (1 / 2 : ℝ) • (p i + p j)
  let ui : ℝ² := (P.embeddings i).symm m
  let uj : ℝ² := (P.embeddings j).symm m
  have hui : ‖ui‖ < 1 := by
    calc ‖ui‖ = dist ui 0 := (dist_zero_right ui).symm
      _ = dist (P.embeddings i ui) (P.embeddings i 0) := ((P.embeddings i).dist_eq ui 0).symm
      _ = dist m (p i) := by simp [ui, p]
      _ = ‖m - p i‖ := dist_eq_norm m (p i)
      _ = ‖(1 / 2 : ℝ) • (p j - p i)‖ := by
          congr 1; simp only [m]; module
      _ = (1 / 2 : ℝ) * ‖p j - p i‖ := by rw [norm_smul]; norm_num
      _ = (1 / 2 : ℝ) * ‖p i - p j‖ := by rw [norm_sub_rev]
      _ < 1 := by linarith
  have huj : ‖uj‖ < 1 := by
    calc ‖uj‖ = dist uj 0 := (dist_zero_right uj).symm
      _ = dist (P.embeddings j uj) (P.embeddings j 0) := ((P.embeddings j).dist_eq uj 0).symm
      _ = dist m (p j) := by simp [uj, p]
      _ = ‖m - p j‖ := dist_eq_norm m (p j)
      _ = ‖(1 / 2 : ℝ) • (p i - p j)‖ := by
          congr 1; simp only [m]; module
      _ = (1 / 2 : ℝ) * ‖p i - p j‖ := by rw [norm_smul]; norm_num
      _ < 1 := by linarith
  have hmi : m ∈ P.embeddings i '' SquarePacking.UnitCircle :=
    ⟨ui, (hmem_norm ui).mpr hui, by simp [ui]⟩
  have hmj : m ∈ P.embeddings j '' SquarePacking.UnitCircle :=
    ⟨uj, (hmem_norm uj).mpr huj, by simp [uj]⟩
  exact Set.disjoint_left.mp (P.disjoint hij) hmi hmj
noncomputable def gCos (r1 r2 : ℝ) : ℝ := (r1 ^ 2 + r2 ^ 2 - 4) / (2 * r1 * r2)
noncomputable def ang (r1 r2 : ℝ) : ℝ :=
  Real.arccos (max (-1) (min 1 (gCos r1 r2)))
lemma ang_symm (r1 r2 : ℝ) : ang r1 r2 = ang r2 r1 := by
  simp only [ang, gCos]
  ring_nf
lemma ang_nonneg (r1 r2 : ℝ) : 0 ≤ ang r1 r2 := Real.arccos_nonneg _
lemma ang_le_pi (r1 r2 : ℝ) : ang r1 r2 ≤ Real.pi := Real.arccos_le_pi _
lemma ang_ge_of_gCos_le {r1 r2 θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hg : gCos r1 r2 ≤ Real.cos θ) : θ ≤ ang r1 r2 := by
  have hcm1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hclamp : max (-1) (min 1 (gCos r1 r2)) ≤ Real.cos θ :=
    max_le hcm1 (le_trans (min_le_right _ _) hg)
  calc θ = Real.arccos (Real.cos θ) := (Real.arccos_cos hθ0 hθpi).symm
    _ ≤ Real.arccos (max (-1) (min 1 (gCos r1 r2))) := Real.arccos_le_arccos hclamp
lemma ang_ge_of_quad_le {r1 r2 θ : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hq : r1 ^ 2 + r2 ^ 2 - 4 ≤ 2 * r1 * r2 * Real.cos θ) : θ ≤ ang r1 r2 := by
  apply ang_ge_of_gCos_le hθ0 hθpi
  rw [gCos, div_le_iff₀ (by positivity)]
  linarith
noncomputable def polarAngle (u : ℝ²) : ℝ :=
  let a := Complex.arg ⟨u 0, u 1⟩
  if 0 ≤ a then a else a + 2 * Real.pi
lemma polarAngle_nonneg (u : ℝ²) : 0 ≤ polarAngle u := by
  simp only [polarAngle]
  have h := Complex.neg_pi_lt_arg ⟨u 0, u 1⟩
  split_ifs with h0
  · exact h0
  · linarith
lemma polarAngle_lt_two_pi (u : ℝ²) : polarAngle u < 2 * Real.pi := by
  simp only [polarAngle]
  have h := Complex.arg_le_pi ⟨u 0, u 1⟩
  split_ifs with h0
  · linarith [Real.pi_pos]
  · linarith
lemma cos_polarAngle (u : ℝ²) (hu : u ≠ 0) :
    Real.cos (polarAngle u) = u 0 / ‖u‖ := by
  have hz : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := by
    intro h
    apply hu
    ext i; fin_cases i
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h
  have hnorm : ‖(⟨u 0, u 1⟩ : ℂ)‖ = ‖u‖ := by
    have h1 : ‖(⟨u 0, u 1⟩ : ℂ)‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_r2 u
    nlinarith [norm_nonneg (⟨u 0, u 1⟩ : ℂ), norm_nonneg u]
  have hcos := Complex.cos_arg hz
  rw [hnorm] at hcos
  simp only [polarAngle]
  split_ifs
  · exact hcos
  · rw [Real.cos_add_two_pi]; exact hcos
lemma sin_polarAngle (u : ℝ²) (_hu : u ≠ 0) :
    Real.sin (polarAngle u) = u 1 / ‖u‖ := by
  have hnorm : ‖(⟨u 0, u 1⟩ : ℂ)‖ = ‖u‖ := by
    have h1 : ‖(⟨u 0, u 1⟩ : ℂ)‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_r2 u
    nlinarith [norm_nonneg (⟨u 0, u 1⟩ : ℂ), norm_nonneg u]
  have hsin := Complex.sin_arg (⟨u 0, u 1⟩ : ℂ)
  rw [hnorm] at hsin
  simp only [polarAngle]
  split_ifs
  · exact hsin
  · rw [Real.sin_add_two_pi]; exact hsin
lemma ang_le_gap {u v : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) (hdist : 2 ≤ ‖u - v‖)
    {d : ℝ} (hd0 : 0 ≤ d) (hcos_d : Real.cos d = Real.cos (polarAngle v - polarAngle u)) :
    ang ‖u‖ ‖v‖ ≤ d := by
  by_cases hpi : Real.pi < d
  · exact le_trans (ang_le_pi _ _) hpi.le
  · push Not at hpi
    have hru : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hrv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hdot : Real.cos d = (u 0 * v 0 + u 1 * v 1) / (‖u‖ * ‖v‖) := by
      rw [hcos_d, Real.cos_sub, cos_polarAngle v hv, cos_polarAngle u hu,
        sin_polarAngle v hv, sin_polarAngle u hu]
      field_simp [hru.ne', hrv.ne']
    have hsq : 4 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
      have h1 : 4 ≤ ‖u - v‖ ^ 2 := by nlinarith
      rw [norm_sq_r2] at h1
      exact h1
    have hnu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_r2 u
    have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq_r2 v
    have hdot_le : 2 * (u 0 * v 0 + u 1 * v 1) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 - 4 := by linarith
    have hcle : Real.cos d ≤ gCos ‖u‖ ‖v‖ := by
      rw [hdot, gCos, div_le_div_iff₀ (by positivity) (by positivity)]
      have huv : 0 < ‖u‖ * ‖v‖ := mul_pos hru hrv
      nlinarith only [hdot_le, huv]
    have hclamp : Real.cos d ≤ max (-1) (min 1 (gCos ‖u‖ ‖v‖)) :=
      le_trans (le_min (Real.cos_le_one d) hcle) (le_max_right _ _)
    calc ang ‖u‖ ‖v‖ = Real.arccos (max (-1) (min 1 (gCos ‖u‖ ‖v‖))) := rfl
      _ ≤ Real.arccos (Real.cos d) := Real.arccos_le_arccos hclamp
      _ = d := Real.arccos_cos hd0 hpi
lemma ang_le_sub_polar {u v : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) (hdist : 2 ≤ ‖u - v‖)
    (hle : polarAngle u ≤ polarAngle v) :
    ang ‖u‖ ‖v‖ ≤ polarAngle v - polarAngle u :=
  ang_le_gap hu hv hdist (sub_nonneg.mpr hle) rfl
lemma ang_le_wrap_polar {u v : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0) (hdist : 2 ≤ ‖u - v‖) :
    ang ‖u‖ ‖v‖ ≤ polarAngle v + 2 * Real.pi - polarAngle u := by
  have h0 : 0 ≤ polarAngle v + 2 * Real.pi - polarAngle u := by
    linarith [polarAngle_nonneg v, polarAngle_lt_two_pi u]
  apply ang_le_gap hu hv hdist h0
  have : polarAngle v + 2 * Real.pi - polarAngle u = (polarAngle v - polarAngle u) + 2 * Real.pi := by ring
  rw [this, Real.cos_add_two_pi]
def cycNext (L : List α) (i : Fin L.length) : α :=
  L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))
noncomputable def cycGap {n : ℕ} (p : Fin n → ℝ²) (L : List (Fin n)) (i : Fin L.length) : ℝ :=
  if h : i.1 + 1 < L.length then
    polarAngle (p (L[i.1 + 1]'h)) - polarAngle (p (L[i.1]))
  else
    polarAngle (p (L[0]'(Nat.zero_lt_of_lt i.2))) + 2 * Real.pi - polarAngle (p (L[i.1]))
lemma sum_cycGap_eq_two_pi {n : ℕ} (p : Fin n → ℝ²) (L : List (Fin n)) (hL : 0 < L.length) :
    ∑ i : Fin L.length, cycGap p L i = 2 * Real.pi := by
  set m := L.length
  have hm : 0 < m := hL
  let f : ℕ → ℝ := fun k => if hk : k < m then polarAngle (p (L[k]'hk)) else 0
  have hterm : ∀ i : Fin m, cycGap p L i =
      if i.1 + 1 < m then f (i.1 + 1) - f i.1 else f 0 + 2 * Real.pi - f i.1 := by
    intro i
    simp only [cycGap, f, i.2, hm, ↓reduceDIte]
    split_ifs with h <;> simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 < m then f (k + 1) - f k else f 0 + 2 * Real.pi - f k) m]
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hm', Finset.sum_range_succ]
  have hlast : ¬ (m' + 1 < m' + 1) := lt_irrefl _
  simp only [hlast, ↓reduceIte]
  have hmid : ∑ x ∈ Finset.range m', (if x + 1 < m' + 1 then f (x + 1) - f x else f 0 + 2 * Real.pi - f x)
      = ∑ x ∈ Finset.range m', (f (x + 1) - f x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    simp [Nat.succ_lt_succ hx]
  rw [hmid, Finset.sum_range_sub f m']
  ring
lemma ang_le_cycGap {n : ℕ} (p : Fin n → ℝ²) (L : List (Fin n))
    (hsort : L.Pairwise (fun a b => polarAngle (p a) ≤ polarAngle (p b)))
    (hnodup : L.Nodup) (hL2 : 2 ≤ L.length)
    (hnz : ∀ a ∈ L, p a ≠ 0)
    (hsep : ∀ a b, a ≠ b → 2 ≤ ‖p a - p b‖)
    (i : Fin L.length) :
    ang ‖p (L[i.1])‖ ‖p (cycNext L i)‖ ≤ cycGap p L i := by
  have hm : 0 < L.length := by omega
  have hne : L[i.1] ≠ cycNext L i := by
    simp only [cycNext]
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfin : i = ⟨(i.1 + 1) % L.length, Nat.mod_lt _ hm⟩ := hinj heq
    have hidx : i.1 = (i.1 + 1) % L.length := congrArg Fin.val hfin
    by_cases hlt : i.1 + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · have : i.1 + 1 = L.length := by omega
      rw [this, Nat.mod_self] at hidx; omega
  have ha_nz : p (L[i.1]) ≠ 0 := hnz _ (List.getElem_mem _)
  have hb_nz : p (cycNext L i) ≠ 0 := hnz _ (List.getElem_mem _)
  unfold cycGap
  split_ifs with hlt
  · have hnx : cycNext L i = L[i.1 + 1]'hlt := by
      simp only [cycNext, Nat.mod_eq_of_lt hlt]
    rw [hnx] at hne hb_nz ⊢
    have hle : polarAngle (p (L[i.1])) ≤ polarAngle (p (L[i.1 + 1]'hlt)) :=
      (List.pairwise_iff_getElem.mp hsort) i.1 (i.1 + 1) i.2 hlt (Nat.lt_succ_self _)
    exact ang_le_sub_polar ha_nz hb_nz (hsep _ _ hne) hle
  · have hmod : (i.1 + 1) % L.length = 0 := by
      have : i.1 + 1 = L.length := by omega
      rw [this, Nat.mod_self]
    have hnx : cycNext L i = L[0]'hm := by simp only [cycNext, hmod]
    rw [hnx] at hne hb_nz ⊢
    exact ang_le_wrap_polar ha_nz hb_nz (hsep _ _ hne)
theorem subcycle_le_two_pi {n : ℕ} (p : Fin n → ℝ²) (L : List (Fin n))
    (hsort : L.Pairwise (fun a b => polarAngle (p a) ≤ polarAngle (p b)))
    (hnodup : L.Nodup) (hL2 : 2 ≤ L.length)
    (hnz : ∀ a ∈ L, p a ≠ 0)
    (hsep : ∀ a b, a ≠ b → 2 ≤ ‖p a - p b‖) :
    ∑ i : Fin L.length, ang ‖p (L[i.1])‖ ‖p (cycNext L i)‖ ≤ 2 * Real.pi := by
  calc ∑ i : Fin L.length, ang ‖p (L[i.1])‖ ‖p (cycNext L i)‖
      ≤ ∑ i : Fin L.length, cycGap p L i :=
        Finset.sum_le_sum fun i _ => ang_le_cycGap p L hsort hnodup hL2 hnz hsep i
    _ = 2 * Real.pi := sum_cycGap_eq_two_pi p L (by omega)
noncomputable def sortedList {n : ℕ} (p : Fin n → ℝ²) (S : Finset (Fin n)) : List (Fin n) :=
  S.toList.mergeSort (fun a b => decide (polarAngle (p a) ≤ polarAngle (p b)))
lemma sortedList_perm {n : ℕ} (p : Fin n → ℝ²) (S : Finset (Fin n)) :
    (sortedList p S).Perm S.toList :=
  List.mergeSort_perm _ _
lemma sortedList_nodup {n : ℕ} (p : Fin n → ℝ²) (S : Finset (Fin n)) :
    (sortedList p S).Nodup :=
  (sortedList_perm p S).nodup_iff.mpr S.nodup_toList
lemma sortedList_length {n : ℕ} (p : Fin n → ℝ²) (S : Finset (Fin n)) :
    (sortedList p S).length = S.card := by
  rw [(sortedList_perm p S).length_eq, Finset.length_toList]
lemma sortedList_mem {n : ℕ} (p : Fin n → ℝ²) (S : Finset (Fin n)) {a : Fin n} :
    a ∈ sortedList p S ↔ a ∈ S := by
  rw [(sortedList_perm p S).mem_iff, Finset.mem_toList]
lemma sortedList_pairwise {n : ℕ} (p : Fin n → ℝ²) (S : Finset (Fin n)) :
    (sortedList p S).Pairwise (fun a b => polarAngle (p a) ≤ polarAngle (p b)) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (polarAngle (p a) ≤ polarAngle (p b)))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    S.toList
  exact h.imp (fun hab => of_decide_eq_true hab)
lemma monotone_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0) (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hf y).deriv]
        rw [interior_Ici] at hy
        exact hd y (le_of_lt hy))
  exact le_trans h0 (hmono (Set.mem_Ici.mpr le_rfl) hx hx)
lemma hasDerivAt_pow_div (n : ℕ) (c : ℝ) (y : ℝ) :
    HasDerivAt (fun t => t ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * y ^ n / c) y := by
  have h := (hasDerivAt_pow (n + 1) y).div_const c
  simpa [Nat.add_sub_cancel] using h
lemma cos_le_poly12 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
      - x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  have h0 : ∀ y, 0 ≤ y → 0 ≤ 1 - Real.cos y := fun y _ => by linarith [Real.cos_le_one y]
  have h1 : ∀ y, 0 ≤ y → 0 ≤ y - Real.sin y :=
    monotone_of_deriv_nonneg_Ici (f' := fun y => 1 - Real.cos y)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)) (by norm_num) h0
  have h2 : ∀ y, 0 ≤ y → 0 ≤ Real.cos y - 1 + y ^ 2 / 2 :=
    monotone_of_deriv_nonneg_Ici (f' := fun y => y - Real.sin y) (fun y => by
      have d := ((Real.hasDerivAt_cos y).sub (hasDerivAt_const y (1 : ℝ))).add
        (hasDerivAt_pow_div 1 2 y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h1
  have h3 : ∀ y, 0 ≤ y → 0 ≤ Real.sin y - y + y ^ 3 / 6 :=
    monotone_of_deriv_nonneg_Ici (f' := fun y => Real.cos y - 1 + y ^ 2 / 2) (fun y => by
      have d := ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add
        (hasDerivAt_pow_div 2 6 y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h2
  have h4 : ∀ y, 0 ≤ y → 0 ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y :=
    monotone_of_deriv_nonneg_Ici (f' := fun y => Real.sin y - y + y ^ 3 / 6) (fun y => by
      have d := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
        (hasDerivAt_pow_div 3 24 y)).sub (Real.hasDerivAt_cos y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h3
  have h5 : ∀ y, 0 ≤ y → 0 ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y :=
    monotone_of_deriv_nonneg_Ici (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (fun y => by
      have d := (((hasDerivAt_id y).sub (hasDerivAt_pow_div 2 6 y)).add
        (hasDerivAt_pow_div 4 120 y)).sub (Real.hasDerivAt_sin y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h4
  have h6 : ∀ y, 0 ≤ y → 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) :=
    monotone_of_deriv_nonneg_Ici (f' := fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y) (fun y => by
      have d := (Real.hasDerivAt_cos y).sub
        ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
          (hasDerivAt_pow_div 3 24 y)).sub (hasDerivAt_pow_div 5 720 y))
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h5
  have h7 : ∀ y, 0 ≤ y → 0 ≤ Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) (fun y => by
      have d := (Real.hasDerivAt_sin y).sub
        ((((hasDerivAt_id y).sub (hasDerivAt_pow_div 2 6 y)).add
          (hasDerivAt_pow_div 4 120 y)).sub (hasDerivAt_pow_div 6 5040 y))
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h6
  have h8 : ∀ y, 0 ≤ y →
      0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - Real.cos y :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)) (fun y => by
      have d := (((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
        (hasDerivAt_pow_div 3 24 y)).sub (hasDerivAt_pow_div 5 720 y)).add
          (hasDerivAt_pow_div 7 40320 y)).sub (Real.hasDerivAt_cos y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h7
  have h9 : ∀ y, 0 ≤ y →
      0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) - Real.sin y :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - Real.cos y)
      (fun y => by
      have d := (((((hasDerivAt_id y).sub (hasDerivAt_pow_div 2 6 y)).add
        (hasDerivAt_pow_div 4 120 y)).sub (hasDerivAt_pow_div 6 5040 y)).add
          (hasDerivAt_pow_div 8 362880 y)).sub (Real.hasDerivAt_sin y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h8
  have h10 : ∀ y, 0 ≤ y →
      0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800) :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) - Real.sin y)
      (fun y => by
      have d := (Real.hasDerivAt_cos y).sub
        ((((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
          (hasDerivAt_pow_div 3 24 y)).sub (hasDerivAt_pow_div 5 720 y)).add
            (hasDerivAt_pow_div 7 40320 y)).sub (hasDerivAt_pow_div 9 3628800 y))
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h9
  have h11 : ∀ y, 0 ≤ y →
      0 ≤ Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800) :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800))
      (fun y => by
      have d := (Real.hasDerivAt_sin y).sub
        ((((((hasDerivAt_id y).sub (hasDerivAt_pow_div 2 6 y)).add
          (hasDerivAt_pow_div 4 120 y)).sub (hasDerivAt_pow_div 6 5040 y)).add
            (hasDerivAt_pow_div 8 362880 y)).sub (hasDerivAt_pow_div 10 39916800 y))
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h10
  have h12 : ∀ y, 0 ≤ y →
      0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320
        - y ^ 10 / 3628800 + y ^ 12 / 479001600) - Real.cos y :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800))
      (fun y => by
      have d := (((((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
        (hasDerivAt_pow_div 3 24 y)).sub (hasDerivAt_pow_div 5 720 y)).add
          (hasDerivAt_pow_div 7 40320 y)).sub (hasDerivAt_pow_div 9 3628800 y)).add
            (hasDerivAt_pow_div 11 479001600 y)).sub (Real.hasDerivAt_cos y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h11
  linarith [h12 x hx]
lemma cos_ge_poly14 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800
      + x ^ 12 / 479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  have h12 : ∀ y, 0 ≤ y →
      0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320
        - y ^ 10 / 3628800 + y ^ 12 / 479001600) - Real.cos y :=
    fun y hy => by linarith [cos_le_poly12 hy]
  have h13 : ∀ y, 0 ≤ y →
      0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880
        - y ^ 11 / 39916800 + y ^ 13 / 6227020800) - Real.sin y :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320
        - y ^ 10 / 3628800 + y ^ 12 / 479001600) - Real.cos y)
      (fun y => by
      have d := (((((((hasDerivAt_id y).sub (hasDerivAt_pow_div 2 6 y)).add
        (hasDerivAt_pow_div 4 120 y)).sub (hasDerivAt_pow_div 6 5040 y)).add
          (hasDerivAt_pow_div 8 362880 y)).sub (hasDerivAt_pow_div 10 39916800 y)).add
            (hasDerivAt_pow_div 12 6227020800 y)).sub (Real.hasDerivAt_sin y)
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h12
  have h14 : ∀ y, 0 ≤ y →
      0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320
        - y ^ 10 / 3628800 + y ^ 12 / 479001600 - y ^ 14 / 87178291200) :=
    monotone_of_deriv_nonneg_Ici
      (f' := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880
        - y ^ 11 / 39916800 + y ^ 13 / 6227020800) - Real.sin y)
      (fun y => by
      have d := (Real.hasDerivAt_cos y).sub
        ((((((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow_div 1 2 y)).add
          (hasDerivAt_pow_div 3 24 y)).sub (hasDerivAt_pow_div 5 720 y)).add
            (hasDerivAt_pow_div 7 40320 y)).sub (hasDerivAt_pow_div 9 3628800 y)).add
              (hasDerivAt_pow_div 11 479001600 y)).sub
                (hasDerivAt_pow_div 13 87178291200 y))
      exact d.congr_deriv (by push_cast; ring)) (by norm_num) h13
  linarith [h14 x hx]
lemma arccos_ge_of_poly14 {x θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hp : x ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 + θ ^ 8 / 40320
      - θ ^ 10 / 3628800 + θ ^ 12 / 479001600 - θ ^ 14 / 87178291200) :
    θ ≤ Real.arccos x := by
  have hle : x ≤ Real.cos θ := le_trans hp (cos_ge_poly14 hθ0)
  calc θ = Real.arccos (Real.cos θ) := (Real.arccos_cos hθ0 hθpi).symm
    _ ≤ Real.arccos x := Real.arccos_le_arccos hle
lemma arccos_le_of_poly12 {x θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hp : 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 + θ ^ 8 / 40320
      - θ ^ 10 / 3628800 + θ ^ 12 / 479001600 ≤ x) :
    Real.arccos x ≤ θ := by
  have hle : Real.cos θ ≤ x := le_trans (cos_le_poly12 hθ0) hp
  calc Real.arccos x ≤ Real.arccos (Real.cos θ) := Real.arccos_le_arccos hle
    _ = θ := Real.arccos_cos hθ0 hθpi
inductive R8 (α : Type) where
  | L (v : α)
  | N (c0 c1 c2 c3 c4 c5 c6 c7 : α)
def R8.at {α : Type} : R8 α → Nat → α
  | R8.L v, _ => v
  | R8.N c0 c1 c2 c3 c4 c5 c6 c7, i =>
    match i with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7
abbrev R64 (α : Type) := R8 (R8 α)
def R64.at {α : Type} (t : R64 α) (i : Nat) : α :=
  (R8.at t (Nat.div i 8)).at (Nat.mod i 8)
abbrev R128 (α : Type) := R64 α × R64 α
def R128.at {α : Type} (t : R128 α) (i : Nat) : α :=
  match Nat.ble 64 i with
  | true => t.2.at (Nat.sub i 64)
  | false => t.1.at i
def maxN (a b : Nat) : Nat := match Nat.ble a b with | true => b | false => a
def minN (a b : Nat) : Nat := match Nat.ble a b with | true => a | false => b
abbrev leN (a b : Nat) : Bool := Nat.ble a b
abbrev ltN (a b : Nat) : Bool := Nat.ble (Nat.succ a) b
abbrev eqN (a b : Nat) : Bool := Nat.beq a b
def S9 : Nat := 1000000000
def RHO_HI : Nat := 3521357
def A_OO : Nat := 32995
def SH1 : Nat := 1000000
def Y_SH : Nat := 100000
def L_SH : Nat := 10000000
def cosLoCore (p2_hi p4_lo p6_hi p8_lo p10_hi p12_lo p14_hi : Nat) : Int :=
  (S9 : Int)
    - ((p2_hi + 1) / 2 : Nat)
    + (p4_lo / 24 : Nat)
    - ((p6_hi + 719) / 720 : Nat)
    + (p8_lo / 40320 : Nat)
    - ((p10_hi + 3628799) / 3628800 : Nat)
    + (p12_lo / 479001600 : Nat)
    - ((p14_hi + 87178291199) / 87178291200 : Nat)
def cosLoOfX (X : Nat) : Int :=
  let p2l := Nat.div (Nat.mul X X) S9
  let p2h := Nat.div (Nat.sub (Nat.add (Nat.mul X X) S9) 1) S9
  let p4l := Nat.div (Nat.mul p2l p2l) S9
  let p4h := Nat.div (Nat.sub (Nat.add (Nat.mul p2h p2h) S9) 1) S9
  let p6h := Nat.div (Nat.sub (Nat.add (Nat.mul p4h p2h) S9) 1) S9
  let p8l := Nat.div (Nat.mul p4l p4l) S9
  let p8h := Nat.div (Nat.sub (Nat.add (Nat.mul p4h p4h) S9) 1) S9
  let p10h := Nat.div (Nat.sub (Nat.add (Nat.mul p8h p2h) S9) 1) S9
  let p12l := Nat.div (Nat.mul p8l p4l) S9
  let p12h := Nat.div (Nat.sub (Nat.add (Nat.mul p8h p4h) S9) 1) S9
  let p14h := Nat.div (Nat.sub (Nat.add (Nat.mul p12h p2h) S9) 1) S9
  cosLoCore p2h p4l p6h p8l p10h p12l p14h
def cosLoInt (k : Nat) : Int :=
  cosLoOfX (Nat.div (Nat.add (Nat.mul k 3141592660) 179999) 180000)
lemma nat_div_le_real (a b : Nat) (hb : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b
lemma real_le_nat_ceil (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h : a ≤ (a + b - 1) / b * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h1
    omega
  exact_mod_cast h
noncomputable def uRad : ℝ := Real.pi / 180000
lemma cosLoInt_combine {c q : ℝ} {a b d e f g h : Nat}
    (htay : 1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320 - q ^ 10 / 3628800
      + q ^ 12 / 479001600 - q ^ 14 / 87178291200 ≤ c)
    (t2 : q ^ 2 / 2 ≤ (a : ℝ) / (S9 : ℝ))
    (t4 : (b : ℝ) / (S9 : ℝ) ≤ q ^ 4 / 24)
    (t6 : q ^ 6 / 720 ≤ (d : ℝ) / (S9 : ℝ))
    (t8 : (e : ℝ) / (S9 : ℝ) ≤ q ^ 8 / 40320)
    (t10 : q ^ 10 / 3628800 ≤ (f : ℝ) / (S9 : ℝ))
    (t12 : (g : ℝ) / (S9 : ℝ) ≤ q ^ 12 / 479001600)
    (t14 : q ^ 14 / 87178291200 ≤ (h : ℝ) / (S9 : ℝ)) :
    ((((S9 : Int) - (a : Nat) + (b : Nat) - (d : Nat) + (e : Nat) - (f : Nat) + (g : Nat) - (h : Nat) : Int) : ℝ) / (S9 : ℝ)) ≤ c := by
  have hS9 : (0 : ℝ) < (S9 : ℝ) := by norm_num [S9]
  have hcast :
      ((((S9 : Int) - (a : Nat) + (b : Nat) - (d : Nat) + (e : Nat) - (f : Nat) + (g : Nat) - (h : Nat) : Int) : ℝ) / (S9 : ℝ)) =
      1 - (a : ℝ) / (S9 : ℝ) + (b : ℝ) / (S9 : ℝ) - (d : ℝ) / (S9 : ℝ) + (e : ℝ) / (S9 : ℝ)
        - (f : ℝ) / (S9 : ℝ) + (g : ℝ) / (S9 : ℝ) - (h : ℝ) / (S9 : ℝ) := by
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    field_simp [hS9.ne']
  rw [hcast]; linarith
lemma cosLoInt_body_le {c q : ℝ}
    (X p2_lo p2_hi p4_lo p4_hi p6_hi p8_lo p8_hi p10_hi p12_lo p12_hi p14_hi : Nat)
    (hq_nn : 0 ≤ q) (hqX : q = (X : ℝ) / (S9 : ℝ))
    (hp2l_eq : p2_lo = (X * X) / S9)
    (hp2h_eq : p2_hi = (X * X + S9 - 1) / S9)
    (hp4l_eq : p4_lo = (p2_lo * p2_lo) / S9)
    (hp4h_eq : p4_hi = (p2_hi * p2_hi + S9 - 1) / S9)
    (hp6h_eq : p6_hi = (p4_hi * p2_hi + S9 - 1) / S9)
    (hp8l_eq : p8_lo = (p4_lo * p4_lo) / S9)
    (hp8h_eq : p8_hi = (p4_hi * p4_hi + S9 - 1) / S9)
    (hp10h_eq : p10_hi = (p8_hi * p2_hi + S9 - 1) / S9)
    (hp12l_eq : p12_lo = (p8_lo * p4_lo) / S9)
    (hp12h_eq : p12_hi = (p8_hi * p4_hi + S9 - 1) / S9)
    (hp14h_eq : p14_hi = (p12_hi * p2_hi + S9 - 1) / S9)
    (htay : 1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320 - q ^ 10 / 3628800
      + q ^ 12 / 479001600 - q ^ 14 / 87178291200 ≤ c) :
    (cosLoCore p2_hi p4_lo p6_hi p8_lo p10_hi p12_lo p14_hi : ℝ) / (S9 : ℝ) ≤ c := by
  have hS9_pos : (0 : ℝ) < (S9 : ℝ) := by norm_num [S9]
  have mul_lo : ∀ (a b : Nat) (x y : ℝ), 0 ≤ x → 0 ≤ y →
      (a : ℝ) / (S9 : ℝ) ≤ x → (b : ℝ) / (S9 : ℝ) ≤ y →
      (((a * b) / S9 : Nat) : ℝ) / (S9 : ℝ) ≤ x * y := by
    intro a b x y _ _ ha hb
    have h1 : (((a * b) / S9 : Nat) : ℝ) ≤ ((a * b : Nat) : ℝ) / (S9 : ℝ) :=
      nat_div_le_real (a * b) S9 (by norm_num [S9])
    calc (((a * b) / S9 : Nat) : ℝ) / (S9 : ℝ)
        ≤ (((a * b : Nat) : ℝ) / (S9 : ℝ)) / (S9 : ℝ) :=
          div_le_div_of_nonneg_right h1 hS9_pos.le
      _ = ((a : ℝ) / (S9 : ℝ)) * ((b : ℝ) / (S9 : ℝ)) := by rw [Nat.cast_mul]; ring
      _ ≤ x * y := mul_le_mul ha hb (by positivity) (by linarith [show (0 : ℝ) ≤ (a : ℝ) / (S9 : ℝ) by positivity])
  have mul_hi : ∀ (a b : Nat) (x y : ℝ), 0 ≤ x → 0 ≤ y →
      x ≤ (a : ℝ) / (S9 : ℝ) → y ≤ (b : ℝ) / (S9 : ℝ) →
      x * y ≤ (((a * b + S9 - 1) / S9 : Nat) : ℝ) / (S9 : ℝ) := by
    intro a b x y hx hy ha hb
    have h1 : ((a * b : Nat) : ℝ) / (S9 : ℝ) ≤ (((a * b + S9 - 1) / S9 : Nat) : ℝ) :=
      real_le_nat_ceil (a * b) S9 (by norm_num [S9])
    calc x * y ≤ ((a : ℝ) / (S9 : ℝ)) * ((b : ℝ) / (S9 : ℝ)) :=
          mul_le_mul ha hb hy (le_trans hx ha)
      _ = (((a * b : Nat) : ℝ) / (S9 : ℝ)) / (S9 : ℝ) := by rw [Nat.cast_mul]; ring
      _ ≤ (((a * b + S9 - 1) / S9 : Nat) : ℝ) / (S9 : ℝ) :=
          div_le_div_of_nonneg_right h1 hS9_pos.le
  have hp2_lo : (p2_lo : ℝ) / (S9 : ℝ) ≤ q ^ 2 := by
    rw [hp2l_eq]; simpa [pow_two] using mul_lo X X q q hq_nn hq_nn hqX.ge hqX.ge
  have hp2_hi : q ^ 2 ≤ (p2_hi : ℝ) / (S9 : ℝ) := by
    rw [hp2h_eq]; simpa [pow_two] using mul_hi X X q q hq_nn hq_nn hqX.le hqX.le
  have hp4_lo : (p4_lo : ℝ) / (S9 : ℝ) ≤ q ^ 4 := by
    rw [hp4l_eq]
    have := mul_lo p2_lo p2_lo (q ^ 2) (q ^ 2) (by positivity) (by positivity) hp2_lo hp2_lo
    linarith [show q ^ 2 * q ^ 2 = q ^ 4 by ring]
  have hp4_hi : q ^ 4 ≤ (p4_hi : ℝ) / (S9 : ℝ) := by
    rw [hp4h_eq]
    have := mul_hi p2_hi p2_hi (q ^ 2) (q ^ 2) (by positivity) (by positivity) hp2_hi hp2_hi
    linarith [show q ^ 2 * q ^ 2 = q ^ 4 by ring]
  have hp6_hi : q ^ 6 ≤ (p6_hi : ℝ) / (S9 : ℝ) := by
    rw [hp6h_eq]
    have := mul_hi p4_hi p2_hi (q ^ 4) (q ^ 2) (by positivity) (by positivity) hp4_hi hp2_hi
    linarith [show q ^ 4 * q ^ 2 = q ^ 6 by ring]
  have hp8_lo : (p8_lo : ℝ) / (S9 : ℝ) ≤ q ^ 8 := by
    rw [hp8l_eq]
    have := mul_lo p4_lo p4_lo (q ^ 4) (q ^ 4) (by positivity) (by positivity) hp4_lo hp4_lo
    linarith [show q ^ 4 * q ^ 4 = q ^ 8 by ring]
  have hp8_hi : q ^ 8 ≤ (p8_hi : ℝ) / (S9 : ℝ) := by
    rw [hp8h_eq]
    have := mul_hi p4_hi p4_hi (q ^ 4) (q ^ 4) (by positivity) (by positivity) hp4_hi hp4_hi
    linarith [show q ^ 4 * q ^ 4 = q ^ 8 by ring]
  have hp10_hi : q ^ 10 ≤ (p10_hi : ℝ) / (S9 : ℝ) := by
    rw [hp10h_eq]
    have := mul_hi p8_hi p2_hi (q ^ 8) (q ^ 2) (by positivity) (by positivity) hp8_hi hp2_hi
    linarith [show q ^ 8 * q ^ 2 = q ^ 10 by ring]
  have hp12_lo : (p12_lo : ℝ) / (S9 : ℝ) ≤ q ^ 12 := by
    rw [hp12l_eq]
    have := mul_lo p8_lo p4_lo (q ^ 8) (q ^ 4) (by positivity) (by positivity) hp8_lo hp4_lo
    linarith [show q ^ 8 * q ^ 4 = q ^ 12 by ring]
  have hp12_hi : q ^ 12 ≤ (p12_hi : ℝ) / (S9 : ℝ) := by
    rw [hp12h_eq]
    have := mul_hi p8_hi p4_hi (q ^ 8) (q ^ 4) (by positivity) (by positivity) hp8_hi hp4_hi
    linarith [show q ^ 8 * q ^ 4 = q ^ 12 by ring]
  have hp14_hi : q ^ 14 ≤ (p14_hi : ℝ) / (S9 : ℝ) := by
    rw [hp14h_eq]
    have := mul_hi p12_hi p2_hi (q ^ 12) (q ^ 2) (by positivity) (by positivity) hp12_hi hp2_hi
    linarith [show q ^ 12 * q ^ 2 = q ^ 14 by ring]
  have div_hi_bound : ∀ (n d1 : Nat) (z : ℝ), z ≤ (n : ℝ) / (S9 : ℝ) →
      z / ((d1 + 1 : Nat) : ℝ) ≤ (((n + d1) / (d1 + 1) : Nat) : ℝ) / (S9 : ℝ) := by
    intro n d1 z hz
    have hd : 0 < d1 + 1 := Nat.succ_pos d1
    have hdR : (0 : ℝ) < ((d1 + 1 : Nat) : ℝ) := Nat.cast_pos.mpr hd
    have hceil : (n : ℝ) / ((d1 + 1 : Nat) : ℝ) ≤ (((n + d1) / (d1 + 1) : Nat) : ℝ) := by
      have h := real_le_nat_ceil n (d1 + 1) hd
      simpa [Nat.add_assoc, Nat.add_sub_cancel] using h
    calc z / ((d1 + 1 : Nat) : ℝ)
        ≤ ((n : ℝ) / (S9 : ℝ)) / ((d1 + 1 : Nat) : ℝ) := div_le_div_of_nonneg_right hz hdR.le
      _ = ((n : ℝ) / ((d1 + 1 : Nat) : ℝ)) / (S9 : ℝ) := by ring
      _ ≤ (((n + d1) / (d1 + 1) : Nat) : ℝ) / (S9 : ℝ) :=
        div_le_div_of_nonneg_right hceil hS9_pos.le
  have div_lo_bound : ∀ (n d : Nat) (z : ℝ), 0 < d → (n : ℝ) / (S9 : ℝ) ≤ z →
      ((n / d : Nat) : ℝ) / (S9 : ℝ) ≤ z / (d : ℝ) := by
    intro n d z hd hz
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    calc ((n / d : Nat) : ℝ) / (S9 : ℝ)
        ≤ ((n : ℝ) / (d : ℝ)) / (S9 : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real n d hd) hS9_pos.le
      _ = ((n : ℝ) / (S9 : ℝ)) / (d : ℝ) := by ring
      _ ≤ z / (d : ℝ) := div_le_div_of_nonneg_right hz hdR.le
  have t2 := div_hi_bound p2_hi 1 (q ^ 2) hp2_hi
  have t4 := div_lo_bound p4_lo 24 (q ^ 4) (by norm_num) hp4_lo
  have t6 := div_hi_bound p6_hi 719 (q ^ 6) hp6_hi
  have t8 := div_lo_bound p8_lo 40320 (q ^ 8) (by norm_num) hp8_lo
  have t10 := div_hi_bound p10_hi 3628799 (q ^ 10) hp10_hi
  have t12 := div_lo_bound p12_lo 479001600 (q ^ 12) (by norm_num) hp12_lo
  have t14 := div_hi_bound p14_hi 87178291199 (q ^ 14) hp14_hi
  norm_num only at t2 t4 t6 t8 t10 t12 t14
  exact cosLoInt_combine htay t2 t4 t6 t8 t10 t12 t14
lemma pi_lt_s9 : Real.pi < (3141592660 : ℝ) / (S9 : ℝ) := by
  have h := Real.pi_lt_d20
  have h2 : (3.14159265358979323847 : ℝ) < (3141592660 : ℝ) / (S9 : ℝ) := by norm_num [S9]
  linarith
lemma pi_gt_s9 : (3141592650 : ℝ) / (S9 : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  have h2 : (3141592650 : ℝ) / (S9 : ℝ) < (3.14159265358979323846 : ℝ) := by norm_num [S9]
  linarith
lemma cosLoOfX_le {c : ℝ} (X : Nat)
    (htay : 1 - ((X : ℝ) / (S9 : ℝ)) ^ 2 / 2 + ((X : ℝ) / (S9 : ℝ)) ^ 4 / 24
      - ((X : ℝ) / (S9 : ℝ)) ^ 6 / 720 + ((X : ℝ) / (S9 : ℝ)) ^ 8 / 40320
      - ((X : ℝ) / (S9 : ℝ)) ^ 10 / 3628800 + ((X : ℝ) / (S9 : ℝ)) ^ 12 / 479001600
      - ((X : ℝ) / (S9 : ℝ)) ^ 14 / 87178291200 ≤ c) :
    (cosLoOfX X : ℝ) / (S9 : ℝ) ≤ c := by
  have hS9_pos : (0 : ℝ) < (S9 : ℝ) := by norm_num [S9]
  have hq_nn : 0 ≤ (X : ℝ) / (S9 : ℝ) := div_nonneg (Nat.cast_nonneg X) hS9_pos.le
  unfold cosLoOfX
  dsimp only []
  exact cosLoInt_body_le X _ _ _ _ _ _ _ _ _ _ _ hq_nn rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl htay
lemma cosLoInt_le_cos (k : Nat) (_hk1 : 1 ≤ k) (hk2 : k ≤ 179999) :
    (cosLoInt k : ℝ) / (S9 : ℝ) ≤ Real.cos ((k : ℝ) * uRad) := by
  unfold cosLoInt
  generalize hX_eq : Nat.div (Nat.add (Nat.mul k 3141592660) 179999) 180000 = X
  set q : ℝ := (X : ℝ) / (S9 : ℝ)
  have hS9_pos : (0 : ℝ) < (S9 : ℝ) := by norm_num [S9]
  have hpi_lt : Real.pi < (3141592660 : ℝ) / (S9 : ℝ) := pi_lt_s9
  have hpi_gt : (3141592650 : ℝ) / (S9 : ℝ) < Real.pi := pi_gt_s9
  have hX_ge : (k : ℝ) * uRad ≤ q := by
    have h1 : (k : ℝ) * uRad ≤ ((k * 3141592660 : Nat) : ℝ) / (180000 : ℝ) / (S9 : ℝ) := by
      rw [uRad, Nat.cast_mul]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (k : ℝ) * (Real.pi / 180000) ≤ (k : ℝ) * ((3141592660 : ℝ) / (S9 : ℝ) / 180000) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpi_lt.le (by norm_num)) hk0
      calc (k : ℝ) * (Real.pi / 180000) ≤ _ := this
        _ = (k : ℝ) * 3141592660 / 180000 / (S9 : ℝ) := by ring
    have h2 : ((k * 3141592660 : Nat) : ℝ) / (180000 : ℝ) ≤ (X : ℝ) := by
      have hX_eq' : (k * 3141592660 + 179999) / 180000 = X := hX_eq
      rw [← hX_eq', show k * 3141592660 + 179999 = k * 3141592660 + 180000 - 1 by omega]
      exact real_le_nat_ceil (k * 3141592660) 180000 (by norm_num)
    exact le_trans h1 (div_le_div_of_nonneg_right h2 hS9_pos.le)
  have hq_le_pi : q ≤ Real.pi := by
    have hX_le : X ≤ 3141575208 := by
      rw [← hX_eq]
      apply Nat.div_le_of_le_mul
      have h1 : k * 3141592660 ≤ 179999 * 3141592660 := Nat.mul_le_mul_right _ hk2
      have h2 : 179999 * 3141592660 + 179999 ≤ 180000 * 3141575208 := by decide
      exact Nat.le_trans (Nat.add_le_add_right h1 179999) h2
    have h1 : q ≤ (3141575208 : ℝ) / (S9 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hX_le) hS9_pos.le
    have h2 : (3141575208 : ℝ) / (S9 : ℝ) < (3141592650 : ℝ) / (S9 : ℝ) := by norm_num [S9]
    linarith
  have hq_nn : 0 ≤ q := div_nonneg (Nat.cast_nonneg X) hS9_pos.le
  have hcos_mono : Real.cos q ≤ Real.cos ((k : ℝ) * uRad) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by rw [uRad]; exact mul_nonneg (Nat.cast_nonneg k) (div_nonneg Real.pi_pos.le (by norm_num)),
       le_trans hX_ge hq_le_pi⟩
      ⟨hq_nn, hq_le_pi⟩ hX_ge
  exact cosLoOfX_le X (le_trans (cos_ge_poly14 hq_nn) hcos_mono)
lemma quad_le_max_ends {a b x c d : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (ha : a ^ 2 + c * a + d ≤ 0) (hb : b ^ 2 + c * b + d ≤ 0) :
    x ^ 2 + c * x + d ≤ 0 := by
  by_cases hab : a = b
  · subst hab; have : x = a := le_antisymm hxb hax; subst this; exact ha
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans hax hxb) hab)
    have h1 : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)
    have hid : (b - a) * (x ^ 2 + c * x + d) =
        (b - x) * (a ^ 2 + c * a + d) + (x - a) * (b ^ 2 + c * b + d)
        - (b - a) * ((x - a) * (b - x)) := by ring
    have hrhs : (b - x) * (a ^ 2 + c * a + d) + (x - a) * (b ^ 2 + c * b + d)
        - (b - a) * ((x - a) * (b - x)) ≤ 0 := by
      have t1 : (b - x) * (a ^ 2 + c * a + d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxb) ha
      have t2 : (x - a) * (b ^ 2 + c * b + d) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax) hb
      nlinarith
    nlinarith
lemma quad2_le_corners {l1 u1 l2 u2 r1 r2 c : ℝ}
    (h1l : l1 ≤ r1) (h1u : r1 ≤ u1) (h2l : l2 ≤ r2) (h2u : r2 ≤ u2)
    (hll : l1 ^ 2 + l2 ^ 2 - 4 - 2 * c * l1 * l2 ≤ 0)
    (hlu : l1 ^ 2 + u2 ^ 2 - 4 - 2 * c * l1 * u2 ≤ 0)
    (hul : u1 ^ 2 + l2 ^ 2 - 4 - 2 * c * u1 * l2 ≤ 0)
    (huu : u1 ^ 2 + u2 ^ 2 - 4 - 2 * c * u1 * u2 ≤ 0) :
    r1 ^ 2 + r2 ^ 2 - 4 - 2 * c * r1 * r2 ≤ 0 := by
  have hl : l1 ^ 2 + r2 ^ 2 - 4 - 2 * c * l1 * r2 ≤ 0 := by
    have := quad_le_max_ends h2l h2u (c := -2 * c * l1) (d := l1 ^ 2 - 4)
      (by linarith) (by linarith)
    linarith
  have hu : u1 ^ 2 + r2 ^ 2 - 4 - 2 * c * u1 * r2 ≤ 0 := by
    have := quad_le_max_ends h2l h2u (c := -2 * c * u1) (d := u1 ^ 2 - 4)
      (by linarith) (by linarith)
    linarith
  have := quad_le_max_ends h1l h1u (c := -2 * c * r2) (d := r2 ^ 2 - 4)
    (by linarith) (by linarith)
  linarith
def chkCornerC (a b : Nat) (c : Int) : Bool :=
  let ai : Int := a; let bi : Int := b
  (ai * ai + bi * bi - 4000000000000) * (S9 : Int) <= 2 * ai * bi * c
def chkCell (a0 a1 b0 b1 k : Nat) : Bool :=
  match eqN k 0 with
  | true => true
  | false =>
    match leN 180000 k with
    | true => eqN k 180000 && leN (Nat.add a1 b1) 2000000
    | false =>
      let c := cosLoInt k
      chkCornerC a0 b0 c && chkCornerC a0 b1 c && chkCornerC a1 b0 c && chkCornerC a1 b1 c
def chkH (a k : Nat) : Bool :=
  match eqN k 0 with
  | true => true
  | false =>
    match leN 180000 k with
    | true => eqN k 180000 && leN (Nat.add a RHO_HI) 2000000
    | false => chkCornerC a RHO_HI (cosLoInt k)
def chkLoop (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && chkLoop k f
def chkRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  chkLoop (Nat.sub hi lo) (fun d => f (Nat.add lo d))
lemma leN_true_iff (a b : Nat) : leN a b = true ↔ a ≤ b := by rw [leN, Nat.ble_eq]
lemma ltN_true_iff (a b : Nat) : ltN a b = true ↔ a < b := by rw [ltN, Nat.ble_eq]; exact Iff.rfl
lemma eqN_true_iff (a b : Nat) : eqN a b = true ↔ a = b := by rw [eqN, Nat.beq_eq]
lemma leN_false_iff (a b : Nat) : leN a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, leN_true_iff]; omega
lemma ltN_false_iff (a b : Nat) : ltN a b = false ↔ b ≤ a := by
  rw [Bool.eq_false_iff, ne_eq, ltN_true_iff]; omega
lemma eqN_false_iff (a b : Nat) : eqN a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, eqN_true_iff]
lemma maxN_eq (a b : Nat) : maxN a b = max a b := by
  unfold maxN; cases h : Nat.ble a b
  · have hlt : b < a := (leN_false_iff a b).mp h
    simp [Nat.max_eq_left hlt.le]
  · have hle : a ≤ b := (leN_true_iff a b).mp h
    simp [Nat.max_eq_right hle]
lemma minN_eq (a b : Nat) : minN a b = min a b := by
  unfold minN; cases h : Nat.ble a b
  · have hlt : b < a := (leN_false_iff a b).mp h
    simp [Nat.min_eq_right hlt.le]
  · have hle : a ≤ b := (leN_true_iff a b).mp h
    simp [Nat.min_eq_left hle]
lemma chkLoop_true {n : Nat} {f : Nat → Bool} (h : chkLoop n f = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [chkLoop, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1
lemma chkRange_true {lo hi : Nat} {f : Nat → Bool} (h : chkRange lo hi f = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := by
  intro i hlo hhi
  have h1 := chkLoop_true h (i - lo) (show i - lo < hi - lo by omega)
  have heq : lo + (i - lo) = i := by omega
  simpa [heq] using h1
lemma chkCornerC_quad {a b : Nat} {c : Int} (h : chkCornerC a b c = true) :
    ((a : ℝ) / 1000000) ^ 2 + ((b : ℝ) / 1000000) ^ 2 - 4
      - 2 * ((c : ℝ) / (S9 : ℝ)) * ((a : ℝ) / 1000000) * ((b : ℝ) / 1000000) ≤ 0 := by
  simp only [chkCornerC, decide_eq_true_eq] at h
  have hR : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - 4000000000000) * (S9 : ℝ) ≤
      2 * (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    have hR0 : ((((a : Int) * (a : Int) + (b : Int) * (b : Int) - 4000000000000) * (S9 : Int) : Int) : ℝ)
        ≤ ((2 * (a : Int) * (b : Int) * c : Int) : ℝ) := Int.cast_le.mpr h
    push_cast at hR0
    linarith
  have hS9 : (0 : ℝ) < (S9 : ℝ) := by norm_num [S9]
  have hdiv : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - 4000000000000) ≤
      2 * (a : ℝ) * (b : ℝ) * ((c : ℝ) / (S9 : ℝ)) := by
    rw [show 2 * (a : ℝ) * (b : ℝ) * ((c : ℝ) / (S9 : ℝ)) =
        (2 * (a : ℝ) * (b : ℝ) * (c : ℝ)) / (S9 : ℝ) by ring]
    exact (le_div_iff₀ hS9).mpr hR
  nlinarith
theorem ang_ge_of_chkCell {a0 a1 b0 b1 k : Nat} {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1l : (a0 : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (a1 : ℝ) / 1000000)
    (h2l : (b0 : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (b1 : ℝ) / 1000000)
    (hchk : chkCell a0 a1 b0 b1 k = true) :
    (k : ℝ) * uRad ≤ ang r1 r2 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [ang_nonneg]
  · have hk0b : eqN k 0 = false := (eqN_false_iff k 0).mpr hk0
    by_cases hk180 : 180000 ≤ k
    · have hk180b : leN 180000 k = true := (leN_true_iff 180000 k).mpr hk180
      simp only [chkCell, hk0b, hk180b, Bool.and_eq_true, eqN_true_iff, leN_true_iff] at hchk
      rcases hchk with ⟨rfl, hsum⟩
      have hsumR : r1 + r2 ≤ 2 := by
        have hsum' : a1 + b1 ≤ 2000000 := hsum
        have : (a1 : ℝ) + (b1 : ℝ) ≤ 2000000 := by exact_mod_cast hsum'
        linarith
      have hq : r1 ^ 2 + r2 ^ 2 - 4 ≤ 2 * r1 * r2 * Real.cos Real.pi := by
        rw [Real.cos_pi]; nlinarith
      have hpi : Real.pi ≤ ang r1 r2 := ang_ge_of_quad_le hr1 hr2 Real.pi_pos.le le_rfl hq
      have heq : (180000 : ℝ) * uRad = Real.pi := by rw [uRad]; ring
      simpa [heq] using hpi
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ 179999 := by omega
      have hk180b : leN 180000 k = false := (leN_false_iff 180000 k).mpr (by omega)
      simp only [chkCell, hk0b, hk180b, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
      have hq := quad2_le_corners h1l h1u h2l h2u
        (chkCornerC_quad h00) (chkCornerC_quad h01) (chkCornerC_quad h10) (chkCornerC_quad h11)
      have hcos := cosLoInt_le_cos k hk1 hk2
      have hθ0 : 0 ≤ (k : ℝ) * uRad := by rw [uRad]; positivity [Real.pi_pos]
      have hθpi : (k : ℝ) * uRad ≤ Real.pi := by
        rw [uRad]
        have : (k : ℝ) ≤ 180000 := by exact_mod_cast (show k ≤ 180000 by omega)
        nlinarith [Real.pi_pos]
      apply ang_ge_of_quad_le hr1 hr2 hθ0 hθpi
      have hmul : 2 * r1 * r2 * ((cosLoInt k : ℝ) / (S9 : ℝ)) ≤ 2 * r1 * r2 * Real.cos ((k : ℝ) * uRad) :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      linarith
lemma ang_anti_right {r ρ1 ρ2 : ℝ} (hr : 0 < r) (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2)
    (h12 : ρ1 ≤ ρ2) (hrρ : r ≤ ρ1) :
    ang r ρ2 ≤ ang r ρ1 := by
  apply Real.arccos_le_arccos
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  rw [gCos, gCos, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : r ^ 2 ≤ ρ1 * ρ2 := by nlinarith
  have h2 : 0 ≤ (ρ2 - ρ1) * (ρ1 * ρ2 + 4 - r ^ 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith
lemma ang_mono_left_hi {r1 r2 ρ : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) (hρ : 0 < ρ)
    (h12 : r1 ≤ r2) (hprod : r1 * r2 ≤ ρ ^ 2 - 4) :
    ang r1 ρ ≤ ang r2 ρ := by
  apply Real.arccos_le_arccos
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  rw [gCos, gCos, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (r2 - r1) * (ρ ^ 2 - 4 - r1 * r2) := mul_nonneg (by linarith) (by linarith)
  nlinarith
noncomputable def rhoHiR : ℝ := (RHO_HI : ℝ) / 1000000
noncomputable def aOOR : ℝ := (A_OO : ℝ) * uRad
noncomputable def hFun (r : ℝ) : ℝ := if r ≤ 152 / 100 then 0 else ang r rhoHiR
noncomputable def bFun (r : ℝ) : ℝ := max 0 (2 * hFun r - aOOR)
lemma rho15_lt_rhoHiR : rho15 < rhoHiR := by
  have ⟨_, h⟩ := rho15_bounds
  rw [rhoHiR, RHO_HI]; norm_num at h ⊢; linarith
lemma hFun_nonneg (r : ℝ) : 0 ≤ hFun r := by
  unfold hFun; split_ifs; exact le_rfl; exact ang_nonneg _ _
lemma bFun_nonneg (r : ℝ) : 0 ≤ bFun r := le_max_left _ _
lemma hFun_eq_ang_of_pos {r : ℝ} (hr : 0 < r) : hFun r = ang r rhoHiR := by
  unfold hFun
  split_ifs with hle
  · symm
    have hρ : (0 : ℝ) < rhoHiR := by rw [rhoHiR, RHO_HI]; norm_num
    have hg1 : 1 ≤ gCos r rhoHiR := by
      rw [gCos, one_le_div (by positivity)]
      have : rhoHiR = 3521357 / 1000000 := by rw [rhoHiR, RHO_HI]; norm_num
      nlinarith
    unfold ang
    rw [min_eq_left hg1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), Real.arccos_one]
  · rfl
lemma hFun_mono {r1 r2 : ℝ} (h12 : r1 ≤ r2) (hr2 : r2 ≤ 2386 / 1000) :
    hFun r1 ≤ hFun r2 := by
  by_cases h1 : r1 ≤ 152 / 100
  · simp only [hFun, if_pos h1]; exact hFun_nonneg r2
  · push Not at h1
    have h2 : ¬ r2 ≤ 152 / 100 := by linarith
    simp only [hFun, if_neg (not_le.mpr h1), if_neg h2]
    have hρ : (0 : ℝ) < rhoHiR := by rw [rhoHiR, RHO_HI]; norm_num
    have hprod : r1 * r2 ≤ rhoHiR ^ 2 - 4 := by
      have : rhoHiR = 3521357 / 1000000 := by rw [rhoHiR, RHO_HI]; norm_num
      nlinarith
    exact ang_mono_left_hi (by linarith) (by linarith) hρ h12 hprod
lemma bFun_mono {r1 r2 : ℝ} (h12 : r1 ≤ r2) (hr2 : r2 ≤ 2386 / 1000) :
    bFun r1 ≤ bFun r2 := by
  unfold bFun
  exact max_le_max le_rfl (by linarith [hFun_mono h12 hr2])
lemma hFun_ge_of_chkH {a k : Nat} {r : ℝ}
    (hal : (a : ℝ) / 1000000 ≤ r) (hru : r ≤ 2386 / 1000)
    (hchk : chkH a k = true) :
    (k : ℝ) * uRad ≤ hFun r := by
  by_cases hk0 : k = 0
  · subst hk0; simp [hFun_nonneg]
  · have hk0b : eqN k 0 = false := (eqN_false_iff k 0).mpr hk0
    by_cases hk180 : 180000 ≤ k
    · have hk180b : leN 180000 k = true := (leN_true_iff 180000 k).mpr hk180
      simp only [chkH, hk0b, hk180b, Bool.and_eq_true, eqN_true_iff, leN_true_iff, RHO_HI] at hchk
      have hbad : a + 3521357 ≤ 2000000 := hchk.2
      omega
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ 179999 := by omega
      have hk180b : leN 180000 k = false := (leN_false_iff 180000 k).mpr (by omega)
      simp only [chkH, hk0b, hk180b] at hchk
      have hq := chkCornerC_quad hchk
      have hcos := cosLoInt_le_cos k hk1 hk2
      have ha_pos : 0 < (a : ℝ) / 1000000 := by
        by_contra hle
        have ha0 : (a : ℝ) / 1000000 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
        rw [ha0] at hq
        have : (RHO_HI : ℝ) / 1000000 = 3521357 / 1000000 := by rw [RHO_HI]; norm_num
        nlinarith
      have hρ_pos : 0 < rhoHiR := by rw [rhoHiR, RHO_HI]; norm_num
      have hθ0 : 0 ≤ (k : ℝ) * uRad := by rw [uRad]; positivity [Real.pi_pos]
      have hθpi : (k : ℝ) * uRad ≤ Real.pi := by
        rw [uRad]
        have : (k : ℝ) ≤ 180000 := by exact_mod_cast (show k ≤ 180000 by omega)
        nlinarith [Real.pi_pos]
      have hang : (k : ℝ) * uRad ≤ ang ((a : ℝ) / 1000000) rhoHiR := by
        apply ang_ge_of_quad_le ha_pos hρ_pos hθ0 hθpi
        have hmul : 2 * ((a : ℝ) / 1000000) * rhoHiR * ((cosLoInt k : ℝ) / (S9 : ℝ))
            ≤ 2 * ((a : ℝ) / 1000000) * rhoHiR * Real.cos ((k : ℝ) * uRad) :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
        rw [rhoHiR] at hmul ⊢
        linarith
      rw [← hFun_eq_ang_of_pos ha_pos] at hang
      exact le_trans hang (hFun_mono hal hru)
lemma ang_strict_anti_right {r ρ1 ρ2 : ℝ} (hr : 0 < r) (hρ1 : 0 < ρ1) (hρ2 : 0 < ρ2)
    (h12 : ρ1 < ρ2) (hrρ : r ≤ ρ1) (hg1 : -1 < gCos r ρ1) (hg2 : gCos r ρ2 < 1) :
    ang r ρ2 < ang r ρ1 := by
  have hglt : gCos r ρ1 < gCos r ρ2 := by
    rw [gCos, gCos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : r ^ 2 ≤ ρ1 * ρ2 := by nlinarith
    have h2 : 0 < (ρ2 - ρ1) * (ρ1 * ρ2 + 4 - r ^ 2) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hcl1 : max (-1) (min 1 (gCos r ρ1)) = gCos r ρ1 := by
    rw [min_eq_right (le_trans hglt.le hg2.le), max_eq_right hg1.le]
  have hcl2 : max (-1) (min 1 (gCos r ρ2)) = gCos r ρ2 := by
    rw [min_eq_right hg2.le, max_eq_right (le_trans hg1.le hglt.le)]
  unfold ang
  rw [hcl1, hcl2]
  exact Real.strictAntiOn_arccos ⟨hg1.le, le_trans hglt.le hg2.le⟩
    ⟨le_trans hg1.le hglt.le, hg2.le⟩ hglt
lemma ang_strict_anti_diag {ρ1 ρ2 : ℝ} (h2 : 1 < ρ1) (h12 : ρ1 < ρ2) :
    ang ρ2 ρ2 < ang ρ1 ρ1 := by
  have hρ1 : 0 < ρ1 := by linarith
  have hρ2 : 0 < ρ2 := by linarith
  have hg1 : gCos ρ1 ρ1 = 1 - 2 / ρ1 ^ 2 := by rw [gCos]; field_simp [hρ1.ne']; ring
  have hg2 : gCos ρ2 ρ2 = 1 - 2 / ρ2 ^ 2 := by rw [gCos]; field_simp [hρ2.ne']; ring
  have hlt : gCos ρ1 ρ1 < gCos ρ2 ρ2 := by
    rw [hg1, hg2]
    have : 2 / ρ2 ^ 2 < 2 / ρ1 ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  have hlo1 : -1 < gCos ρ1 ρ1 := by
    rw [hg1]
    have : 2 / ρ1 ^ 2 < 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hhi2 : gCos ρ2 ρ2 < 1 := by
    rw [hg2]; linarith [show (0 : ℝ) < 2 / ρ2 ^ 2 by positivity]
  unfold ang
  rw [min_eq_right (le_trans hlt.le hhi2.le), max_eq_right hlo1.le,
      min_eq_right hhi2.le, max_eq_right (le_trans hlo1.le hlt.le)]
  exact Real.strictAntiOn_arccos ⟨hlo1.le, le_trans hlt.le hhi2.le⟩
    ⟨le_trans hlo1.le hlt.le, hhi2.le⟩ hlt
lemma ang_outer_ge_aOO_exact {r1 r2 : ℝ}
    (h1l : (2386 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ rho15)
    (h2l : (2386 / 1000 : ℝ) ≤ r2) (h2u : r2 ≤ rho15) :
    ang rho15 rho15 ≤ ang r1 r2 := by
  have hρ0 : 0 < rho15 := rho15_pos
  have ⟨hρl, hρu⟩ := rho15_bounds
  have hgρ : gCos rho15 rho15 = 1 - 2 / rho15 ^ 2 := by
    rw [gCos]; field_simp [hρ0.ne']; ring
  have hc_ge : -1 ≤ 1 - 2 / rho15 ^ 2 := by
    have : 2 / rho15 ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hc_le : 1 - 2 / rho15 ^ 2 ≤ 1 := by
    have : 0 ≤ 2 / rho15 ^ 2 := by positivity
    linarith
  have hcos_aOO : Real.cos (ang rho15 rho15) = 1 - 2 / rho15 ^ 2 := by
    unfold ang
    rw [hgρ, min_eq_right hc_le, max_eq_right hc_ge, Real.cos_arccos hc_ge hc_le]
  apply ang_ge_of_quad_le (by linarith) (by linarith) (ang_nonneg _ _) (ang_le_pi _ _)
  rw [hcos_aOO]
  set c : ℝ := 1 - 2 / rho15 ^ 2
  have hq : r1 ^ 2 + r2 ^ 2 - 4 - 2 * c * r1 * r2 ≤ 0 := by
    have h4ρ : 4 / rho15 ^ 2 * (2386 / 1000 : ℝ) ^ 2 ≤ 4 := by
      have : (2386 / 1000 : ℝ) ^ 2 ≤ rho15 ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hll : (2386 / 1000 : ℝ) ^ 2 + (2386 / 1000 : ℝ) ^ 2 - 4
        - 2 * c * (2386 / 1000) * (2386 / 1000) ≤ 0 := by
      have hid : (2386 / 1000 : ℝ) ^ 2 + (2386 / 1000 : ℝ) ^ 2 - 4
          - 2 * (1 - 2 / rho15 ^ 2) * (2386 / 1000) * (2386 / 1000)
          = 4 / rho15 ^ 2 * (2386 / 1000 : ℝ) ^ 2 - 4 := by ring
      simp only [c]; rw [hid]; linarith
    have hlu : (2386 / 1000 : ℝ) ^ 2 + rho15 ^ 2 - 4
        - 2 * c * (2386 / 1000) * rho15 ≤ 0 := by
      have hid : (2386 / 1000 : ℝ) ^ 2 + rho15 ^ 2 - 4 - 2 * (1 - 2 / rho15 ^ 2) * (2386 / 1000) * rho15
          = ((2386 / 1000 : ℝ) - rho15) * ((2386 / 1000 : ℝ) - (rho15 - 4 / rho15)) := by
        field_simp [hρ0.ne']; ring
      simp only [c]; rw [hid]
      have h1 : (2386 / 1000 : ℝ) - rho15 ≤ 0 := by linarith
      have h2 : 0 ≤ (2386 / 1000 : ℝ) - (rho15 - 4 / rho15) := by
        have : 4 / rho15 ≥ rho15 - 2386 / 1000 := by
          rw [ge_iff_le, le_div_iff₀ hρ0]; nlinarith
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    have hul : rho15 ^ 2 + (2386 / 1000 : ℝ) ^ 2 - 4
        - 2 * c * rho15 * (2386 / 1000) ≤ 0 := by linarith
    have huu : rho15 ^ 2 + rho15 ^ 2 - 4 - 2 * c * rho15 * rho15 ≤ 0 := by
      simp only [c]; field_simp [hρ0.ne']; ring_nf; linarith
    exact quad2_le_corners h1l h1u h2l h2u hll hlu hul huu
  linarith
lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = c72 := by
  rw [c72, s5]
  have h := Real.cos_pi_div_five
  have h2 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    have : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [this, Real.cos_two_mul]
  rw [h2, h]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith
lemma sin_pi_div_five : Real.sin (Real.pi / 5) = 1 / rIn := by
  have hsq : Real.sin (Real.pi / 5) ^ 2 = (1 / rIn) ^ 2 := by
    have hc := Real.cos_pi_div_five
    have hs := Real.sin_sq_add_cos_sq (Real.pi / 5)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hr2 : rIn ^ 2 = 2 + 2 / Real.sqrt 5 := rIn_sq
    have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hr0 : rIn ≠ 0 := rIn_pos.ne'
    rw [div_pow, one_pow, hr2]
    have hsin2 : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by nlinarith
    rw [hsin2]
    field_simp
    nlinarith
  have hp1 : 0 ≤ Real.sin (Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hp2 : 0 ≤ 1 / rIn := by have := rIn_pos; positivity
  nlinarith
lemma cos_pi_div_five_eq : Real.cos (Real.pi / 5) = t15 / rIn := by
  have hsq : Real.cos (Real.pi / 5) ^ 2 = (t15 / rIn) ^ 2 := by
    have hs := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [sin_pi_div_five, div_pow, one_pow] at hs
    rw [div_pow]
    have hr0 : rIn ≠ 0 := rIn_pos.ne'
    have hrt := rIn_sq_eq
    field_simp at hs ⊢
    nlinarith
  have hp1 : 0 ≤ Real.cos (Real.pi / 5) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hp2 : 0 ≤ t15 / rIn := div_nonneg t15_pos.le rIn_pos.le
  nlinarith
lemma ang_rIn_rIn : ang rIn rIn = 2 * Real.pi / 5 := by
  have hg : gCos rIn rIn = c72 := by
    rw [gCos]
    have h1 := c72_mul_rIn_sq
    have hr0 : rIn ≠ 0 := rIn_pos.ne'
    field_simp
    nlinarith
  unfold ang
  rw [hg, ← cos_two_pi_div_five]
  rw [min_eq_right (Real.cos_le_one _), max_eq_right (Real.neg_one_le_cos _)]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
lemma two_h_rIn_add_aOO : 2 * ang rIn rho15 + ang rho15 rho15 = 2 * Real.pi / 5 := by
  set θB := Real.arcsin (1 / rho15)
  have hρ0 : 0 < rho15 := rho15_pos
  have ⟨hρl, _⟩ := rho15_bounds
  have hinv_le : 1 / rho15 ≤ 1 := by rw [div_le_one hρ0]; linarith
  have hinv_nn : 0 ≤ 1 / rho15 := by positivity
  have hsinB : Real.sin θB = 1 / rho15 := Real.sin_arcsin (by linarith) hinv_le
  have hcosB : Real.cos θB = (t15 + 2) / rho15 := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (1 / rho15) ^ 2 = ((t15 + 2) / rho15) ^ 2 := by
      have hsq := rho15_sq_eq
      field_simp [hρ0.ne']
      linarith
    rw [h1, Real.sqrt_sq (by have := t15_pos; positivity)]
  have hθB_nn : 0 ≤ θB := Real.arcsin_nonneg.mpr hinv_nn
  have hθB_lt : θB < Real.pi / 5 := by
    have hsin_lt : Real.sin θB < Real.sin (Real.pi / 5) := by
      rw [hsinB, sin_pi_div_five]
      have ⟨_, hr2⟩ := rIn_bounds
      exact div_lt_div_of_pos_left (by norm_num) rIn_pos (by linarith)
    have hθB_le_half : θB ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    by_contra hge
    push Not at hge
    have := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθB_le_half⟩ hge
    linarith
  have haOO : ang rho15 rho15 = 2 * θB := by
    have hg : gCos rho15 rho15 = Real.cos (2 * θB) := by
      rw [Real.cos_two_mul', hsinB, gCos]
      have hs := Real.sin_sq_add_cos_sq θB
      rw [hsinB] at hs
      field_simp [hρ0.ne'] at hs ⊢
      linarith
    unfold ang
    rw [hg, min_eq_right (Real.cos_le_one _), max_eq_right (Real.neg_one_le_cos _)]
    exact Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
  have hhIn : ang rIn rho15 = Real.pi / 5 - θB := by
    have hg : gCos rIn rho15 = Real.cos (Real.pi / 5 - θB) := by
      rw [Real.cos_sub, cos_pi_div_five_eq, sin_pi_div_five, hcosB, hsinB, gCos]
      have h1 := rIn_sq_eq
      have h2 := rho15_sq_eq
      have hr0 : rIn ≠ 0 := rIn_pos.ne'
      field_simp [hr0, hρ0.ne']
      linarith
    unfold ang
    rw [hg, min_eq_right (Real.cos_le_one _), max_eq_right (Real.neg_one_le_cos _)]
    exact Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
  rw [hhIn, haOO]
  ring
lemma arccos_secant_ge {a b x : ℝ} (ha0 : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb1 : b ≤ 1) :
    (Real.arccos x - Real.arccos a) * (b - a) ≥ (Real.arccos b - Real.arccos a) * (x - a) := by
  by_cases h1 : a = x
  · subst h1; simp
  by_cases h2 : x = b
  · subst h2; ring_nf; exact le_rfl
  have hax' : a < x := lt_of_le_of_ne hax h1
  have hxb' : x < b := lt_of_le_of_ne hxb h2
  have hd_diff : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      ∃ c ∈ Set.Ioo u v, deriv Real.arccos c = (Real.arccos v - Real.arccos u) / (v - u) := by
    intro u v hu huv hv
    exact exists_deriv_eq_slope Real.arccos huv
      Real.continuous_arccos.continuousOn
      (fun y hy => (Real.differentiableAt_arccos.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩).differentiableWithinAt)
  obtain ⟨c1, hc1, heq1⟩ := hd_diff ha0 hax' (le_trans hxb hb1)
  obtain ⟨c2, hc2, heq2⟩ := hd_diff (le_trans ha0 hax) hxb' hb1
  have hder_le : deriv Real.arccos c2 ≤ deriv Real.arccos c1 := by
    rw [Real.deriv_arccos]
    have hsq : 1 - c2 ^ 2 ≤ 1 - c1 ^ 2 := by nlinarith [hc1.1, hc1.2, hc2.1, hc2.2]
    have hpos2 : 0 < Real.sqrt (1 - c2 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hc2.1, hc2.2])
    have hrt : Real.sqrt (1 - c2 ^ 2) ≤ Real.sqrt (1 - c1 ^ 2) := Real.sqrt_le_sqrt hsq
    have hinv : 1 / Real.sqrt (1 - c1 ^ 2) ≤ 1 / Real.sqrt (1 - c2 ^ 2) :=
      one_div_le_one_div_of_le hpos2 hrt
    linarith
  rw [heq1, heq2] at hder_le
  have hmul : (Real.arccos b - Real.arccos x) * (x - a) ≤ (Real.arccos x - Real.arccos a) * (b - x) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hxb') (sub_pos.mpr hax')] at hder_le
    exact hder_le
  linarith
lemma arccos_ge_left_secant {a x0 x S_lo : ℝ}
    (ha0 : 0 ≤ a) (hax : a ≤ x) (hxx0 : x ≤ x0) (hx01 : x0 ≤ 1)
    (hS : S_lo * (x0 - a) ≤ Real.arccos a - Real.arccos x0) :
    Real.arccos x0 + S_lo * (x0 - x) ≤ Real.arccos x := by
  by_cases hax0 : a = x0
  · subst hax0
    have : x = a := le_antisymm hxx0 hax
    subst this; simp
  have hpos : 0 < x0 - a := sub_pos.mpr (lt_of_le_of_ne (le_trans hax hxx0) hax0)
  have hsec := arccos_secant_ge ha0 hax hxx0 hx01
  have h1 : (Real.arccos x - Real.arccos x0) * (x0 - a) ≥ (Real.arccos a - Real.arccos x0) * (x0 - x) := by
    linarith
  have h2 : (Real.arccos a - Real.arccos x0) * (x0 - x) ≥ S_lo * (x0 - a) * (x0 - x) :=
    mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hxx0)
  nlinarith
lemma arccos_ge_right_secant {x0 b x S_hi : ℝ}
    (hx00 : 0 ≤ x0) (hx0x : x0 ≤ x) (hxb : x ≤ b) (hb1 : b ≤ 1)
    (hS : Real.arccos x0 - Real.arccos b ≤ S_hi * (b - x0)) :
    Real.arccos x0 - S_hi * (x - x0) ≤ Real.arccos x := by
  by_cases hx0b : x0 = b
  · subst hx0b
    have : x = x0 := le_antisymm hxb hx0x
    subst this; simp
  have hpos : 0 < b - x0 := sub_pos.mpr (lt_of_le_of_ne (le_trans hx0x hxb) hx0b)
  have hsec := arccos_secant_ge hx00 hx0x hxb hb1
  have h1 : (Real.arccos x0 - Real.arccos b) * (x - x0) ≤ S_hi * (b - x0) * (x - x0) :=
    mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hx0x)
  nlinarith
lemma odd5_cycle_bound (u : Fin 5 → ℝ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (f : Fin 5 → ℝ)
    (hf : ∀ j : Fin 5,
      let u1 := u j
      let u2 := u (j + 1)
      f j ≥ C * |u1 + u2| - (if u1 * u2 < 0 then D * min |u1| |u2| else 0)) :
    ∑ j : Fin 5, f j ≥ (2 * C - 4 * D) * (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j => |u j|)) := by
  set M := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j => |u j|)
  have hM_ge : ∀ j : Fin 5, |u j| ≤ M := fun j =>
    Finset.le_sup' (fun k => |u k|) (Finset.mem_univ j)
  have halt : ∀ k : Fin 5, 2 * |u k| ≤ ∑ j : Fin 5, |u j + u (j + 1)| := by
    intro k
    have hid : 2 * u k = (u k + u (k + 1)) - (u (k + 1) + u (k + 2))
        + (u (k + 2) + u (k + 3)) - (u (k + 3) + u (k + 4)) + (u (k + 4) + u (k + 5)) := by
      have hk5 : k + 5 = k := by fin_cases k <;> decide
      rw [hk5]; ring
    have htri : |2 * u k| ≤ |u k + u (k + 1)| + |u (k + 1) + u (k + 2)|
        + |u (k + 2) + u (k + 3)| + |u (k + 3) + u (k + 4)| + |u (k + 4) + u (k + 5)| := by
      rw [hid]
      have t1 := abs_add_le ((u k + u (k + 1)) - (u (k + 1) + u (k + 2))
        + (u (k + 2) + u (k + 3)) - (u (k + 3) + u (k + 4))) (u (k + 4) + u (k + 5))
      have t2 := abs_sub ((u k + u (k + 1)) - (u (k + 1) + u (k + 2))
        + (u (k + 2) + u (k + 3))) (u (k + 3) + u (k + 4))
      have t3 := abs_add_le ((u k + u (k + 1)) - (u (k + 1) + u (k + 2))) (u (k + 2) + u (k + 3))
      have t4 := abs_sub (u k + u (k + 1)) (u (k + 1) + u (k + 2))
      linarith
    have hsum_eq : ∑ j : Fin 5, |u j + u (j + 1)| =
        |u k + u (k + 1)| + |u (k + 1) + u (k + 2)|
        + |u (k + 2) + u (k + 3)| + |u (k + 3) + u (k + 4)| + |u (k + 4) + u (k + 5)| := by
      fin_cases k <;> simp [Fin.sum_univ_five] <;> ring
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith
  have h2M : 2 * M ≤ ∑ j : Fin 5, |u j + u (j + 1)| := by
    have hsup : M ≤ (∑ j : Fin 5, |u j + u (j + 1)|) / 2 := by
      apply Finset.sup'_le
      intro k _
      linarith [halt k]
    linarith
  have h_not_all_neg : ∃ j0 : Fin 5, ¬ (u j0 * u (j0 + 1) < 0) := by
    by_contra hall
    push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3; have h4 := hall 4
    simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
    have hp12 : 0 < (u 0 * u 1) * (u 1 * u 2) := mul_pos_of_neg_of_neg h0 h1
    have hp34 : 0 < (u 2 * u 3) * (u 3 * u 4) := mul_pos_of_neg_of_neg h2 h3
    have hprod : ((u 0 * u 1) * (u 1 * u 2)) * ((u 2 * u 3) * (u 3 * u 4)) * (u 4 * u 0) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hp12 hp34) h4
    have hsq : ((u 0 * u 1) * (u 1 * u 2)) * ((u 2 * u 3) * (u 3 * u 4)) * (u 4 * u 0) =
        (u 0 * u 1 * u 2 * u 3 * u 4) ^ 2 := by ring
    nlinarith [sq_nonneg (u 0 * u 1 * u 2 * u 3 * u 4)]
  obtain ⟨j0, hj0⟩ := h_not_all_neg
  have hpen : ∑ j : Fin 5, (if u j * u (j + 1) < 0 then D * min |u j| |u (j + 1)| else 0) ≤ 4 * D * M := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin 5 => if u j * u (j + 1) < 0 then D * min |u j| |u (j + 1)| else 0)
      (Finset.mem_univ j0)
    rw [← hsplit, if_neg hj0, zero_add]
    have hle : ∑ j ∈ Finset.univ.erase j0,
        (if u j * u (j + 1) < 0 then D * min |u j| |u (j + 1)| else 0)
        ≤ ∑ _j ∈ Finset.univ.erase j0, (D * M) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · exact mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (hM_ge j)) hD
      · exact mul_nonneg hD (le_trans (abs_nonneg (u 0)) (hM_ge 0))
    have hcard : (Finset.univ.erase j0).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    calc _ ≤ ∑ _j ∈ Finset.univ.erase j0, (D * M) := hle
      _ = ((Finset.univ.erase j0).card : ℝ) * (D * M) := by simp
      _ = 4 * D * M := by rw [hcard]; push_cast; ring
  have hsum : ∑ j : Fin 5, f j ≥
      C * (∑ j : Fin 5, |u j + u (j + 1)|)
      - ∑ j : Fin 5, (if u j * u (j + 1) < 0 then D * min |u j| |u (j + 1)| else 0) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    exact h1
  nlinarith
section
open R8
def z8 : R8 Nat := L 0
def z64 : R64 Nat := L z8
def z4 : Nat × Nat × Nat × Nat := (0,0,0,0)
def z48 : R8 (Nat × Nat × Nat × Nat) := L z4
def z464 : R64 (Nat × Nat × Nat × Nat) := L z48
def g1T : R64 Nat := N (N 200000 250000 300000 350000 380000 410000 440000 470000) (N 485000 500000 530000 560000 600000 640000 680000 700000) (N 720000 760000 800000 860000 920000 950000 1050000 1150000) (N 1250000 1350000 1450000 1540000 1600000 1645000 1670000 1695000) (N 1720000 1745000 1770000 1795000 1820000 1845000 1870000 1895000) (N 1920000 1945000 1970000 1995000 2020000 2050000 2080000 2110000) (N 2140000 2170000 2200000 2225000 2270000 2330000 2386000 0) z8
def h1T : R64 Nat := N z8 z8 z8 (N 0 0 0 6707 13435 16538 17950 19206) (N 20337 21365 22305 23170 23969 24710 25399 26041) (N 26641 27202 27728 28221 28684 29203 29684 30132) (N 30547 30934 31292 31572 32032 32570 0 0) z8
def b1T : R64 Nat := N z8 z8 z8 (N 0 0 0 0 0 81 2905 5417) (N 7679 9735 11615 13345 14943 16425 17803 19087) (N 20287 21409 22461 23447 24373 25411 26373 27269) (N 28099 28873 29589 30149 31069 32145 0 0) z8
def ang1T : R64 (R64 Nat) := N (N (N (L 180000) (L 180000) (L 180000) (L 180000) (N 180000 155388 142862 133387 125330 118114 111448 105162) (N 99139 93294 87556 81430 72798 63871 54334 43628) (N 30368 0 0 0 0 0 0 0) z8) (N (N 0 180000 180000 180000 180000 180000 180000 180000) (L 180000) (L 180000) (N 180000 180000 180000 180000 180000 180000 180000 157233) (N 145704 137031 129701 123178 117198 111603 106292 101191) (N 96246 91410 86646 81866 75016 68041 60805 53123) (N 44686 34869 24401 0 0 0 0 0) z8) (N (N 0 0 180000 180000 180000 180000 180000 180000) (L 180000) (L 180000) (N 180000 180000 180000 180000 180000 158626 147842 139762) (N 132962 126939 121444 116331 111506 106903 102472 98174) (N 93978 89858 85789 81749 76242 70509 64646 58567) (N 52150 45207 38785 24139 0 0 0 0) z8) (N (N 0 0 0 180000 180000 180000 180000 180000) (L 180000) (L 180000) (N 180000 180000 180000 180000 156854 147187 139707 133342) (N 127676 122496 117673 113123 108786 104619 100585 96658) (N 92814 89031 85292 81579 76910 72042 67105 62050) (N 56815 51317 46448 36616 17974 0 0 0) z8) (N (N 0 0 0 0 180000 180000 180000 180000) (L 180000) (L 180000) (N 180000 180000 180000 165797 146580 139609 133621 128267) (N 123361 118790 114478 110370 106428 102619 98917 95302) (N 91756 88261 84804 81371 77134 72673 68162 63566) (N 58841 53931 49642 41238 27318 0 0 0) z8) (N (N 0 0 0 0 0 180000 180000 180000) (L 180000) (L 180000) (N 180000 180000 180000 152279 139476 133817 128737 124073) (N 119723 115619 111712 107965 104349 100840 97420 94072) (N 90782 87537 84324 81133 77263 73146 68994 64780) (N 60471 56026 52181 44791 33294 17968 0 0) z8) (N (N 0 0 0 0 0 0 180000 180000) (L 180000) (L 180000) (N 180000 180000 166482 144151 133944 129107 124658 120504) (N 116584 112854 109278 105830 102489 99238 96060 92944) (N 89876 86848 83849 80869 77307 73495 69650 65758) (N 61796 57731 54240 47618 37691 26036 0 0) z8) (N (N 0 0 0 0 0 0 0 180000) (L 180000) (L 180000) (N 180000 180000 158849 140920 131569 127044 122845 118902) (N 115164 111594 108162 104847 101629 98492 95423 92411) (N 89445 86516 83613 80730 77283 73744 70164 66550) (N 62881 59135 55934 49922 41126 31423 0 0) z8)) (N (N z8 (L 180000) (L 180000) (N 180000 180000 153516 138051 129392 125135 121157 117402) (N 113828 110404 107105 103912 100808 97778 94812 91898) (N 89027 86190 83379 80586 77247 73837 70377 66887) (N 63350 59744 56670 50918 42582 33578 0 0) z8) (N z8 (N 0 180000 180000 180000 180000 180000 180000 180000) (L 180000) (N 180000 180000 145636 133112 125520 121700 118093 114660) (N 111372 108206 105144 102169 99271 96436 93655 90920) (N 88223 85556 82912 80285 77146 73911 70564 67190) (N 63775 60300 57343 51828 43899 35478 0 0) z8) (N z8 (N 0 0 180000 180000 180000 180000 180000 180000) (L 180000) (N 180000 167240 139666 128944 122148 118675 115369 112204) (N 109157 106212 103355 100572 97854 95191 92575 89999) (N 87457 84942 82448 79970 77009 74011 70868 67707) (N 64512 61271 58522 53424 46188 38697 0 0) z8) (N z8 (N 0 0 0 180000 180000 180000 180000 180000) (L 180000) (N 180000 152082 133342 124228 118238 115131 112152 109282) (N 106507 103812 101188 98626 96118 93656 91234 88846) (N 86486 84151 81834 79532 76781 74037 71094 68120) (N 65120 62083 59514 54773 48108 41333 0 0) z8) (N z8 (N 0 0 0 0 180000 180000 180000 180000) (L 180000) (N 180000 143289 128192 120206 114835 112021 109308 106682) (N 104132 101650 99226 96853 94526 92238 89985 87761) (N 85562 83384 81223 79075 76510 73952 71292 68537) (N 65764 62964 60602 56261 50222 44190 0 0) z8) (N z8 (N 0 0 0 0 0 180000 180000 180000) (L 180000) (N 159091 136697 123829 116696 111820 109247 106755 104335) (N 101979 99678 97427 95220 93051 90916 88812 86733) (N 84676 82638 80615 78604 76202 73808 71394 68830) (N 66253 63656 61470 57469 51942 46492 0 0) z8) (N z8 (N 0 0 0 0 0 0 180000 180000) (L 180000) (N 153234 133895 121871 115094 110432 107964 105570 103242) (N 100972 98753 96580 94447 92351 90286 88249 86237) (N 84245 82271 80311 78363 76037 73718 71402 69020) (N 66616 64195 62162 58451 53355 48376 0 0) z8) (N z8 (N 0 0 0 0 0 0 0 180000) (L 180000) (N 148588 131337 120035 113578 109111 106741 104438 102195) (N 100005 97863 95763 93701 91673 89674 87701 85751) (N 83821 81908 80008 78120 75865 73617 71372 69083) (N 66756 64416 62452 58871 53966 49192 0 0) z8)) (N (N z8 z8 (N 180000 180000 180000 180000 180000 180000 180000 168207) (N 141231 126788 116673 110769 106648 104451 102311 100222) (N 98179 96177 94211 92278 90375 88498 86643 84809) (N 82993 81192 79403 77625 75501 73385 71273 69126) (N 66873 64609 62709 59250 54522 49937 0 0) z8) (N z8 z8 (N 0 180000 180000 180000 180000 180000 180000 153994) (N 135382 122821 113649 108209 104387 102341 100344 98391) (N 96477 94599 92753 90936 89145 87377 85630 83900) (N 82187 80487 78799 77120 75116 73119 71125 69133) (N 67043 64917 63136 59898 55489 51238 0 0) z8) (N z8 z8 (N 0 0 180000 180000 180000 180000 168442 142159) (N 128261 117663 109605 104744 101299 99447 97635 95859) (N 94114 92400 90712 89048 87405 85783 84178 82588) (N 81012 79448 77894 76348 74503 72664 70830 68998) (N 67138 65136 63461 60419 56291 52329 0 0) z8) (N z8 z8 (N 0 0 0 180000 180000 180000 149923 133771) (N 122402 113201 106020 101632 98503 96816 95161 93536) (N 91937 90364 88812 87282 85769 84273 82793 81325) (N 79870 78425 76989 75560 73854 72155 70460 68767) (N 67074 65326 63790 61006 57241 53647 0 0) z8) (N z8 z8 (N 0 0 0 0 180000 180000 144326 130264) (N 119806 111171 104364 100183 97195 95581 93996 92439) (N 90906 89396 87907 86437 84983 83545 82121 80710) (N 79309 77918 76536 75161 73519 71883 70251 68622) (N 66993 65363 63963 61401 57945 54660 0 0) z8) (N z8 z8 (N 0 0 0 0 0 144494 130705 120568) (N 112283 105134 99358 95764 93177 91774 90393 89033) (N 87692 86368 85061 83767 82488 81220 79963 78716) (N 77478 76248 75025 73808 72353 70905 69460 68019) (N 66578 65136 63934 61539 58221 55073 0 0) z8) (N z8 z8 (N 0 0 0 0 0 0 120816 112819) (N 105983 99928 94954 91829 89568 88338 87125 85928) (N 84745 83577 82420 81276 80141 79017 77901 76793) (N 75692 74597 73508 72424 71129 69838 68551 67266) (N 65982 64699 63628 61697 58845 56088 0 0) z8) (N z8 z8 (N 0 0 0 0 0 0 0 106260) (N 100499 95302 90980 88245 86256 85171 84100 83042) (N 81994 80958 79931 78913 77904 76902 75907 74918) (N 73935 72957 71984 71014 69855 68700 67547 66397) (N 65248 64098 63140 61413 59099 56667 0 0) z8)) (N (N z8 z8 z8 (N 95589 91097 87324 84920 83165 82206 81258 80319) (N 79389 78467 77553 76646 75746 74851 73962 73078) (N 72198 71322 70449 69579 68539 67502 66467 65434) (N 64402 63369 62508 60957 58879 56922 0 0) z8) (N z8 z8 z8 (N 0 87205 83906 81791 80242 79393 78553 77719) (N 76893 76073 75259 74450 73646 72846 72051 71259) (N 70471 69685 68902 68121 67187 66254 65323 64394) (N 63464 62534 61759 60362 58491 56733 0 0) z8) (N z8 z8 z8 (N 0 0 80985 79103 77719 76960 76207 75459) (N 74717 73979 73246 72517 71792 71069 70350 69634) (N 68920 68208 67498 66789 65940 65093 64246 63400) (N 62554 61707 61001 59728 58022 56420 0 0) z8) (N z8 z8 z8 (N 0 0 0 77364 76083 75379 74680 73986) (N 73295 72609 71926 71246 70569 69895 69223 68553) (N 67886 67219 66554 65890 65095 64300 63505 62711) (N 61916 61121 60457 59260 57656 56149 0 0) z8) (N z8 z8 z8 (N 0 0 0 0 74876 74211 73551 72894) (N 72241 71591 70944 70300 69658 69018 68380 67744) (N 67109 66475 65843 65211 64453 63696 62939 62181) (N 61423 60664 60031 58888 57356 55917 0 0) z8) (N z8 z8 z8 (N 0 0 0 0 0 73568 72928 72292) (N 71659 71029 70402 69776 69153 68532 67912 67294) (N 66677 66061 65446 64831 64094 63357 62620 61882) (N 61144 60405 59788 58674 57181 55778 0 0) z8) (N z8 z8 z8 (N 0 0 0 0 0 0 72309 71693) (N 71080 70469 69861 69254 68650 68046 67445 66844) (N 66245 65646 65048 64450 63733 63015 62298 61580) (N 60861 60141 59540 58455 57000 55632 0 0) z8) (N z8 z8 z8 (N 0 0 0 0 0 0 0 71097) (N 70503 69911 69321 68733 68147 67561 66977 66394) (N 65812 65230 64648 64067 63369 62672 61974 61275) (N 60575 59874 59288 58231 56813 55479 0 0) z8)) (N (N z8 z8 z8 z8 (N 69928 69355 68783 68213 67645 67077 66510 65944) (N 65378 64813 64248 63683 63004 62326 61647 60966) (N 60285 59602 59032 58002 56620 55320 0 0) z8) (N z8 z8 z8 z8 (N 0 68800 68247 67694 67143 66592 66042 65493) (N 64944 64395 63846 63297 62637 61978 61317 60655) (N 59992 59327 58772 57768 56422 55155 0 0) z8) (N z8 z8 z8 z8 (N 0 0 67711 67176 66642 66108 65575 65042) (N 64509 63976 63443 62909 62269 61627 60984 60341) (N 59695 59048 58507 57530 56219 54984 0 0) z8) (N z8 z8 z8 z8 (N 0 0 0 66658 66141 65624 65107 64590) (N 64073 63556 63038 62520 61898 61274 60649 60023) (N 59395 58766 58239 57288 56010 54807 0 0) z8) (N z8 z8 z8 z8 (N 0 0 0 0 65640 65139 64639 64138) (N 63636 63134 62632 62129 61525 60919 60312 59703) (N 59092 58480 57968 57041 55797 54625 0 0) z8) (N z8 z8 z8 z8 (N 0 0 0 0 0 64655 64170 63684) (N 63199 62712 62225 61737 61150 60562 59972 59380) (N 58786 58190 57692 56791 55579 54437 0 0) z8) (N z8 z8 z8 z8 (N 0 0 0 0 0 0 63700 63231) (N 62760 62288 61816 61343 60773 60202 59629 59054) (N 58477 57898 57413 56536 55356 54244 0 0) z8) (N z8 z8 z8 z8 (N 0 0 0 0 0 0 0 62776) (N 62320 61864 61406 60947 60395 59840 59284 58726) (N 58165 57602 57130 56277 55129 54046 0 0) z8)) (N (N z8 z8 z8 z8 z8 (N 61879 61437 60994 60549 60014 59476 58936 58394) (N 57850 57302 56844 56014 54898 53843 0 0) z8) (N z8 z8 z8 z8 z8 (N 0 61010 60580 60150 59631 59110 58586 58060) (N 57531 57000 56555 55748 54662 53635 0 0) z8) (N z8 z8 z8 z8 z8 (N 0 0 60165 59749 59246 58741 58234 57723) (N 57210 56694 56262 55478 54421 53423 0 0) z8) (N z8 z8 z8 z8 z8 (N 0 0 0 59346 58859 58370 57879 57384) (N 56886 56385 55965 55204 54177 53206 0 0) z8) (N z8 z8 z8 z8 z8 (N 0 0 0 0 58392 57922 57449 56973) (N 56493 56010 55605 54871 53879 52939 0 0) z8) (N z8 z8 z8 z8 z8 (N 0 0 0 0 0 57471 57016 56558) (N 56096 55631 55241 54532 53574 52667 0 0) z8) (N z8 z8 z8 z8 z8 (N 0 0 0 0 0 0 56579 56139) (N 55695 55248 54872 54189 53265 52388 0 0) z8) (N z8 z8 z8 z8 z8 (N 0 0 0 0 0 0 0 55717) (N 55290 54860 54498 53840 52949 52103 0 0) z8)) (N (N z8 z8 z8 z8 z8 z8 (N 54881 54467 54120 53487 52629 51813 0 0) z8) (N z8 z8 z8 z8 z8 z8 (N 0 54071 53737 53129 52303 51516 0 0) z8) (N z8 z8 z8 z8 z8 z8 (N 0 0 53415 52827 52027 51265 0 0) z8) (N z8 z8 z8 z8 z8 z8 (N 0 0 0 52275 51522 50803 0 0) z8) (N z8 z8 z8 z8 z8 z8 (N 0 0 0 0 50831 50168 0 0) z8) (N z8 z8 z8 z8 z8 z8 (N 0 0 0 0 0 49557 0 0) z8) z64 z64) (L z64)
def g2T : R64 Nat := N (N 950000 1050000 1150000 1250000 1350000 1400000 1450000 1490000) (N 1520000 1533000 1546000 1565000 1585000 1605000 1620000 1633000) (N 1645000 1665000 1685000 1705000 1725000 1748000 1764000 1780000) (N 1800000 1830000 1860000 1890000 1925000 1965000 2010000 2060000) (N 2115000 2170000 2198000 2225000 0 0 0 0) z8 z8 z8
def gf2T : R128 Nat := (N (N 950000 983333 1016666 1050000 1083333 1116666 1150000 1183333) (N 1216666 1250000 1283333 1316666 1350000 1366666 1383333 1400000) (N 1416666 1433333 1450000 1463333 1476666 1490000 1500000 1510000) (N 1520000 1524333 1528666 1533000 1537333 1541666 1546000 1552333) (N 1558666 1565000 1571666 1578333 1585000 1591666 1598333 1605000) (N 1610000 1615000 1620000 1624333 1628666 1633000 1637000 1641000) (N 1645000 1651666 1658333 1665000 1671666 1678333 1685000 1691666) (N 1698333 1705000 1711666 1718333 1725000 1732666 1740333 1748000), N (N 1753333 1758666 1764000 1769333 1774666 1780000 1786666 1793333) (N 1800000 1810000 1820000 1830000 1840000 1850000 1860000 1870000) (N 1880000 1890000 1901666 1913333 1925000 1938333 1951666 1965000) (N 1980000 1995000 2010000 2026666 2043333 2060000 2078333 2096666) (N 2115000 2133333 2151666 2170000 2179333 2188666 2198000 2207000) (N 2216000 2225000 0 0 0 0 0 0) z8 z8)
def hf2T : R128 Nat := (N z8 z8 z8 (N 0 2697 4219 5315 6215 6995 7691 8600) (N 9414 10155 10872 11538 12161 12747 13301 13827) (N 14205 14570 14923 15220 15510 15792 16046 16295) (N 16538 16932 17312 17681 18038 18384 18720 19046) (N 19363 19672 19972 20265 20550 20869 21180 21482), N (N 21687 21889 22086 22281 22472 22659 22889 23114) (N 23335 23657 23969 24272 24566 24852 25129 25399) (N 25661 25916 26205 26485 26756 27056 27346 27626) (N 27929 28221 28502 28803 29091 29367 29659 29937) (N 30203 30458 30701 30934 31048 31160 31269 31372) (N 31473 31572 0 0 0 0 0 0) z8 z8)
def h2T : R64 Nat := N z8 (N 0 5315 7691 10155 12161 13827 14923 15792) (N 16538 17681 18720 19672 20550 21482 22086 22659) (N 23335 24272 25129 25916 26756 27626 28502 29367) (N 30203 30934 31269 31572 0 0 0 0) z8 z8 z8
def b2T : R64 Nat := N z8 z8 (N 81 2367 4445 6349 8105 9969 11177 12323) (N 13675 15549 17263 18837 20517 22257 24009 25739) (N 27411 28873 29543 30149 0 0 0 0) z8 z8 z8
def ang2T : R64 (R64 Nat) := N (N (N (N 144494 130705 120568 112283 108595 105134 102503 100598) (N 99790 98991 97839 96646 95473 94604 93859 93177) (N 92053 90943 89847 88764 87533 86685 85844 84801) (N 83254 81726 80214 78468 76494 74294 71870 69220) (N 66578 65232 63934 0 0 0 0 0) z8 z8 z8) (N (N 0 120816 112819 105983 102875 99928 97670 96027) (N 95328 94635 93636 92598 91575 90816 90164 89568) (N 88582 87608 86644 85690 84604 83856 83113 82191) (N 80821 79465 78123 76572 74816 72857 70698 68336) (N 65982 64784 63628 0 0 0 0 0) z8 z8 z8) (N (N 0 0 106260 100499 97841 95302 93345 91916) (N 91306 90702 89828 88919 88021 87354 86781 86256) (N 85387 84527 83675 82831 81869 81206 80546 79727) (N 78509 77302 76105 74721 73153 71402 69469 67355) (N 65248 64175 63140 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 95589 93298 91097 89393 88144) (N 87610 87080 86312 85513 84723 84135 83629 83165) (N 82397 81636 80881 80132 79278 78688 78101 77371) (N 76285 75208 74139 72901 71496 69927 68193 66295) (N 64402 63438 62508 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 91169 89117 87525 86357) (N 85857 85360 84641 83891 83149 82597 82122 81685) (N 80963 80247 79536 78830 78025 77468 76914 76225) (N 75200 74182 73171 71999 70669 69183 67539 65739) (N 63943 63029 62147 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 0 87205 85718 84625) (N 84156 83691 83017 82314 81617 81099 80652 80242) (N 79562 78888 78219 77554 76794 76269 75747 75096) (N 74128 73166 72210 71101 69842 68433 66876 65168) (N 63464 62596 61759 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 0 0 84310 83274) (N 82830 82388 81748 81080 80418 79925 79500 79109) (N 78463 77821 77183 76549 75825 75324 74825 74204) (N 73279 72359 71445 70385 69179 67830 66338 64701) (N 63067 62235 61431 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 0 0 0 82279) (N 81852 81428 80812 80169 79532 79058 78648 78272) (N 77649 77030 76415 75804 75105 74621 74140 73540) (N 72646 71758 70874 69848 68682 67376 65931 64345) (N 62761 61955 61176 0 0 0 0 0) z8 z8 z8)) (N (N z8 (N 81432 81015 80410 79779 79152 78685 78282 77912) (N 77299 76690 76085 75483 74795 74319 73844 73254) (N 72373 71498 70627 69616 68466 67179 65753 64190) (N 62627 61831 61063 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 80606 80011 79390 78773 78314 77918 77554) (N 76951 76351 75756 75163 74486 74017 73550 72968) (N 72101 71238 70380 69384 68250 66981 65575 64033) (N 62491 61706 60948 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 79431 78825 78224 77775 77389 77034) (N 76445 75859 75277 74698 74036 73578 73121 72552) (N 71704 70860 70020 69044 67935 66691 65314 63802) (N 62291 61521 60778 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 78235 77649 77212 76836 76489) (N 75915 75344 74776 74211 73565 73117 72671 72116) (N 71287 70462 69641 68687 67602 66386 65038 63558) (N 62078 61324 60596 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 77078 76653 76286 75948) (N 75388 74831 74277 73726 73095 72659 72223 71681) (N 70871 70065 69263 68331 67269 66079 64760 63311) (N 61862 61124 60411 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 0 76236 75876 75544) (N 74995 74449 73905 73364 72745 72316 71888 71356) (N 70560 69768 68979 68063 67019 65849 64551 63125) (N 61699 60972 60270 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 0 0 75522 75196) (N 74656 74118 73584 73051 72442 72020 71599 71074) (N 70291 69511 68734 67831 66802 65648 64369 62963) (N 61556 60839 60146 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 0 0 0 74876) (N 74344 73814 73288 72763 72163 71747 71332 70815) (N 70043 69274 68508 67617 66602 65463 64201 62812) (N 61423 60715 60031 0 0 0 0 0) z8 z8 z8)) (N (N z8 z8 (N 73825 73310 72796 72285 71699 71293 70889 70384) (N 69630 68879 68130 67260 66268 65154 63919 62560) (N 61200 60507 59837 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 72807 72307 71808 71237 70841 70446 69954) (N 69218 68485 67753 66903 65933 64844 63636 62306) (N 60975 60296 59640 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 71819 71333 70776 70390 70005 69525) (N 68807 68091 67377 66546 65598 64533 63351 62050) (N 60747 60082 59440 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 70860 70317 69941 69565 69097) (N 68396 67697 67000 66188 65262 64221 63065 61793) (N 60517 59866 59237 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 69791 69425 69060 68605) (N 67924 67245 66567 65777 64875 63862 62735 61494) (N 60250 59615 59001 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 0 69067 68710 68264) (N 67596 66930 66265 65490 64606 63611 62504 61285) (N 60062 59438 58834 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 0 0 68360 67923) (N 67269 66616 65964 65204 64336 63359 62273 61075) (N 59874 59260 58666 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 0 0 0 67497) (N 66860 66223 65587 64845 63998 63044 61982 60811) (N 59636 59035 58454 0 0 0 0 0) z8 z8 z8)) (N (N z8 z8 z8 (N 66247 65634 65022 64307 63490 62569 61543 60412) (N 59275 58693 58131 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 65045 64456 63767 62980 62092 61102 60009) (N 58909 58347 57803 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 63889 63227 62468 61612 60658 59602) (N 58539 57995 57469 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 62594 61869 61050 60135 59122) (N 58102 57579 57073 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 61181 60403 59533 58568) (N 57595 57096 56613 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 0 59671 58850 57938) (N 57016 56543 56084 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 0 0 58082 57227) (N 56361 55916 55484 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 0 0 0 56434) (N 55628 55213 54810 0 0 0 0 0) z8 z8 z8)) (N (N z8 z8 z8 z8 (N 54881 54495 54120 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 z8 (N 0 54124 53763 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 z8 (N 0 0 53415 0 0 0 0 0) z8 z8 z8) z64 z64 z64 z64 z64) (L z64) (L z64) (L z64)
def ib2T : R64 (R64 Nat) := N (N (N (N 288988 261410 241136 224566 217190 210268 205006 201196) (N 199580 197982 195678 193292 190946 189208 187718 186354) (N 185683 185659 185425 185063 184431 184153 183637 182835) (N 181451 180161 178755 176911 174685 172035 168927 165319) (N 161563 159789 157819 0 0 0 0 0) z8 z8 z8) (N (N 0 241632 225638 211966 205750 199856 195340 192054) (N 190656 189270 187272 185196 183150 181632 180328 179136) (N 178557 178879 179015 178915 178573 178495 178175 177615) (N 176585 175639 174573 173119 171329 169161 166583 163551) (N 160371 158893 157207 0 0 0 0 0) z8 z8 z8) (N (N 0 0 212520 200998 195682 190604 186690 183832) (N 182612 181404 179656 177838 176042 174708 173562 172512) (N 172011 172567 172929 173135 173103 173195 173041 172687) (N 171961 171313 170537 169417 168003 166251 164125 161589) (N 158903 157675 156231 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 191178 186596 182194 178786 176288) (N 175220 174160 172624 171026 169446 168270 167258 166330) (N 165899 166653 167213 167611 167799 168131 168151 167975) (N 167513 167125 166605 165777 164689 163301 161573 159469) (N 157211 156201 154967 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 182338 178234 175050 172714) (N 171714 170720 169282 167782 166298 165194 164244 163370) (N 162969 163815 164463 164949 165227 165647 165743 165683) (N 165343 165073 164669 163973 163035 161813 160265 158357) (N 156293 155383 154245 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 0 174410 171436 169250) (N 168312 167382 166034 164628 163234 162198 161304 160484) (N 160111 161041 161773 162341 162705 163207 163367 163381) (N 163199 163041 162747 162177 161381 160313 158939 157215) (N 155335 154517 153469 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 0 0 168620 166548) (N 165660 164776 163496 162160 160836 159850 159000 158218) (N 157867 158863 159659 160291 160719 161283 161491 161559) (N 161465 161427 161217 160745 160055 159107 157863 156281) (N 154541 153795 152813 0 0 0 0 0) z8 z8 z8) (N (N 0 0 0 0 0 0 0 164558) (N 163704 162856 161624 160338 159064 158116 157296 156544) (N 156209 157251 158095 158771 159245 159855 160099 160203) (N 160159 160225 160075 159671 159061 158199 157049 155569) (N 153929 153235 152303 0 0 0 0 0) z8 z8 z8)) (N (N z8 (N 162864 162030 160820 159558 158304 157370 156564 155824) (N 155497 156559 157421 158117 158611 159241 159497 159617) (N 159595 159705 159581 159207 158629 157805 156693 155259) (N 153661 152987 152077 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 161212 160022 158780 157546 156628 155836 155108) (N 154787 155869 156749 157465 157979 158627 158899 159035) (N 159033 159175 159087 158743 158197 157409 156337 154945) (N 153389 152737 151847 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 158862 157650 156448 155550 154778 154068) (N 153755 154865 155775 156517 157059 157735 158027 158185) (N 158213 158393 158367 158063 157567 156829 155815 154483) (N 152989 152367 151507 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 156470 155298 154424 153672 152978) (N 152675 153815 154753 155523 156095 156799 157113 157295) (N 157353 157571 157609 157349 156901 156219 155263 153995) (N 152563 151973 151143 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 154156 153306 152572 151896) (N 151603 152771 153737 154535 155137 155869 156203 156407) (N 156497 156753 156853 156637 156235 155605 154707 153501) (N 152131 151573 150773 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 0 152472 151752 151088) (N 150803 151993 152979 153797 154419 155173 155523 155745) (N 155855 156141 156273 156101 155735 155145 154289 153129) (N 151805 151269 150491 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 0 0 151044 150392) (N 150113 151319 152325 153161 153801 154571 154935 155171) (N 155301 155611 155767 155637 155301 154743 153925 152805) (N 151519 151003 150243 0 0 0 0 0) z8 z8 z8) (N z8 (N 0 0 0 0 0 0 0 149752) (N 149477 150701 151723 152575 153231 154017 154393 154643) (N 154789 155121 155299 155209 154901 154373 153589 152503) (N 151253 150755 150013 0 0 0 0 0) z8 z8 z8)) (N (N z8 z8 (N 149206 150438 151468 152330 152996 153790 154174 154430) (N 154588 154930 155120 155052 154760 154248 153482 152418) (N 151186 150698 149964 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 151698 152756 153644 154336 155158 155562 155838) (N 156024 156404 156630 156624 156376 155916 155204 154198) (N 153024 152566 151860 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 153838 154752 155472 156318 156742 157040) (N 157254 157670 157930 157974 157784 157374 156714 155766) (N 154650 154220 153542 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 155690 156436 157310 157752 158072) (N 158312 158764 159058 159138 159018 158654 158048 157158) (N 156098 155694 155044 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 157210 158108 158572 158912) (N 159182 159670 160000 160116 160068 159756 159204 158370) (N 157368 156996 156374 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 0 159034 159516 159878) (N 160176 160698 161062 161216 161236 160972 160472 159698) (N 158752 158406 157810 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 0 0 160014 160392) (N 160710 161260 161650 161830 161898 161678 161218 160486) (N 159584 159260 158686 0 0 0 0 0) z8 z8 z8) (N z8 z8 (N 0 0 0 0 0 0 0 160786) (N 161128 161706 162124 162334 162434 162278 161862 161176) (N 160318 160018 159466 0 0 0 0 0) z8 z8 z8)) (N (N z8 z8 z8 (N 161500 162116 162572 162820 162966 162894 162534 161910) (N 161114 160844 160320 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 162780 163284 163582 163782 163816 163530 162984) (N 162262 162030 161544 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 163836 164180 164436 164554 164358 163888) (N 163242 163048 162598 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 164576 164888 165070 164992 164600) (N 164032 163876 163464 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 165266 165518 165574 165272) (N 164792 164680 164310 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 0 165852 166018 165854) (N 165470 165408 165084 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 0 0 166280 166292) (N 166014 166004 165732 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 (N 0 0 0 0 0 0 0 166520) (N 166382 166432 166212 0 0 0 0 0) z8 z8 z8)) (N (N z8 z8 z8 z8 (N 166576 166686 166526 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 z8 (N 0 166898 166802 0 0 0 0 0) z8 z8 z8) (N z8 z8 z8 z8 (N 0 0 166732 0 0 0 0 0) z8 z8 z8) z64 z64 z64 z64 z64) (L z64) (L z64) (L z64)
def phi4T : R64 (R64 (Nat × Nat × Nat × Nat)) := N (N (N z48 (N (0,0,0,100328) z4 z4 z4 z4 z4 z4 z4) z48 z48 (N z4 z4 (0,64367,0,0) z4 z4 z4 z4 z4) z48 z48 z48) (N z48 z48 (N z4 z4 z4 (0,0,86007,0) z4 z4 z4 z4) z48 (N z4 z4 (0,64367,0,0) z4 z4 z4 z4 z4) z48 z48 z48) z464 (N z48 z48 (N (0,0,82909,0) z4 z4 z4 z4 z4 z4 z4) z48 (N z4 (0,64043,0,0) z4 z4 z4 z4 z4 z4) z48 z48 z48) (N z48 (N z4 z4 z4 z4 z4 z4 z4 (0,0,81976,0)) z48 z48 z48 z48 z48 z48) (N z48 (N z4 z4 z4 z4 z4 z4 (0,0,80949,0) z4) z48 z48 (N (0,63696,0,0) z4 z4 z4 z4 z4 z4 z4) z48 z48 z48) (N z48 (N z4 z4 z4 z4 z4 (0,0,80195,0) z4 z4) z48 z48 (N (0,63612,0,0) z4 z4 z4 z4 z4 z4 z4) z48 z48 z48) (N z48 z48 z48 z48 (N (0,63453,0,0) z4 z4 z4 z4 z4 z4 z4) z48 z48 z48)) (N (N z48 (N z4 z4 z4 (0,0,80039,0) (0,0,79405,0) z4 z4 z4) z48 (N z4 z4 z4 z4 z4 z4 (0,65813,0,0) (0,64293,0,0)) (N (0,63453,0,0) z4 z4 z4 z4 z4 z4 z4) z48 z48 z48) (N z48 (N z4 z4 (0,0,80477,0) z4 z4 z4 z4 z4) z48 (N z4 z4 z4 z4 z4 (0,67113,0,0) z4 z4) z48 z48 z48 z48) (N z48 z48 z48 (N z4 z4 z4 z4 (0,68145,0,0) z4 z4 z4) z48 z48 z48 z48) (N z48 z48 z48 (N z4 z4 (0,69767,0,0) (0,69355,0,0) z4 z4 z4 z4) z48 z48 z48 z48) (N z48 z48 z48 (N z4 (0,70330,0,0) z4 z4 z4 z4 z4 z4) z48 z48 z48 z48) (N z48 z48 z48 (N (0,70791,0,0) z4 z4 z4 z4 z4 z4 z4) z48 z48 z48 z48) (N z48 z48 (N z4 z4 z4 z4 z4 z4 z4 (0,71262,0,0)) z48 z48 z48 z48 z48) (N z48 z48 (N z4 z4 z4 z4 z4 z4 (0,71510,0,0) z4) z48 z48 z48 z48 z48)) (N (N z48 z48 (N z4 z4 z4 z4 z4 (0,71596,0,0) z4 z4) z48 z48 z48 z48 z48) (N z48 z48 (N z4 z4 z4 z4 (0,71738,0,0) z4 z4 z4) z48 z48 z48 z48 z48) (N z48 z48 (N z4 z4 z4 (0,71814,0,0) z4 z4 z4 z4) z48 z48 z48 z48 z48) z464 z464 z464 z464 z464) (N z464 z464 z464 (N z48 z48 z48 z48 (N z4 (57645,0,0,0) (57389,0,0,0) z4 z4 z4 z4 z4) z48 z48 z48) (N z48 z48 z48 z48 (N (57765,0,0,0) (57763,0,0,0) z4 z4 z4 z4 z4 z4) z48 z48 z48) (N z48 z48 z48 (N z4 z4 z4 z4 z4 z4 z4 (58149,0,0,0)) (N (58041,0,0,0) z4 z4 z4 z4 z4 z4 z4) z48 z48 z48) (N z48 z48 z48 (N z4 z4 z4 z4 z4 z4 (58182,0,0,0) (58161,0,0,0)) z48 z48 z48 z48) z464) (L z464) (L z464) (L z464) (L z464)
end
def g1 (i : Nat) : Nat := g1T.at i
def h1 (i : Nat) : Nat := h1T.at i
def b1 (i : Nat) : Nat := b1T.at i
def ang1 (i j : Nat) : Nat := match leN i j with | true => (ang1T.at i).at j | false => (ang1T.at j).at i
inductive C1 where
  | em
  | imp (m m0 m1 : Nat)
  | osb (ts : List (Nat × Nat × Nat))
  | sim (num cE cIs cGs : Nat)
  | pot (num cE cIs cGs : Nat) (ts : List (Nat × Nat × Nat)) (ps : List Nat) (as : List Nat)
def firstValid1Go (fuel cur i0 : Nat) : Nat :=
  match fuel with
  | 0 => cur
  | n + 1 =>
    match ltN 2000000 (Nat.add (g1 (Nat.succ cur)) (g1 (Nat.succ i0))) with
    | true => cur
    | false => firstValid1Go n (Nat.succ cur) i0
def firstValid1 (i0 iMax : Nat) : Nat :=
  firstValid1Go (Nat.sub iMax i0) i0 i0
def chkThresh1 (i0 v0 m : Nat) (t : Nat × Nat × Nat) : Bool :=
  let hi := t.1; let m0 := t.2.1; let m1 := t.2.2
  match leN hi v0 with
  | true => true
  | false =>
    ltN 360000 (Nat.add (Nat.mul 2 m0) (Nat.mul (Nat.sub m 1) m1)) &&
    chkRange v0 hi (fun a =>
      leN m0 (ang1 i0 a) && chkRange a hi (fun b => leN m1 (ang1 a b)))
def chkThreshList (i0 v0 m : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | t :: rest => chkThresh1 i0 v0 m t && chkThreshList i0 v0 (Nat.succ m) rest
def sumOsbB1 (v0 : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | t :: rest => Nat.add (b1 (maxN v0 t.1)) (sumOsbB1 v0 rest)
def penAt (x : Nat) : List (Nat × Nat × Nat) → List Nat → Nat
  | t :: ts, p :: ps => Nat.add (match ltN x t.1 with | true => p | false => 0) (penAt x ts ps)
  | _, _ => 0
def sumWeightedP (m1 : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.add (Nat.mul m1 p) (sumWeightedP (Nat.succ m1) ps)
def getNatL : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNatL xs k
def chkC1 (k iMax i0 : Nat) (c : C1) : Bool :=
  let o := Nat.sub 15 k
  let v0 := firstValid1 i0 iMax
  match c with
  | C1.em => leN iMax v0
  | C1.imp m m0 m1 =>
    leN 2 m && leN m (Nat.sub k 1) && ltN v0 iMax &&
    chkThresh1 i0 v0 m (iMax, m0, m1)
  | C1.osb ts =>
    ltN v0 iMax && eqN ts.length (Nat.sub k 2) &&
    chkThreshList i0 v0 2 ts &&
    ts.all (fun t => ltN t.1 iMax) &&
    ltN 360000 (Nat.add (Nat.add (Nat.add (Nat.mul o A_OO) (b1 i0)) (b1 v0)) (sumOsbB1 v0 ts))
  | C1.sim num cE cIs cGs =>
    leN 1 num && leN num 19 && ltN v0 iMax &&
    let w := Nat.sub 20 num
    ltN (Nat.add 7200000 (Nat.mul (Nat.sub k 1) SH1))
      (Nat.add (Nat.add (Nat.add (Nat.mul w (Nat.add (Nat.mul o A_OO) (b1 i0)))
        (Nat.mul (Nat.sub k 2) cE)) (Nat.mul (Nat.sub k 3) cIs)) cGs) &&
    chkRange v0 iMax (fun a =>
      let va := Nat.mul w (b1 a); let aa := Nat.div va 2
      leN (Nat.add cIs (Nat.mul 2 aa)) (Nat.add va SH1) &&
      chkRange a iMax (fun b =>
        let vb := Nat.mul w (b1 b); let ab := Nat.div vb 2
        let aab := ang1 a b
        let g := maxN aab (Nat.add (ang1 i0 a) (ang1 i0 b))
        leN cE (Nat.add (Nat.add (Nat.mul num aab) aa) ab) &&
        leN (Nat.add (Nat.add cGs aa) ab) (Nat.add (Nat.add (Nat.add (Nat.mul num g) va) vb) (Nat.mul 2 SH1))))
  | C1.pot num cE cIs cGs ts ps asList =>
    leN 1 num && leN num 19 && ltN v0 iMax &&
    eqN ts.length (Nat.sub k 2) && eqN ps.length (Nat.sub k 2) &&
    chkThreshList i0 v0 2 ts &&
    let w := Nat.sub 20 num
    ltN (Nat.add (Nat.add 7200000 (sumWeightedP 1 ps)) (Nat.mul (Nat.sub k 1) SH1))
      (Nat.add (Nat.add (Nat.add (Nat.mul w (Nat.add (Nat.mul o A_OO) (b1 i0)))
        (Nat.mul (Nat.sub k 2) cE)) (Nat.mul (Nat.sub k 3) cIs)) cGs) &&
    chkRange v0 iMax (fun a =>
      let va := Nat.add (Nat.mul w (b1 a)) (penAt a ts ps)
      let aa := getNatL asList (Nat.sub a v0)
      leN (Nat.add cIs (Nat.mul 2 aa)) (Nat.add va SH1) &&
      chkRange a iMax (fun b =>
        let vb := Nat.add (Nat.mul w (b1 b)) (penAt b ts ps)
        let ab := getNatL asList (Nat.sub b v0)
        let aab := ang1 a b
        let g := maxN aab (Nat.add (ang1 i0 a) (ang1 i0 b))
        leN cE (Nat.add (Nat.add (Nat.mul num aab) aa) ab) &&
        leN (Nat.add (Nat.add cGs aa) ab) (Nat.add (Nat.add (Nat.add (Nat.mul num g) va) vb) (Nat.mul 2 SH1))))
def chkPart1Tables : Bool :=
  chkLoop 54 (fun i =>
    ltN (g1 i) (g1 (Nat.succ i)) &&
    chkH (g1 i) (h1 i) &&
    eqN (b1 i) (match ltN A_OO (Nat.mul 2 (h1 i)) with | true => Nat.sub (Nat.mul 2 (h1 i)) A_OO | false => 0) &&
    (match ltN i 53 with | true => leN (b1 i) (b1 (Nat.succ i)) | false => true) &&
    chkLoop (Nat.sub 54 i) (fun dj =>
      let j := Nat.add i dj
      chkCell (g1 i) (g1 (Nat.succ i)) (g1 j) (g1 (Nat.succ j)) (ang1 i j))) &&
  chkCell 2386000 RHO_HI 2386000 RHO_HI A_OO
def chkP1List (k iMax i : Nat) : List C1 → Bool
  | [] => true
  | c :: cs => chkC1 k iMax i c && chkP1List k iMax (Nat.succ i) cs
theorem t_p1_tbl : chkPart1Tables = true := by decide
def p1Certs8 : List C1 := [C1.osb [(34,155388,68800),(38,118114,64655),(42,93294,61010),(45,72798,58392),(48,43628,55717),(49,30368,54881)],C1.osb [(33,145704,69928),(37,117198,65640),(42,91410,61010),(46,68041,57471),(49,44686,54881),(51,24401,53415)],C1.osb [(31,147842,72309),(36,116331,66658),(42,89858,61010),(46,70509,57471),(50,45207,54071),(52,24139,52275)],C1.sim 10 718910 1000000 2817020,C1.sim 10 718910 1000000 2817020,C1.sim 10 718910 1000000 2817020,C1.sim 10 718910 1000000 2842170,C1.imp 7 31423 49557,C1.imp 7 33578 49557,C1.imp 7 35478 49557,C1.imp 7 38697 49557,C1.imp 7 41333 49557,C1.imp 7 44190 49557,C1.imp 7 46492 49557,C1.imp 7 48376 49557,C1.imp 7 49192 49557,C1.imp 7 49937 49557,C1.imp 7 51238 49557,C1.imp 7 52329 49557,C1.imp 7 53647 49557,C1.imp 7 54660 49557,C1.imp 7 55073 49557,C1.imp 7 56088 49557,C1.imp 6 56667 49557,C1.imp 6 56922 49557,C1.imp 6 56733 49557,C1.imp 6 56420 49557,C1.imp 6 56149 49557,C1.imp 7 55917 49557,C1.imp 7 55778 49557,C1.imp 7 55632 49557,C1.imp 7 55479 49557,C1.imp 7 55320 49557,C1.imp 7 55155 49557,C1.imp 7 54984 49557,C1.imp 7 54807 49557,C1.imp 7 54625 49557,C1.imp 7 54437 49557,C1.imp 7 54244 49557,C1.imp 7 54046 49557,C1.imp 7 53843 49557,C1.imp 7 53635 49557,C1.imp 7 53423 49557,C1.imp 7 53206 49557,C1.imp 7 52939 49557,C1.imp 7 52667 49557,C1.imp 7 52388 49557,C1.imp 7 52103 49557,C1.imp 7 51813 49557,C1.imp 7 51516 49557,C1.imp 7 51265 49557,C1.imp 7 50803 49557,C1.imp 7 50168 49557,C1.imp 7 49557 49557]
theorem t_p1_k8 : chkP1List 8 54 0 p1Certs8 = true := by decide
def p1Certs7a : List C1 := [C1.osb [(34,155388,68800),(38,118114,64655),(42,93294,61010),(45,72798,58392),(48,43628,55717)],C1.osb [(33,145704,69928),(37,117198,65640),(42,91410,61010),(46,68041,57471),(49,44686,54881)],C1.osb [(31,147842,72309),(36,116331,66658),(42,89858,61010),(46,70509,57471),(50,45207,54071)],C1.pot 4 524552 1052130 2833740 [(30,147187,73568),(35,117673,67711),(42,89031,61010),(47,67105,56579),(50,51317,54071)] [44199,141587,117362,0,0] [122133,122061,125229,143080,128496,140800,141412,139376,133828,136981,142424,152696,162296,171272,141946,155798,149224,155074,165408,169153,161941,161250,166293,170483,173892,187362],C1.pot 4 515765 1057121 2847458 [(29,146580,74876),(35,114478,67711),(41,91756,61879),(47,68162,56579),(51,49642,53415)] [0,188728,97521,0,0] [111868,114455,115212,119439,131313,127259,136784,145054,125960,129721,131400,142424,152696,162296,137254,141980,150806,146770,157712,167207,160888,160315,160608,166045,168813,176332,179301],C1.pot 4 501821 1073447 2876191 [(28,152279,77364),(34,115619,68800),(41,90782,61879),(47,68994,56579),(51,52181,53415)] [0,156534,128659,0,0] [105166,105737,106480,117259,120022,122379,136160,120526,123040,136223,131400,142424,152696,162296,131097,137358,142818,147597,158567,167998,171960,180560,183232,191580,185056,167077,173204],C1.pot 4 493193 1081902 2901526 [(28,144151,77364),(34,112854,68800),(41,89876,61879),(47,69650,56579),(51,54240,53415)] [0,157366,130592,0,0] [100055,102733,103028,102380,108344,108561,142054,110804,114553,123583,119544,131400,142424,152696,162296,126984,132977,136522,147035,158087,160838,173211,171296,185800,183145,187722,164140,167701],C1.pot 4 495308 1070141 2951152 [(27,158849,80985),(34,111594,68800),(41,89445,61879),(47,70164,56579),(52,49922,52275)] [0,165956,127565,0,0] [105698,111493,108065,112338,108344,127634,136072,133531,115242,116667,119544,131400,142424,152696,162296,135331,127508,136522,148903,158935,160838,150223,173187,166217,175662,178489,160218,164436],C1.sim 10 718910 1000000 2993010,C1.sim 10 718910 1000000 3031010,C1.sim 10 718910 1000000 3095390,C1.sim 10 718910 1000000 3148110,C1.sim 8 589516 1000000 3092780,C1.sim 8 589516 1000000 3129612,C1.sim 8 589516 1000000 3159756]
def p1Certs7b : List C1 := [C1.sim 8 589516 1000000 3172812,C1.sim 8 589516 1000000 3184732,C1.sim 8 589516 1000000 3205548,C1.sim 8 589516 1000000 3223004,C1.sim 8 589516 1000000 3244092,C1.sim 8 589516 1000000 3260300,C1.sim 8 589516 1000000 3266908,C1.sim 8 589516 1000000 3283148,C1.imp 6 56667 49557,C1.imp 6 56922 49557,C1.imp 6 56733 49557,C1.imp 6 56420 49557,C1.imp 6 56149 49557,C1.sim 8 589516 1000000 3188348,C1.sim 8 589516 1000000 3178060,C1.sim 8 613332 1000000 3191804,C1.sim 8 633780 1000000 3202556,C1.sim 8 651572 1000000 3210996,C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,63297,59346),(53,56422,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,62909,59346),(53,56219,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,62520,59346),(53,56010,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,62129,59346),(53,55797,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,61737,59346),(53,55579,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,61343,59346),(53,55356,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,61406,60165),(53,55129,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,60994,60165),(53,54898,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,60580,60165),(53,54662,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,60165,60165),(53,54421,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(53,54177,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(53,53879,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(53,53574,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(53,53265,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(53,52949,50831)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(52,53487,52275)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(52,53129,52275)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(52,52827,52275)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(52,52275,52275)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]]
theorem t_p1_k7a : chkP1List 7 54 0 p1Certs7a = true := by decide
theorem t_p1_k7b : chkP1List 7 54 15 p1Certs7b = true := by decide
def p1Certs6a : List C1 := [C1.osb [(34,155388,68800),(38,118114,64655),(42,93294,61010),(45,72798,58392)],C1.osb [(33,145704,69928),(37,117198,65640),(42,91410,61010),(46,68041,57471)],C1.osb [(31,147842,72309),(36,116331,66658),(42,89858,61010),(46,70509,57471)],C1.osb [(30,147187,73568),(35,117673,67711),(42,89031,61010),(47,67105,56579)],C1.pot 3 473630 1014234 2844708 [(29,146580,74876),(35,114478,67711),(41,91756,61879),(47,68162,56579)] [0,196811,76112,0] [128287,128595,130033,138757,139072,148088,140752,138026,136828,141058,150150,151326,162240,172440,150539,150770,155994,159320,163840,167125,167798,168621,167790,169734,178369,179402,179954],C1.pot 3 454608 1026367 2894528 [(28,152279,77364),(34,115619,68800),(41,90782,61879),(47,68994,56579)] [2816,178511,90066,0] [117259,121105,120983,134522,125032,128573,136705,126707,132561,136822,139612,151326,162240,172440,150019,153203,170561,174613,180008,182905,172666,186748,189070,188781,176549,164381,169515],C1.pot 3 441129 1021727 2922978 [(28,144151,77364),(34,112854,68800),(41,89876,61879),(47,69650,56579)] [0,165203,87154,0] [115151,115315,115087,115892,124235,126030,125536,135780,118998,130397,127016,139612,151326,162240,172440,140811,145400,157260,163804,172537,180629,173109,183053,184809,186158,175224,163975,163084],C1.pot 4 457239 988364 2972232 [(27,158849,80985),(34,111594,68800),(41,89445,61879),(47,70164,56579)] [0,154770,0,0] [83203,83083,79675,83670,101233,98462,119733,125230,96117,100212,102138,115762,142424,152696,162296,132482,154496,187576,182054,189799,196409,184607,194061,182146,187909,173018,155523,153896],C1.pot 4 459034 1000284 2989594 [(27,153516,80985),(33,113828,69928),(41,89027,61879),(47,70377,56579)] [0,140408,30190,0] [82907,80912,84351,85805,106541,109709,119733,91917,104435,106760,119544,131400,142424,152696,162296,141271,153287,174805,179923,183568,181779,187406,180067,185340,187909,173712,155580,153835],C1.pot 4 477851 988144 2991986 [(27,145636,80985),(33,111372,69928),(41,88223,61879),(47,70564,56579)] [0,121130,55002,0] [93572,93483,93994,94500,100618,113115,116830,103589,108278,106760,119544,131400,142424,152696,162296,122741,143223,155380,181265,186286,184930,159474,183961,184549,189459,175949,159357,160239],C1.pot 4 465801 1014811 3025746 [(27,139666,80985),(32,112204,71097),(41,87457,61879),(47,70868,56579)] [0,114967,81588,0] [87398,87414,88651,85898,91520,98891,121655,93757,99807,116346,106760,119544,131400,142424,152696,162296,122741,141972,165758,174273,179686,175711,159474,179681,179529,178220,166393,153782,156235],C1.pot 4 473264 1029734 3035952 [(26,152082,87205),(32,109282,71097),(40,88846,62776),(47,71094,56579)] [0,120887,105413,0] [93154,85908,93639,95073,98931,105481,107543,97156,112227,117445,106760,119544,131400,142424,152696,132943,127562,139928,161526,163290,170487,173591,159474,181499,176575,179563,172531,159886,161676],C1.pot 4 484116 1009504 3041280 [(26,143289,87205),(31,109308,72309),(40,87761,62776),(47,71292,56579)] [0,69671,136021,0] [94804,87996,95555,98094,95736,99259,102582,113137,125230,115918,123354,119544,131400,142424,152696,124983,138105,141808,149999,156910,161862,164744,159474,172081,172885,174521,169631,164737,170440],C1.pot 4 477889 1036058 3071418 [(26,136697,87205),(30,109247,73568),(40,86733,62776),(48,68830,55717)] [0,41649,183289,0] [92277,92111,92726,92782,89642,95088,96415,97783,115593,118386,113148,115544,119544,131400,142424,152696,119906,124792,135683,144043,150172,157029,160785,165384,166114,172873,171776,168274,160941,164579],C1.pot 4 480810 1044407 3069446 [(25,153234,95589),(30,107964,73568),(40,86237,62776),(48,69020,55717)] [0,46648,190633,98] [91778,93777,94564,94273,96486,94287,96318,99753,125020,105318,115360,118654,119544,131400,142424,152696,126947,125124,135099,141302,150204,157072,160893,165607,166114,159743,168262,167619,160863,163411]]
def p1Certs6b : List C1 := [C1.pot 4 481295 1043706 3090270 [(25,148588,95589),(30,106741,73568),(39,87701,63700),(48,69083,55717)] [0,35433,185672,15281] [93167,91772,93242,94437,91877,96988,96707,99411,107756,104917,115090,119049,119544,131400,142424,118542,123241,133949,143208,149906,154113,166350,173484,177643,166114,161714,165344,161300,161470,165750],C1.pot 6 522718 972234 3200596 [(25,141231,95589),(29,106648,74876),(39,86643,63700),(48,69126,55717)] [0,0,52410,0] [38867,38100,38826,39068,39182,39675,40655,45952,72592,53753,68145,81305,93415,104601,114975,124621,133609,142009,149863,157227,164129,170611,177877,175583,180013,146533,171011,170731,160946,146696,149354],C1.pot 6 522048 989404 3213634 [(25,135382,95589),(28,108209,77364),(39,85630,63700),(48,69133,55717)] [0,0,72230,0] [41017,40680,40682,41122,41218,41413,40320,52220,54847,76468,68145,81305,93415,104601,114975,124621,104764,142009,149863,157227,164129,170611,170286,175776,175047,156304,174725,168905,162731,149855,150641],C1.sim 10 718910 1000000 3368030,C1.sim 10 718910 1000000 3394390,C1.sim 10 718910 1000000 3414650,C1.sim 10 711455 1000000 3422910,C1.sim 8 589516 1000000 3283148,C1.sim 8 589516 1000000 3292412,C1.sim 8 589516 1000000 3296492,C1.sim 10 718910 1000000 3456110,C1.sim 10 718910 1000000 3449850,C1.sim 10 718910 1000000 3444430,C1.sim 10 718910 1000000 3439790,C1.sim 10 718910 1000000 3437010,C1.sim 8 613332 1000000 3191804,C1.sim 8 633780 1000000 3202556,C1.sim 8 651572 1000000 3210996,C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,63297,59346)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,62909,59346)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,62520,59346)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,62129,59346)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,61737,59346)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(44,61343,59346)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,61406,60165)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,60994,60165)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,60580,60165)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(43,60165,60165)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)],C1.osb [(0,0,0),(0,0,0),(0,0,0),(0,0,0)]]
theorem t_p1_k6a : chkP1List 6 54 0 p1Certs6a = true := by decide
theorem t_p1_k6b : chkP1List 6 54 15 p1Certs6b = true := by decide
def p1Certs5 : List C1 := [C1.osb [(34,155388,68800),(38,118114,64655),(42,93294,61010)],C1.osb [(33,145704,69928),(37,117198,65640),(42,91410,61010)],C1.osb [(31,147842,72309),(36,116331,66658),(42,89858,61010)],C1.osb [(30,147187,73568),(35,117673,67711),(42,89031,61010)],C1.osb [(29,146580,74876),(35,114478,67711),(41,91756,61879)],C1.osb [(28,152279,77364),(34,115619,68800),(41,90782,61879)],C1.osb [(28,144151,77364),(34,112854,68800),(41,89876,61879)],C1.osb [(27,158849,80985),(34,111594,68800),(41,89445,61879)],C1.osb [(27,153516,80985),(33,113828,69928),(41,89027,61879)],C1.osb [(27,145636,80985),(33,111372,69928),(41,88223,61879)],C1.pot 4 429740 982738 3055894 [(27,139666,80985),(32,112204,71097),(41,87457,61879)] [0,59514,68644] [72710,71246,60917,69640,71249,77720,75388,75643,102415,92920,106760,119544,131400,142424,152696,162296,117148,140924,152235,157641,164179,169528,169915,179685,168704,168083],C1.pot 4 427094 1008604 3049454 [(26,152082,87205),(32,109282,71097),(40,88846,62776)] [0,69383,79393] [63632,60366,62737,70086,67821,68929,110428,75533,103985,92920,106760,119544,131400,142424,152696,108172,128136,135606,155853,159973,162884,174265,177649,182043,185573,173592],C1.pot 4 430232 1016307 3079554 [(26,143289,87205),(31,109308,72309),(40,87761,62776)] [0,52914,118671] [70338,67212,77418,77639,77857,89514,72922,98269,93796,92920,106760,119544,131400,142424,152696,123021,132444,144491,143958,152720,157814,163716,168071,172632,172843,170589],C1.pot 4 454156 1046439 3074100 [(26,136697,87205),(30,109247,73568),(40,86733,62776)] [0,35220,173179] [66729,67654,72099,80980,77510,79942,82956,87137,107867,96035,92920,106760,119544,131400,142424,152696,126246,114862,126573,130835,141326,150594,158273,161801,165620,167738,164488],C1.pot 4 447496 1048241 3072508 [(25,153234,95589),(30,107964,73568),(40,86237,62776)] [0,49056,160021] [58292,68376,75332,79695,78083,79517,79130,86045,95666,93168,92920,106760,119544,131400,142424,152696,125318,123950,126864,136201,142372,153425,159536,164314,166073,170954,164954],C1.pot 4 452554 1045536 3071146 [(25,148588,95589),(30,106741,73568),(39,87701,63700)] [0,29875,176131] [61508,72204,73734,80235,78165,80657,81659,91455,108770,93962,92920,106760,119544,131400,142424,112823,109521,119828,129052,135896,147197,155385,161050,167029,171309,171612,176908],C1.pot 6 519190 970740 3276518 [(25,141231,95589),(29,106648,74876),(39,86643,63700)] [0,0,60372] [28964,23008,32114,36595,34617,34967,45383,52730,51473,93983,68145,81305,93415,104601,114975,124621,133609,142009,136453,142705,147277,151912,157805,147403,149522,148780,153553,144459],C1.pot 6 543904 980865 3266954 [(25,135382,95589),(28,108209,77364),(39,85630,63700)] [0,0,83039] [27598,20565,41632,37090,42662,47359,51654,55239,67521,78606,68145,81305,93415,104601,114975,124621,121269,129362,134491,140641,147564,140748,145088,147771,146708,154379,160247,151127],C1.pot 6 544318 999698 3278786 [(24,142159,106260),(28,104744,77364),(38,85783,64655)] [0,0,101474] [17648,18816,26231,28513,49936,47414,50737,51455,62089,77602,79845,83137,81305,93415,104601,114975,93441,110661,128599,132468,142359,137077,139987,144205,148227,153536,147248,155236,155619],C1.pot 6 558508 1007345 3285950 [(24,133771,106260),(27,106020,80985),(38,84273,64655)] [0,0,127697] [33781,30110,42089,40491,50137,49038,60176,58550,65474,78001,76424,83433,81305,93415,104601,114975,98612,110016,111804,119004,131334,130133,134395,138103,142256,148854,149346,146513,154011],C1.pot 6 559066 1007897 3295780 [(24,130264,106260),(27,104364,80985),(38,83545,64655)] [0,0,132099] [41741,41883,41821,49892,54394,57326,62101,58829,66830,76934,92390,83585,81305,93415,104601,114975,93766,100826,107917,117853,124219,125932,132818,132908,137728,141807,145135,145918,147532]]
theorem t_p1_k5 : chkP1List 5 51 0 p1Certs5 = true := by decide
def g2 (i : Nat) : Nat := g2T.at i
def gf2 (i : Nat) : Nat := gf2T.at i
def hf2 (i : Nat) : Nat := hf2T.at i
def bf2 (i : Nat) : Nat := let h := hf2 i; match ltN A_OO (Nat.mul 2 h) with | true => Nat.sub (Nat.mul 2 h) A_OO | false => 0
def h2 (i : Nat) : Nat := h2T.at i
def b2 (i : Nat) : Nat := b2T.at i
def ang2 (i j : Nat) : Nat := match leN i j with | true => (ang2T.at i).at j | false => (ang2T.at j).at i
def ib2 (i j : Nat) : Nat := match leN i j with | true => (ib2T.at i).at j | false => (ib2T.at j).at i
def chkHF2 : Bool :=
  chkLoop 106 (fun i => chkH (gf2 i) (hf2 i)) &&
  chkLoop 36 (fun i => eqN (gf2 (Nat.mul 3 i)) (g2 i) && eqN (h2 i) (hf2 (Nat.mul 3 i)) && eqN (b2 i) (bf2 (Nat.mul 3 i))) &&
  chkLoop 105 (fun i => ltN (gf2 i) (gf2 (Nat.succ i)) && leN (hf2 i) (hf2 (Nat.succ i)) && leN (bf2 i) (bf2 (Nat.succ i)))
def chkAng2 : Bool :=
  chkLoop 35 (fun i =>
    chkLoop (Nat.sub 35 i) (fun dj =>
      let j := Nat.add i dj
      chkCell (g2 i) (g2 (Nat.succ i)) (g2 j) (g2 (Nat.succ j)) (ang2 i j)))
def chkMicroCellPhi (i j m v : Nat) : Bool :=
  match leN v (ang2 i j) with
  | true => true
  | false =>
    match leN v (Nat.add (Nat.add (h2 i) (h2 j)) (Nat.mul (Nat.sub m 1) A_OO)) with
    | true => true
    | false =>
      chkLoop 3 (fun si =>
        chkLoop 3 (fun sj =>
          let fi := Nat.add (Nat.mul 3 i) si
          let fj := Nat.add (Nat.mul 3 j) sj
          match leN v (Nat.add (Nat.add (hf2 fi) (hf2 fj)) (Nat.mul (Nat.sub m 1) A_OO)) with
          | true => true
          | false => chkCell (gf2 fi) (gf2 (Nat.succ fi)) (gf2 fj) (gf2 (Nat.succ fj)) v))
def chkPhi4 : Bool :=
  chkLoop 35 (fun i =>
    chkLoop (Nat.sub 35 i) (fun dj =>
      let j := Nat.add i dj
      let p := (phi4T.at i).at j
      chkMicroCellPhi i j 1 p.1 &&
      chkMicroCellPhi i j 2 p.2.1 &&
      chkMicroCellPhi i j 3 p.2.2.1 &&
      chkMicroCellPhi i j 4 p.2.2.2))
def chkMicroCellIB (i j v : Nat) : Bool :=
  match leN v (Nat.add (Nat.add (Nat.mul 2 (ang2 i j)) (b2 i)) (b2 j)) with
  | true => true
  | false =>
    chkLoop 3 (fun si =>
      chkLoop 3 (fun sj =>
        let fi := Nat.add (Nat.mul 3 i) si
        let fj := Nat.add (Nat.mul 3 j) sj
        let bb := Nat.add (bf2 fi) (bf2 fj)
        match leN v bb with
        | true => true
        | false =>
          let req := Nat.div (Nat.succ (Nat.sub v bb)) 2
          chkCell (gf2 fi) (gf2 (Nat.succ fi)) (gf2 fj) (gf2 (Nat.succ fj)) req))
def chkIB2Range (lo hi : Nat) : Bool :=
  chkLoop (Nat.sub hi lo) (fun di =>
    let i := Nat.add lo di
    chkLoop (Nat.sub 35 i) (fun dj =>
      let j := Nat.add i dj
      chkMicroCellIB i j (ib2 i j)))
def chkPieceD : Bool :=
  chkLoop 112 (fun i =>
    let b0 := Nat.add 1780000 (Nat.mul 4000 i)
    let b1 := minN (Nat.add b0 4000) 2225000
    let rhs := Nat.add 20793 (Nat.div (Nat.add (Nat.mul (Nat.sub b1 1701301) 20054) 999999) 1000000)
    chkH b0 rhs)
def chkK9 : Bool := chkCell 1000000 2386000 1000000 2386000 49557
def chkIB180 : Bool :=
  chkRange 35 54 (fun i =>
    chkRange i 54 (fun j =>
      leN 155104 (Nat.add (Nat.add (Nat.mul 2 (ang1 i j)) (b1 i)) (b1 j))))
def chkCase6bM1 : Bool :=
  chkRange 29 51 (fun i =>
    chkRange i 51 (fun j =>
      ltN 360000 (Nat.add (Nat.add (Nat.mul 10 A_OO) (b1 i)) (b1 j)) || leN 58525 (ang1 i j)))
def chkH1645 : Bool := chkH 1645000 16525
def chkGridEnds : Bool :=
  eqN (g1 0) 200000 && eqN (g1 21) 950000 && eqN (g1 29) 1645000 &&
  eqN (g1 35) 1795000 && eqN (g1 51) 2225000 && eqN (g1 54) 2386000 &&
  eqN (b1 35) 13345 && eqN (b1 51) 30149 &&
  eqN (g2 0) 950000 && eqN (g2 16) 1645000 && eqN (g2 35) 2225000 &&
  eqN p1Certs8.length 54 && eqN p1Certs7a.length 15 && eqN p1Certs7b.length 39 &&
  eqN p1Certs6a.length 15 && eqN p1Certs6b.length 39 && eqN p1Certs5.length 21
theorem t_hf2 : chkHF2 = true := by decide
theorem t_ang2 : chkAng2 = true := by decide
theorem t_phi4 : chkPhi4 = true := by decide
theorem t_ib2_0 : chkIB2Range 0 7 = true := by decide
theorem t_ib2_1 : chkIB2Range 7 16 = true := by decide
theorem t_ib2_2 : chkIB2Range 16 35 = true := by decide
theorem t_pieceD : chkPieceD = true := by decide
theorem t_chkK9 : chkK9 = true := by decide
theorem t_chkIB180 : chkIB180 = true := by decide
theorem t_chkCase6bM1 : chkCase6bM1 = true := by decide
theorem t_chkH1645 : chkH1645 = true := by decide
theorem t_chkGridEnds : chkGridEnds = true := by decide
def tArcsT : R64 (List (Nat × Nat × List Nat)) := R8.N (R8.N [(0,1,[0]),(1,0,[1,2,3,4])] [(0,2,[0,1]),(2,0,[2,3,4])] [(1,2,[1]),(2,1,[2,3,4,0])] [(0,1,[0]),(1,2,[1]),(2,0,[2,3,4])] [(0,3,[0,1,2]),(3,0,[3,4])] [(1,3,[1,2]),(3,1,[3,4,0])] [(0,1,[0]),(1,3,[1,2]),(3,0,[3,4])] [(2,3,[2]),(3,2,[3,4,0,1])]) (R8.N [(0,2,[0,1]),(2,3,[2]),(3,0,[3,4])] [(1,2,[1]),(2,3,[2]),(3,1,[3,4,0])] [(0,1,[0]),(1,2,[1]),(2,3,[2]),(3,0,[3,4])] [(0,4,[0,1,2,3]),(4,0,[4])] [(1,4,[1,2,3]),(4,1,[4,0])] [(0,1,[0]),(1,4,[1,2,3]),(4,0,[4])] [(2,4,[2,3]),(4,2,[4,0,1])] [(0,2,[0,1]),(2,4,[2,3]),(4,0,[4])]) (R8.N [(1,2,[1]),(2,4,[2,3]),(4,1,[4,0])] [(0,1,[0]),(1,2,[1]),(2,4,[2,3]),(4,0,[4])] [(3,4,[3]),(4,3,[4,0,1,2])] [(0,3,[0,1,2]),(3,4,[3]),(4,0,[4])] [(1,3,[1,2]),(3,4,[3]),(4,1,[4,0])] [(0,1,[0]),(1,3,[1,2]),(3,4,[3]),(4,0,[4])] [(2,3,[2]),(3,4,[3]),(4,2,[4,0,1])] [(0,2,[0,1]),(2,3,[2]),(3,4,[3]),(4,0,[4])]) (R8.N [(1,2,[1]),(2,3,[2]),(3,4,[3]),(4,1,[4,0])] [(0,1,[0]),(1,2,[1]),(2,3,[2]),(3,4,[3]),(4,0,[4])] [] [] [] [] [] []) (R8.L []) (R8.L []) (R8.L []) (R8.L [])
def arcOfT : R64 (Nat × Nat × Nat × Nat × Nat) := R8.N (R8.N (0,1,1,1,1) (0,0,1,1,1) (1,0,1,1,1) (0,1,2,2,2) (0,0,0,1,1) (1,0,0,1,1) (0,1,1,2,2) (1,1,0,1,1)) (R8.N (0,0,1,2,2) (2,0,1,2,2) (0,1,2,3,3) (0,0,0,0,1) (1,0,0,0,1) (0,1,1,1,2) (1,1,0,0,1) (0,0,1,1,2)) (R8.N (2,0,1,1,2) (0,1,2,2,3) (1,1,1,0,1) (0,0,0,1,2) (2,0,0,1,2) (0,1,1,2,3) (2,2,0,1,2) (0,0,1,2,3)) (R8.N (3,0,1,2,3) (0,1,2,3,4) (0,0,0,0,0) (0,0,0,0,0) (0,0,0,0,0) (0,0,0,0,0) (0,0,0,0,0) (0,0,0,0,0)) (R8.L (0,0,0,0,0)) (R8.L (0,0,0,0,0)) (R8.L (0,0,0,0,0)) (R8.L (0,0,0,0,0))
inductive T2 where
  | E
  | B
  | I
  | J (m e0 e1 e2 e3 e4 : Nat)
  | T (m ti y : Nat) (ls : List Nat)
  | P (m c shY shL : Nat) (es : List (Nat × Nat × List Nat × List Nat))
  | U (ts : List Nat)
  | S (k mid : Nat) (l r : T2)
abbrev Box2 := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
def getArcOf (ti j : Nat) : Nat :=
  let t := arcOfT.at ti
  match j with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | _ => t.2.2.2.2
def chkArcSteps (cur : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | [j], b => eqN j cur && eqN (Nat.mod (Nat.succ j) 5) b
  | j :: j' :: rest, b => eqN j cur && chkArcSteps (Nat.mod (Nat.succ j) 5) (j' :: rest) b
def memNat (j : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => eqN j x || memNat j xs
def getArcL : List (Nat × Nat × List Nat) → Nat → Nat × Nat × List Nat
  | [], _ => (0, 0, [])
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getArcL xs k
def chkTArcs : Bool :=
  chkLoop 26 (fun ti =>
    let arcs := tArcsT.at ti
    ltN 0 arcs.length &&
    arcs.all (fun arc =>
      ltN arc.1 5 && ltN arc.2.1 5 && !eqN arc.1 arc.2.1 &&
      leN arc.2.2.length 4 && chkArcSteps arc.1 arc.2.2 arc.2.1) &&
    chkLoop 5 (fun j =>
      let idx := getArcOf ti j
      ltN idx arcs.length &&
      chkLoop arcs.length (fun ai =>
        (memNat j (getArcL arcs ai).2.2 == eqN ai idx))))
def boxAng2 (l1 u1 l2 u2 : Nat) : Nat :=
  let r1 := Nat.sub u1 1; let r2 := Nat.sub u2 1
  let a := ang2 l1 l2
  let b := match eqN r1 l1 with | true => a | false => minN a (ang2 r1 l2)
  match eqN r2 l2 with
  | true => b
  | false =>
    let c := minN b (ang2 l1 r2)
    match eqN r1 l1 with | true => c | false => minN c (ang2 r1 r2)
def getB (b : Box2) (k : Nat) : Nat × Nat :=
  match k with
  | 0 => (b.1, b.2.1)
  | 1 => (b.2.2.1, b.2.2.2.1)
  | 2 => (b.2.2.2.2.1, b.2.2.2.2.2.1)
  | 3 => (b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1)
  | _ => (b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2)
def setB (b : Box2) (k l u : Nat) : Box2 :=
  match k with
  | 0 => (l, u, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2)
  | 1 => (b.1, b.2.1, l, u, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2)
  | 2 => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, l, u, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2)
  | 3 => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, l, u, b.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2)
  | _ => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.1, l, u)
def phiVal (m a s : Nat) (p : Nat × Nat × Nat × Nat) : Nat :=
  match m with
  | 0 => a
  | m1 + 1 =>
    let base := maxN a (Nat.add s (Nat.mul m1 A_OO))
    match m1 with
    | 0 => maxN base p.1
    | 1 => maxN base p.2.1
    | 2 => maxN base p.2.2.1
    | 3 => maxN base p.2.2.2
    | _ => base
def cellChkM0 (w shY yn ln sh a s : Nat) : Bool :=
  leN ln (Nat.add (Nat.mul w a) sh) &&
  match leN yn shY with
  | true => true
  | false =>
    let yp := Nat.sub yn shY
    match leN (Nat.mul w A_OO) yp with
    | true => leN (Nat.add ln (Nat.mul 10 yp)) (Nat.add (Nat.mul w (maxN a (Nat.add s (Nat.mul 9 A_OO)))) sh)
    | false =>
      let m0 := match ltN s a with | true => minN 10 (Nat.succ (Nat.div (Nat.sub a s) A_OO)) | false => 1
      let m1 := minN 10 (Nat.succ m0)
      leN (Nat.add ln (Nat.mul m0 yp)) (Nat.add (Nat.mul w (maxN a (Nat.add s (Nat.mul (Nat.sub m0 1) A_OO)))) sh) &&
      leN (Nat.add ln (Nat.mul m1 yp)) (Nat.add (Nat.mul w (maxN a (Nat.add s (Nat.mul (Nat.sub m1 1) A_OO)))) sh)
def cellChkAt (w shY yn ln sh i j hi : Nat) : Bool :=
  let a := ang2 i j; let s := Nat.add hi (h2 j)
  match cellChkM0 w shY yn ln sh a s with
  | true => true
  | false =>
    let p := match leN i j with | true => (phi4T.at i).at j | false => (phi4T.at j).at i
    chkLoop 11 (fun m => leN (Nat.add ln (Nat.mul yn m)) (Nat.add (Nat.add (Nat.mul w (phiVal m a s p)) (Nat.mul shY m)) sh))
def chkBoxArcGo : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, w, shY, yn, ln, sh, l1, u1, l2, u2 =>
    chkRange l1 u1 (fun i => let hi := h2 i; chkRange l2 u2 (fun j => cellChkAt w shY yn ln sh i j hi))
  | k + 1, w, shY, yn, ln, sh, l1, u1, l2, u2 =>
    let w1 := Nat.sub u1 l1; let w2 := Nat.sub u2 l2
    match leN (Nat.mul w1 w2) 6 with
    | true =>
      chkRange l1 u1 (fun i =>
        let hi := h2 i
        chkRange l2 u2 (fun j => cellChkAt w shY yn ln sh i j hi))
    | false =>
      match cellChkM0 w shY yn ln sh (boxAng2 l1 u1 l2 u2) (Nat.add (h2 l1) (h2 l2)) with
      | true => true
      | false =>
        match leN w2 w1 with
        | true =>
          let mid := Nat.div (Nat.add l1 u1) 2
          chkBoxArcGo k w shY yn ln sh l1 mid l2 u2 && chkBoxArcGo k w shY yn ln sh mid u1 l2 u2
        | false =>
          let mid := Nat.div (Nat.add l2 u2) 2
          chkBoxArcGo k w shY yn ln sh l1 u1 l2 mid && chkBoxArcGo k w shY yn ln sh l1 u1 mid u2
def chkBoxArc (w shY yn ln sh l1 u1 l2 u2 : Nat) : Bool :=
  chkBoxArcGo 8 w shY yn ln sh l1 u1 l2 u2
def chkBoxIB (l1 u1 l2 u2 bound : Nat) : Bool :=
  let w1 := Nat.sub u1 l1; let w2 := Nat.sub u2 l2
  match leN (Nat.mul w1 w2) 6 with
  | true => chkRange l1 u1 (fun i => chkRange l2 u2 (fun j => leN bound (ib2 i j)))
  | false =>
    match leN bound (Nat.add (Nat.add (Nat.mul 2 (boxAng2 l1 u1 l2 u2)) (b2 l1)) (b2 l2)) with
    | true => true
    | false => chkRange l1 u1 (fun i => chkRange l2 u2 (fun j => leN bound (ib2 i j)))
def chkArcsDual (b : Box2) (w shY sh : Nat) :
    List (Nat × Nat × List Nat) → List Nat → List Nat → Bool
  | [], [], [] => true
  | (a, bb, _) :: as, yn :: yns, ln :: lns =>
    let p1 := getB b a; let p2 := getB b bb
    chkBoxArc w shY yn ln sh p1.1 p1.2 p2.1 p2.2 && chkArcsDual b w shY sh as yns lns
  | _, _, _ => false
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (sumNat xs)
def colSumNat (j : Nat) : List (Nat × Nat × List Nat × List Nat) → Nat
  | [] => 0
  | (ti, _, yns, _) :: rest => Nat.add (getNatL yns (getArcOf ti j)) (colSumNat j rest)
def sumLPW : List (Nat × Nat × List Nat × List Nat) → Nat
  | [] => 0
  | (_, w, _, _) :: rest => Nat.add w (sumLPW rest)
def sumLPLn : List (Nat × Nat × List Nat × List Nat) → Nat
  | [] => 0
  | (_, _, _, lns) :: rest => Nat.add (sumNat lns) (sumLPLn rest)
def countLPArcs : List (Nat × Nat × List Nat × List Nat) → Nat
  | [] => 0
  | (_, _, _, lns) :: rest => Nat.add lns.length (countLPArcs rest)
def chkLPEntries (b : Box2) (shY shL : Nat) : List (Nat × Nat × List Nat × List Nat) → Bool
  | [] => true
  | (ti, w, yns, lns) :: rest =>
    ltN ti 26 && chkArcsDual b w shY shL (tArcsT.at ti) yns lns && chkLPEntries b shY shL rest
def chkLP (b : Box2) (c shY shL : Nat) (es : List (Nat × Nat × List Nat × List Nat)) : Bool :=
  let W := sumLPW es
  let nE := es.length
  let cShift := Nat.add c (Nat.mul nE shY)
  ltN 0 W &&
  leN cShift (colSumNat 0 es) && leN cShift (colSumNat 1 es) && leN cShift (colSumNat 2 es) &&
  leN cShift (colSumNat 3 es) && leN cShift (colSumNat 4 es) &&
  ltN (Nat.add (Nat.mul 360000 W) (Nat.mul (countLPArcs es) shL)) (Nat.add (Nat.mul 10 c) (sumLPLn es)) &&
  chkLPEntries b shY shL es
def pairIdx (a b : Nat) : Nat :=
  let i := minN a b; let j := maxN a b
  match i, j with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
  | 2, 3 => 7 | 2, 4 => 8
  | _, _ => 9
def sumArcM (m0 m1 m2 m3 m4 : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.add (match j with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | _ => m4) (sumArcM m0 m1 m2 m3 m4 js)
def evalCompiledArcs (m0 m1 m2 m3 m4 : Nat) :
    List (Nat × Nat × (Nat × Nat × Nat × Nat) × List Nat) → Nat
  | [] => 0
  | (a, s, p, js) :: rest =>
    Nat.add (phiVal (sumArcM m0 m1 m2 m3 m4 js) a s p) (evalCompiledArcs m0 m1 m2 m3 m4 rest)
def anyCompiled (m0 m1 m2 m3 m4 : Nat) :
    List (List (Nat × Nat × (Nat × Nat × Nat × Nat) × List Nat)) → Bool
  | [] => false
  | arcs :: rest =>
    ltN 360000 (evalCompiledArcs m0 m1 m2 m3 m4 arcs) || anyCompiled m0 m1 m2 m3 m4 rest
def unitCellPair (l0 l1 l2 l3 l4 a bb : Nat) : Nat × Nat × (Nat × Nat × Nat × Nat) :=
  let ia := match a with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | _ => l4
  let ib := match bb with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | _ => l4
  let p := match leN ia ib with | true => (phi4T.at ia).at ib | false => (phi4T.at ib).at ia
  (ang2 ia ib, Nat.add (h2 ia) (h2 ib), p)
def chkFullUnit (b : Box2) (ts : List Nat) : Bool :=
  let l0 := b.1; let l1 := b.2.2.1; let l2 := b.2.2.2.2.1
  let l3 := b.2.2.2.2.2.2.1; let l4 := b.2.2.2.2.2.2.2.2.1
  ts.all (fun ti => ltN ti 26) &&
  eqN b.2.1 (Nat.succ l0) && eqN b.2.2.2.1 (Nat.succ l1) && eqN b.2.2.2.2.2.1 (Nat.succ l2) &&
  eqN b.2.2.2.2.2.2.2.1 (Nat.succ l3) && eqN b.2.2.2.2.2.2.2.2.2 (Nat.succ l4) &&
  let c01 := unitCellPair l0 l1 l2 l3 l4 0 1; let c02 := unitCellPair l0 l1 l2 l3 l4 0 2
  let c03 := unitCellPair l0 l1 l2 l3 l4 0 3; let c04 := unitCellPair l0 l1 l2 l3 l4 0 4
  let c12 := unitCellPair l0 l1 l2 l3 l4 1 2; let c13 := unitCellPair l0 l1 l2 l3 l4 1 3
  let c14 := unitCellPair l0 l1 l2 l3 l4 1 4; let c23 := unitCellPair l0 l1 l2 l3 l4 2 3
  let c24 := unitCellPair l0 l1 l2 l3 l4 2 4; let c34 := unitCellPair l0 l1 l2 l3 l4 3 4
  let lookupPair (idx : Nat) := match idx with
    | 0 => c01 | 1 => c02 | 2 => c03 | 3 => c04
    | 4 => c12 | 5 => c13 | 6 => c14
    | 7 => c23 | 8 => c24 | _ => c34
  let compiled := ts.map (fun ti =>
    (tArcsT.at ti).map (fun arc =>
      let cell := lookupPair (pairIdx arc.1 arc.2.1)
      (cell.1, cell.2.1, cell.2.2, arc.2.2)))
  chkLoop 11 (fun m0 =>
    chkLoop (Nat.sub 11 m0) (fun m1 =>
      chkLoop (Nat.sub (Nat.sub 11 m0) m1) (fun m2 =>
        chkLoop (Nat.sub (Nat.sub (Nat.sub 11 m0) m1) m2) (fun m3 =>
          anyCompiled m0 m1 m2 m3 (Nat.sub (Nat.sub (Nat.sub (Nat.sub 10 m0) m1) m2) m3) compiled))))
def tightenLoGo (fuel lo minR : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | k + 1 => match leN (g2 (Nat.succ lo)) minR with | true => tightenLoGo k (Nat.succ lo) minR | false => lo
def tightenLo (lo u minR : Nat) : Nat :=
  tightenLoGo (Nat.sub u lo) lo minR
def tightenBox (b : Box2) : Box2 :=
  let l0 := b.1; let u0 := b.2.1
  let minR := maxN (g2 l0) (Nat.sub 2000000 (g2 u0))
  let l1 := maxN l0 (tightenLo b.2.2.1 b.2.2.2.1 minR)
  let l2 := maxN l0 (tightenLo b.2.2.2.2.1 b.2.2.2.2.2.1 minR)
  let l3 := maxN l0 (tightenLo b.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.1 minR)
  let l4 := maxN l0 (tightenLo b.2.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2.2 minR)
  let u1 := minN b.2.2.2.1 b.2.2.2.2.2.2.2.2.2
  let l4' := maxN l4 l1
  (l0, u0, l1, u1, l2, b.2.2.2.2.2.1, l3, b.2.2.2.2.2.2.2.1, l4', b.2.2.2.2.2.2.2.2.2)
def isEmptyBox (b : Box2) : Bool :=
  leN b.2.1 b.1 || leN b.2.2.2.1 b.2.2.1 || leN b.2.2.2.2.2.1 b.2.2.2.2.1 ||
  leN b.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1 || leN b.2.2.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2.2.1
def chkTree2 (b : Box2) : T2 → Bool
  | T2.E => isEmptyBox (tightenBox b)
  | T2.B =>
    let b' := tightenBox b
    isEmptyBox b' ||
    ltN 360000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 10 A_OO) (b2 b'.1)) (b2 b'.2.2.1)) (b2 b'.2.2.2.2.1)) (b2 b'.2.2.2.2.2.2.1)) (b2 b'.2.2.2.2.2.2.2.2.1))
  | T2.I =>
    let b' := tightenBox b
    isEmptyBox b' ||
    ltN 360000 (Nat.add (Nat.add (Nat.add (Nat.add (boxAng2 b'.1 b'.2.1 b'.2.2.1 b'.2.2.2.1) (boxAng2 b'.2.2.1 b'.2.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.1)) (boxAng2 b'.2.2.2.2.1 b'.2.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1)) (boxAng2 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2)) (boxAng2 b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2 b'.1 b'.2.1))
  | T2.J m e0 e1 e2 e3 e4 =>
    let b' := tightenBox b
    let f0 := Nat.mul m e0; let f1 := Nat.mul m e1; let f2 := Nat.mul m e2
    let f3 := Nat.mul m e3; let f4 := Nat.mul m e4
    isEmptyBox b' ||
    (ltN 1440000 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 20 A_OO) f0) f1) f2) f3) f4) &&
      chkBoxIB b'.1 b'.2.1 b'.2.2.1 b'.2.2.2.1 f0 &&
      chkBoxIB b'.2.2.1 b'.2.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.1 f1 &&
      chkBoxIB b'.2.2.2.2.1 b'.2.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1 f2 &&
      chkBoxIB b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2 f3 &&
      chkBoxIB b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2 b'.1 b'.2.1 f4)
  | T2.T m ti y ls =>
    let b' := tightenBox b
    let arcs := tArcsT.at ti
    let y' := Nat.mul m y
    let ls' := ls.map (Nat.mul m)
    isEmptyBox b' ||
    (ltN ti 26 && ltN 360000 (Nat.add (Nat.mul 10 y') (sumNat ls')) &&
      chkArcsDual b' 1 0 0 arcs (arcs.map (fun _ => y')) ls')
  | T2.P m c shY shL es =>
    let b' := tightenBox b
    isEmptyBox b' || chkLP b' (Nat.mul m c) (Nat.mul m shY) (Nat.mul m shL)
      (es.map (fun e => (e.1, e.2.1, e.2.2.1.map (Nat.mul m), e.2.2.2.map (Nat.mul m))))
  | T2.U ts =>
    let b' := tightenBox b
    isEmptyBox b' || chkFullUnit b' ts
  | T2.S k mid tl tr =>
    let b' := tightenBox b
    let p := getB b' k
    isEmptyBox b' ||
    (ltN p.1 mid && ltN mid p.2 &&
      chkTree2 (setB b' k p.1 mid) tl &&
      chkTree2 (setB b' k mid p.2) tr)
def chkSpMeta (b : Box2) (k mid : Nat) (bl br : Box2) : Bool :=
  let b' := tightenBox b
  let p := getB b' k
  !isEmptyBox b' && ltN p.1 mid && ltN mid p.2 &&
  (setB b' k p.1 mid == bl) && (setB b' k mid p.2 == br)
theorem chkTree2_sp_eq {b bl br : Box2} {k mid : Nat} {tl tr : T2}
    (hm : chkSpMeta b k mid bl br = true)
    (hl : chkTree2 bl tl = true) (hr : chkTree2 br tr = true) :
    chkTree2 b (T2.S k mid tl tr) = true := by
  simp only [chkSpMeta, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨⟨hne, h1⟩, h2⟩, hbl⟩, hbr⟩
  simp only [chkTree2, hne, Bool.false_or, Bool.and_eq_true, h1, h2, hbl, hbr, hl, hr, and_self]
theorem t_chkTArcs : chkTArcs = true := by decide
def decM (idx : Nat) : Nat :=
  match idx with
  | 0 => 10000 | 1 => 5000 | 2 => 2500 | 3 => 2000 | 4 => 1000 | 5 => 500 | 6 => 250
  | 7 => 200 | 8 => 100 | 9 => 50 | 10 => 25 | 11 => 10 | 12 => 5 | _ => 1
abbrev BSt := Nat × Nat × List Nat
def nextByte : BSt → Nat × BSt
  | (0, _, []) => (0, (0, 0, []))
  | (0, _, w :: ws) => (Nat.mod w 256, (63, Nat.div w 256, ws))
  | (r + 1, cur, ws) => (Nat.mod cur 256, (r, Nat.div cur 256, ws))
def nextInt (st : BSt) : Nat × BSt :=
  let p0 := nextByte st; let b := p0.1; let s0 := p0.2
  match ltN b 192 with
  | true => (b, s0)
  | false =>
    match ltN b 240 with
    | true => let p1 := nextByte s0; (Nat.add 192 (Nat.add (Nat.mul (Nat.sub b 192) 256) p1.1), p1.2)
    | false => match eqN b 240 with
      | true =>
        let p1 := nextByte s0; let p2 := nextByte p1.2
        (Nat.add (Nat.mul p1.1 256) p2.1, p2.2)
      | false =>
        let p1 := nextByte s0; let p2 := nextByte p1.2; let p3 := nextByte p2.2
        (Nat.add (Nat.mul (Nat.add (Nat.mul p1.1 256) p2.1) 256) p3.1, p3.2)
def takeNSt : Nat → BSt → List Nat × BSt
  | 0, st => ([], st)
  | n + 1, st => let p := nextInt st; let r := takeNSt n p.2; (p.1 :: r.1, r.2)
def decEntriesSt : Nat → BSt → List (Nat × Nat × List Nat × List Nat) × BSt
  | 0, st => ([], st)
  | n + 1, st =>
    let p0 := nextInt st; let p1 := nextInt p0.2
    let k := (tArcsT.at p0.1).length
    let r1 := takeNSt k p1.2
    let r2 := takeNSt k r1.2
    let r3 := decEntriesSt n r2.2
    ((p0.1, p1.1, r1.1, r2.1) :: r3.1, r3.2)
def decT2St : Nat → BSt → T2 × BSt
  | 0, st => (T2.E, st)
  | fuel + 1, st =>
    let pt := nextInt st; let tag := pt.1; let s0 := pt.2
    match tag with
    | 0 => (T2.E, s0)
    | 1 => (T2.B, s0)
    | 2 => (T2.I, s0)
    | 3 =>
      let p0 := nextInt s0; let p1 := nextInt p0.2; let p2 := nextInt p1.2
      let p3 := nextInt p2.2; let p4 := nextInt p3.2; let p5 := nextInt p4.2
      (T2.J (decM p0.1) p1.1 p2.1 p3.1 p4.1 p5.1, p5.2)
    | 4 =>
      let p0 := nextInt s0; let p1 := nextInt p0.2; let r := takeNSt 5 p1.2
      (T2.T (decM p0.1) 25 p1.1 r.1, r.2)
    | 5 =>
      let p0 := nextInt s0; let p1 := nextInt p0.2; let p2 := nextInt p1.2
      let r := takeNSt (tArcsT.at p1.1).length p2.2
      (T2.T (decM p0.1) p1.1 p2.1 r.1, r.2)
    | 6 =>
      let p0 := nextInt s0; let p1 := nextInt p0.2; let p2 := nextInt p1.2
      let p3 := nextInt p2.2; let p4 := nextInt p3.2
      let r := decEntriesSt p4.1 p4.2
      (T2.P (decM p0.1) p1.1 p2.1 p3.1 r.1, r.2)
    | 7 =>
      let p0 := nextInt s0; let r := takeNSt p0.1 p0.2
      (T2.U r.1, r.2)
    | 8 =>
      let p0 := nextInt s0; let p1 := nextInt p0.2; let p2 := nextInt p1.2
      let r := decEntriesSt p2.1 p2.2
      (T2.P (decM p0.1) p1.1 0 0 r.1, r.2)
    | s =>
      let code := Nat.sub s 16
      let p1 := decT2St fuel s0
      let p2 := decT2St fuel p1.2
      (T2.S (Nat.div code 35) (Nat.mod code 35) p1.1 p2.1, p2.2)
def decT2H (ws : List Nat) : T2 := (decT2St 36 (0, 0, ws)).1
def t2_0 : T2 := decT2H [0x2]
def t2_1 : T2 := decT2H [0x2]
def t2_2 : T2 := decT2H [0x802bc02148500a9682603128cc044c0d5c0e9c0f4c001430101010519021c00690406021402856202ba180070c070c078c078c089c00503188100021802815e,0xc443f0a090519026b04080214a5c175cd52d153c7b44eb6c116a1c001f1deb401f15d1202f1052f02f1ce4302f180cddfd445d580cd80cdaa4bf0190293d500,0x188b8562282c031665c027c033c0afc0c0c0]
def t2_3 : T2 := decT2H [0x316024102bc02148500bac032c06107127ec2dbc13ec349c346c316a71616170d1902390048c00406021402853f02ba180070c070c089c078c078c005031881,0x6f15250b11181eec52eb5c36f09d36f06737f05dc1b7c1a7c1c2c15dc117c31902ccc1010802bd2bc02ac06ac064c064c009060483a5c19cc1c1c1b0c1c0c106,0x68fbc130c106c0031209c5bec377c677c674c63099c02f2f300519025fc1070802142eb9a132c0]
def t2_4 : T2 := decT2H [0x2]
def t2_5 : T2 := decT2H [0x67c0b0c0a7c0bdc00a0704161119020711190207639ec19ec14cc23fc259c20508043e02bea1c19ec14cc23ac25bc20508041702bd023d02166402bc02140262,0xc38f06645f073e710dda15d6ecd48c818b5c8a9c848ca1fc68eca0e1a5e91c148c4c01903a0dd0008023e02170265bd8cc18cc11ac213c229c21708043d6ac0,0x9dc19ac126c215c237c2110804be67c067c0b0c0a3c0b1c00c07048017dac3dac30ac5e6c4fcc42d090465df37f0eccaaee72e47f084e5dc23cd483cc811c2c5,0xbbc64ac829c55fc341550ac1201814c203c2cdc278c1a5c2131e0bab1f0c19039dc304086bc06bc0b0c0aac0b6c00a07043ebe68c85ec87fca3aca98ca710a04,0xa0c48e89c5c111c018e4c3c2c3c9c40dc3f2c417393c49c02b631903f5c4010884c184c10ac2fec10bc21f08043e94c6e8c09bc498c82c3fc32bc11f1f1144c0,0x2bc862c155c6c5ca4230c467c12b00c011a6c0a2c8dbca9bc6]
def t2_6 : T2 := decT2H [0x90d0cfc926c1190205d10608161819020718190207409ec19ec159c23fc24cc20508046102be07c402c474c53ec574c50509041702bd026002164102bc021462,0x8026102170242bd8cc18cc129c213c21ac217080460e8c124cc7dcbefce77c67d04c1760e186cca01f145bf01f1c53002f1da1d02f1074702f1cfc989d041cf,0x90442ea38f006c6e9e7ff45f0b18fddcbcdac70c81100cb8638f00948f05de743dd8c4ab6cd58c818d0c60fc767c8f9c48cc82f094a22c13480c0190323de00,0x2f1e93302f137d529d763d6edd637d59ed219025ad702089dc19ac12ec215c22ec2110804be67c067c0b1c0a3c0b0c00c07048017dac3dac3fcc4e6c40ac52d,0x7dc47cc227c45008224dc0475a190313c501086bc06bc0b6c0aac0b0c00a070461be3ac012c39dc161c363c13137c06d2a18eac501f103c201f1a62702f1c01c,0x1d444cc04756190335c5010884c184c10bc2fec10ac21f08046101c99ec00bc740cb84d1c4c2c18d18c01157c163c800cb39c63fc4402284c102c0181ec393c3,0x242422182719022502080264024102bc027d14c5c881c07ac61fcb83adc4ddc16f12c01184c192c83acbc1c67fc46d448cc10cc01829c33fc3d6c341c2e9c333,0x6539c046c046c0ae021041c041c076c07a7ac0000000580001190246c0060802bb026542021602640241bc05171d170d0101030118f7c2d5c2b3c37bc305c418,0xc923c935cb25c441cb13151692c21001190293c90a0802bb01c0b64ec150c14fc18ec010107bc177c1f5c155c0f2c104060705c00409190253c1040802bb655e,0x78c0020604bd2b259e737336071035c032c078c0b27ec00202023f02081902750308024002be0280021502bd027f16644124c330c34ac884c97ec944c6021027,0x40e6c8dbc874cb03cb8ecb130a04be5cc35cc327d21fcc1fccb0c40510a9e0a9e08eeab5d98eea2f2f2fdec62f0719024ecc090802be801739c039c078c06cc0,0xc59bc56bc7f8c37dc7101210e5c0104dc019024ac20008bbc5bdc573de98d397d34ec74f10a439f06939f0e649f04ceec44af06e6b6bf5cb6b79190202d40508,0xc01902d7c100080bc00bc024c3d7c1d7c150c009c0106dc66dc65dc807c55dc80f0f0fd6c00f6bc01902e6c1000840be57c031c055c33ac23ac2a6c027c010a4,0x8dc00b10cec5cdc594c752c498c7222322e8c01e0e190234c2050810190207634018c001c030c3b7c1b6c120c0bf1096c698c670c805c582c8242223f7c02075,0x9bc19bc13fc211c240c20e08047f1693c3f9c236cfffca00cbd9c424c010e4d8e4d8fcdfa4d21ee05b5b5bc1c55a50c0190259cb020824c050c03cc316c213c2,0xbd7ecaacc1f4c6fccd1847c548c20d2f114ec1d8ca86cd4ac7cdc59299b3c2331875658c367b050d072c0d021903e6c5040821c905c94fcbe5cad0cb090a04bd,0x2dc084cd24c018b936f012ca18e60245f0762ddca3cc6320c01101cbbbcaadcdc7c8d4cd12351184c1273019032bdd04081719c419c448c511c54cc50e090465,0x2ccf7321c068c737c01802dc2fc59dd289e34b88ce04c72d2dc01131c14dc099c10fc171c105770a461910190372cf03084096c7f136f04d43f082e5a3dc09c0,0xc08ec0e7c040c0e3c00a0a0a540a0e19029a020880176560717dc057c057c0a01110d2c0d2c02cc12dc037c10505067d050d19025cc00308b9c3f6dcf3e24ed3,0xc212c21fc214080440be3c4927c0b4b55d0b10dbc0dbc043c17fc03bc11311116a120e190206c003089dc19ac130c214c22ec2110804be2e3abf9090470b108e,0xf5c051c00ac0360e580318a4d5fbd4d8d9e5cdb7dba55fc083c0fdc5893019032fcd050817181902071819020740f0c3f0c316c5dfc407c527090497c197c12a,0xd0dbd493cb06c9bab938c42618b7d053c379caf3d471bcc87ac46e25117b7a978996000102060301190377c90508be28c388c43fcedccbdecb1bc631101453c0,0x11c23fc20e08047f16645bc260c323cabec8c2c8a5c425102d634ec0af824f133e0218abcf7fcfcad22bca73d309c02ac066c056c4b9241903f9c905084ac2c6,0xe090442bdd3c144c131c7e7c5e7c5d6c242c010a3ca84ca68cdb5c6accd4a4c4b9cc24b32c0190231c60108b2c1aec14cc223c251c2050804bd9bc19bc140c2,0xc1dcc627cd3176c581c26f31c01191c14eca16cd73c620c51f1c54c224c01838c0c1c01ec10ac116c149040503081f190397c501081719c419c44cc511c548c5,0x4ef0393ff09ec047c039e035c0181677f088d18452f09b92f0aec0463ff06fde90c036c01196c38cc393c368c359c410156c922e091903b740f0050863d8ca04,0x970d19028bc70708421bc0ba87c16ac16ac192c02a101e0d1b350a18100402111ec23cc2f9c209c1c6c21a0b0c2cc01e1f19038cc1020873d7b776f02595f05a,0xbe73557dc055c055c09c1510ffc0fdc063c15fc06ec11313138d1313190268c002081753c2b1c108c9f4c6f2c640c30c1026ce29ce94d1e7c906d2a29f9f8ec3,0x2b07190278c10508dbdb45c4bcd354e18ec051cf51c72bc119117dc569da5fe13ed009ceab8999c7171855c09ac1cec16bc11ec2b5112f611502190309d00708,0xaec12ec5cac5c9c59cc37f1009c6fbc59bc7d5c2c1c73d3f40abc13e49190207c602081624c0aa93c14ec14ec16ec008106dc26dc218c345c129c32b2b2b4ac0,0x61c21cc3afc002c31b131370c0202119030001c4c20206b7c0b7c045c318c318c39dc1031019c41ac436c505c248c50e0d0dc8c00e02190225c3080842bdacc1,0x636329c03ac03ac0a413103fc041c07dc07f7dc00d0c0c620c0b190246c0020899c080c034c2a7c2a8c295c142100f09191f060c0300011151c2]
def t2_7 : T2 := T2.S 1 12 t2_5 t2_6
def t2_8 : T2 := T2.S 4 30 t2_4 t2_7
def t2_9 : T2 := decT2H [0x0]
def t2_10 : T2 := T2.S 0 8 t2_8 t2_9
def t2_11 : T2 := decT2H [0x23c316c41ac4e6c13dc0a7a501186ce297e0c5e1cbe1fae746c0eac15dc25ac24cc00719026000e7c20906021402850262023f]
def t2_12 : T2 := decT2H [0x2bc119027e0208bc02148500c3c2e9c17cc00512cbc53dc433c76bc76ec73de6c0393a3a071902180022c2060602bc0214e3c3d7c314c514c517c52409048562,0xcac1ca11cb2c5c572a2a01c0190205015901063d2ec02ac064c064c071c008060416641f24c018c075001709164131f083ef6b39f0293af0663df00e7f690a09,0x111902078263a3c899c824cb0fcb5ccb2c0a043ea0c19ec139c22ec240c20b0804beadc899c824cbf8ca67cb2c0a041702bd8300596b310004071653c80dc83c,0xc4c00a07043d1619687a7c3a11100f0118a4c076c0a1c09ec000c10b3536370b03190245050862c061c0a9c0a4c0a3c00f070411190207827473918f8e060504,0xe5c0b7c10963635d090219028206081b1bc067c035c08011061d0118bce3b8e2e4ea70eaf6ed66c0d9c0e0c0c9c066c0271902e6c00608836ac064c0a7c0acc0,0x4717110116bdc088c09bc00fc11ec10c3d430c0c0319021a00530506d0c3cbc3d5c4d5c4f7c437090402bd833d290bc02dc023c079272126011825c1b1c0d9c0,0x929435ec1670ac01903573ff0010819c413c433c51dc559c50e09046619c413c427c51cc566c50e09043eacd773d7e3dc7bdc4ade360b04170265bd8300798f,0xa8c0b1c00c0704176520cd1874f0c98df0ce50f0413ef00fc1f3c076deafc818be73f0ded83b51f01d93f04dc0623df045ddb18ec8111ec9f1c8decafec6b1ca,0xf0378bf0b089f0ea91f080c285c383c348c380c217c3190298c30308be17f9d5e2d557dbebda0cdb6cc00b0497c195c123c218c225c2140804be67c064c0adc0,0xc248c1363932c04f185dc14dc1c7c1ecc0c9c118211e87202e190388c101088ac185c109c204c21dc21c08043e3039c1a4c125c158c013155011183c74f03372,0x8c4305060604181b3af0a039f03f46f0c245f08e48f029c167c166c166c129c130c119026cc103083ebebdc21ec023c2b0c32831c10fc0204c1187cbc28dc30b,0xe8c6c8eddd9e35f056c004d620ca95fac01119c5dde99633f0c3dee4d6dec00dc1b7ca0bc118c1c84dc8abca10c6e7c9146b3eb7c1956319030dd8020801758d,0xae115ec3a5e73b32f099e175d6a5c130c1f2c8b4189ce0fedf4ee656dbf5e7c7c034c1aac101c70bc192190309da040884c182c109c204c20bc21f0804663ef3,0xf09b78f0964cf05639f019c5d4c5f0dafdc018c4ddf0dcf1e426d667e147c0f9c03ec05fc7a5c1841903203ef00408bde634c985e08c31f057c1b0d598c80bc1,0x2805050319024404081401394541280e0b0d0318a58c949817c0061d201e030719022b02084d61f022d6cc48f0487df008c38e36f092d9a5c1e7c011f0cd0364,0x2d53c078c006c0534103168cc10cc1eac009c21cc2178a9c17170519021dc00508155d5b3f1a1c0216b6888d19c031c0052a]
def t2_13 : T2 := decT2H [0xc1fec1f4c1f9c106590606061219027a03080283606bc065c0b5c0b0c0bac00907041641b5c1b4c140c229c23ac2070804bcabc19cc1b1c1a2c1d7c106031485,0x990718fc40f03b3df00a4ff0774bf05954f049c6c240c189c24944190222c30608a0c19bc14dc23cc252c206080440026102be1702bd830bb37421071260c108,0x150804181902078240b1c8a7c876cb2bcb5ecb1e0a049fc19dc158c246c24fc20408044061a5c1a3c14dc238c249c2060804be98c08ec55bc27fc6d9c25c22c1,0xd9c705f14f7c05f1632507f162cac9ccf0038ef012caf062ca8e3af01902a70d01f102088ec18cc12fc21ac21fc215080418190207828ec18cc12fc21ec21cc2,0x34c257c20608044202bd83f7c3dfc32cc50bc53ec51c090460160947f07c9901f10efef039d501f1850201f1de40f0a57ff09643f0d2d218b98d05f17cbe04f1,0x6e0a0402bd83608b4ec13cc095c181c04fbb51011844c631c598c6dbc51ac83868c0bb65c036031902b6c0080893c18bc11ec20bc22fc2160804a3c19bc14dc2,0x60160cf1a9070cf1bb250cf1d175f006d401f1dd75f0cf75f0c575f00b19020ac800fe8202f10d0619c40bc456c527c534c50e0904bd61c857c88eca6aca85ca,0x4bc22ec240c207080443acc1a9c14fc22ec23ac207080461b0c1aac14dc22bc244c2060804170242bd83007c0903f1390d02f12faff00412a1d709f1806008f1,0xcb390a04174248dcc0c259d3ebe25bb1cefec65d0c1183c516dc71e399d3bcce7471dec60c1892c1aac148c217c124c214060890120119032acf0808acc1a9c1,0xc1188bbc01f1e7b201f1e31902f16b1202f14b2f02f158d044d848d5f2d758d0764bf0190225d900082fc02ec068c063c06ac0080604bea0c88cc816cbcfca39,0x1902078266c063c0a9c0a4c0b1c00d07044365c062c0a8c0a2c0acc00e070461e6d6b1d688dc95db94dca90b04be17a8c29bcefbc852d10dc821c01dc373c0ea,0x76c9a66c91c3ccc01860c8b2c8dcca85c64fca5700396fc16c04c0190300026bca01069fc895c8e3ca93cac3ca4f0a0461be65c062c0adc09fc0acc00e070418,0xcc99cc6bcf9fcaaecfbcbf0fc067c203c0941903ecc9020828c027c05dc05cc061c00c0604436159d2d8c123cef1d6acccc9f1c391d9c01181c3b3d1c5d61ece,0xc411c018a1c598c5eac623c42ec74f525df5c0484619038ecb020838cfebc0bdccf2d21ac04fc804c314c0b01133c323cfefd2c1cc56c81fc00fc002c3b018a4,0xc19bc280c295c22785272727031902ac06087cc18dc110c2f9c10ac21f0804bdecd208c27cce82d782c0a8cabdc487c01dc011e4c393d2c8d7d2cd00ca94895c,0xc1dac1e8c1126212121212190213008a0306bc10a315c015c067160b0b1f186bca9dc9e0cbe0cb98cd4899a4a44815c11902af0008140c0bc085270112f1c191,0x643b190249c20308f0c5f836f0ffe8ddd220121563f0b14af02b78f0597af0927af0ecc210d9ecc2ecc2ecc22b1902abec0808410004c07828071272c124c1da,0xbaccc2e5c17ec02912c7c559c437c737c766c7640bc16464]
def t2_14 : T2 := decT2H [0xd16ad5cbd41ad778b0ada778271902b10508640d23c08ec037c0961c002b0b1843d133d0a9d3a7d3d4d67427c043c021c06ebd190200023fc002064102bc1485,0xb4cc2ac7abc59ca879c239c01867ca7cc1f5c5c0cd4646c5a5c2382ac0110fc0b134c00dc01dc00513071714111903f5c501082a7892813901040a0118d3d106,0xcb1e0a04bb4230c0c3c043a4430401119e3cf0533df0c649f0cf46f0354af07b1a1a7bba311902be07088202660240021702bb0265830216026441bc9cc15fca,0x23c1190259c003088202430263021702bb02428302166411647773411310110118c0c083c0a1c09fc018c1012e33310103190241050811c923c90acbbbca5e,0x1502bb02650242831627c031c05ac051c05cc00d060472798e878d0705046800c0cac1fbc059c0b109611118b33cf0d63bf01a48f04f45f04049f0006850c0b8,0x6b390e0814011839c103c12dc134c1acc10833392d08041902410508786d14c067c069c020c0121012c015c041c06444c00906064f090719026fc00308024302,0xc4f3c122c424232261c02311190257c2040802bb658c97d0c0d1c0d1c03fc03d101bc11bc17ec148c08bc10d0d0d9f0d271902dec0010802bb02654283266e87,0x66c466c4bfc2021010c40fc411c582c11ac51b1b1901c11b0119027fc409085cc45ac439c5fac446c5050904bb5dc047c009c234c235c236c117103dc33ec328,0xc20b08044036c032c071c068c078c0040604be021502bd831664411f8da2845b1a19250718fbc09cc0cac0d3c05bc10a4b4c400a1219026502082ac12ac1cbc3,0x582c100f0d031810c0b009c004c04fc00724212304071902300308292399707035221038c034c076c0b87dc005050540052919027500089ec196c139c228c24f,0xc292c01dc010e7c5d9c587c73cc49ac7212020e9c02157c019023ac20008a3c19ec139c228c243c20b080440be177fd764d74ddd7ddc82dd450b04bd83194a53,0x6bc6494342a7c0457f190262c10108c8c0c8c0cbc62dc42dc43ac1bf10eccdcdcdf0d1a1cb2ed22829295dc22975c0190255c4010863403bc017c030c31ac21a,0x2ab07088278c134c171c720c51cc501c225c0101bccfacb94cfeac8cbcf262d2985c2254fc0190245c5010863a1b425c21dc120c1bd49100ec509c565c60cc4,0x86340be581ac034c034c07019201e01180fc2b4c135c21ec2edc21267585a070319027706083e3e11c0a4a45601106bc06ac0bac013c0bbc008070755070119,0x9405108cc28ac25ec3ddc15dc31715150ac0140719029dc005088ec090c045c684c383c3b9c08bc0101fcf12cf19d336cd24d3514e4d57c24cddc11902d0c300,0xc182c115c204c2fec11f08041019020782634048c2ebc13ccb06c804c862c31110cfd4bdd4bfd9f7cff1d9b4afae97c4aa171902b0c80608667716c189c089c0,0x2323e0c1230b190204c4060863fac041c1eac6b3c4b3c4c0c1e7c01017a60dc0885d0406271c184bcce6cb1fcf38c918d0136c6a7cc21265c1190322c5000884,0x1902210408535370c020c020c06b221028c127c1a7c1afc0a7c10d0d0d810d2919022cc0010882f9c0bdc0bdc5e1c3e1c365c10910a0c996c97ccc2cc78ecc23,0xf19039a3ff00508bd83161e67726a3c12131701189ac070c095c09dc0e7c0113b3a36120319024d05081235373a1e070a090118b49cbab426c0031a17180303,0x356d003085376f060d50b4cf02897f02ca93df03edf172fc01114d14376f05190f04152f06e3ff016c109c130de36c018afc675c6f2c7adc67bc8001d29ae17,0x504f030d190274030873db69c5d2d127e33dc0ceceb0c70fc032c01100c465dbbce1b6d250cfb9c0b8c0c1c739c0184cc03dc078c045c004c009111126380919,0xc93fc1cac60dcc14a9c4b4c11512c01156c230c201c3f7c116c30b1e128a0c40190331c5010865bd831b9e01c0bc742d24250718ccc06ec08dc089c046c1054f,0x9af7c53bc018c6d6f3c301cf47dd20a4cb82c50b30c01121c08c45c02fc040c0022c08100b09190345cc02084017eac0a0c913ccbdc612c56a7734c222c01877,0xe9bfd73ed25cc055c0b4c825185fe1a6c6e7d44fea5b2cd1f4c84a231134c29dc125c275c2f0c20054562d0c031903000682d20606f0c232d739dc62cf2fcc78,0x8a5c11ecf33d2d8ca06c87e13c08ac322185dce7dc2feca52d21632c793c2101f110dc445c30dc59cc246c514782189c0100a190326c805086640d7c5c3e19e,0x6067d0511190274c00208b9c4a7e276eaedd64cd2a4a334c925185ee201c7bfd796eb2fccd134c82224112fc115c17bc1e9c083c1061316591302190381d206,0xc38d815ec11018587af06576f0dd92f04355f0329bf0a5c121c542c5fae193c145c01903da3ff0050865667a83c06fc06ec0b71710e3c0e2c03fc143c04fc106,0xf087cc44e6c146f088c1eadec6cf5ac136c0117a1f7c691600300d162e02190301e204081704d1c7d5d84df06639f06c39f06cda1fc0101dc023c6dac780c46a,0xc240c01828cab5c175c612cd392ec56bc22826c011a3490dc0839c08350528160e190315c6010840be34c91739f0a745f0c8e4b9df27c24cc265d13cc018c038,0xc00d14113f945019031de200084cc1d3c19bc5d9c4c0c475c26d10cbc7a9c76fc9a1c4dfc9445761e4c13e5b190217c5020849c1a3cadfcc4dc7d7c5b322c0c3,0x679c01161717010219022204084dc98837f0d343f03be53fdfa3c2a4c29dd0f2c8187037f0adcc25e4d344f012c2a8de83d08ec1c6c8111cc113c185c119c100,0xccb5c648c01083d536d5feda93cd90db838383eac5832cc019025fcd020883ef52efae3bf01739f0a83cf000c00c04bd831664092e3534210c0b0b0118796169,0xc071c067c076c00406041742bd83005ac19fc167c19dc0786b86011886c671c51ac631c65ac83b6ec069c04fc0380319024600d4c008068ec46bc345cfdcccdc,0xd0c265c2dcc23ac012183e183e1903d941f001081727247e69693a0810abab15c07016c003030332030719026c020819c413c44ac519c548c50e09046336c035,0x700020c0205190384c00108436350d80d76f0b992f0994ff07f3ff04cc144c1a2dfe0c8183378f06dd17f4ef02393f0a0c0bd3ff07ae082c1eac81160c02ec2,0xe220c639c01110c549cb74cebdc98acd8ac22b175ec1701919039941f0050891c15dd1c015c2087bc0a40d30117a82c115c2e1c076c00907942f18313e49334a,0x118ac7aec7c7c9a1c46cc944322ec6c15059190322c5020800d7fa6cf03488f0c74cf04f3af09bc095c06adb22c0184573f07ed1054cf04d89f055c32d40f091,0xf008081730c0ba63c2c1c1c1c18ec06110fdc3f8c316c597c235c52f2f2fa2c02f671902f0c101084272c10cc153c5d1c4d3c48ac26c10321a35590d21120203,0xc397f01b1a01f12fcb6680f09846f072cb6411c935f0aee0f0931201f15799f0417ff044ca15ca5744f063188cc3ddc38dc4d3c333c559254da417021903888b,0x1190304cd0608d6c1a8ca84cdc4c684c54e459cc226c118d6ca3ec139c779cd83c2c5a9c28c39c11125362c2b430a01090c0109190310c60008bedbe1f0aee7,0x93c0e6c0143d3d3715031902510508ead544c3ebcde2da78c025cc90c699c0191177c443d5d8dacbcea1cb18c0ba8ac51818a921c00ec00dc05cc02c10252f0d,0x890ce92cedee4e4e8e3e807dbdfcb1095e805e87c32f0dbd3ea33f097c098c098c074ce97c029c619023bea0008831620656f5f3e14141b011894c06ec08cc0,0x5bc602083c3ca1a5a56a0510b8b820c06325c00303033e03031902a8040842bd832fa801c0a67128242e0718cec070c08dc08fc035c1034e5048080d19027403,0x53c609cf19c01fc021c013c419c01d1902eacb0508dec1bbc1fec402c601c6efc38310381e5199233f210105112cc562c5bbc607c24fc6361b1b8cc15a401903,0x3f710114151401071902220108141e576d593f1b151d01182bc0bf09c00fc064c0092e332c09021902480508f4c3fac317ca11cb0ecb18c72e1009ccfdcbedce,0x16abb4a87e3632381318adc05dc059c065c009c10e5558520c1f19028a0108072d2f2b210e0d0f0518563f3d]
def t2_15 : T2 := T2.S 2 12 t2_13 t2_14
def t2_16 : T2 := T2.S 1 12 t2_12 t2_15
def t2_17 : T2 := T2.S 4 30 t2_11 t2_16
def t2_18 : T2 := decT2H [0xc026c124c114c18ec02f190247c105081c0080808f8b8f040504021a02b8026402411c85b7c1b7c10fc20fc2ffc114080462b7c1b7c1fac10fc214c21408043f,0x78787f7f800a050433a1c0b2c092c0b9222434031844d542d593d6b3d67ed890]
def t2_19 : T2 := decT2H [0x6050463c061c0adc0adc0a9c00d0704abc8abc873cb45cb73cb1a0a048330c02fc077c077c077c0030604609bc197c142c24dc254c20608043d1a02bc1c8562,0x6ec072c003060464bc1c85003ffec08dc09805126ec2afc124c33dc33ac32216c0212122071902aec0050833c033c061c06ac06ac0070604bc1c007373909090,0xc139c239c245c20b0804833d1a6439393f3f3f060404073a45411f050305011879c05fc07dc07fc0c4c0041d1f1e040519022204080283023d1a3bc03bc06ec0,0x3eb8c8b8c824cbf8ca3dcb2c0a04be35c035c071c06cc074c0040604bd834448c074c09a26270116c1c248c2bbc2b4c3c6c31184841111031902aa070896c196,0x42f04ec2a4c0a4c03fc2dec117c119027dc20308b9c2997fc3e4c12536c133b62611e8e8baeac337f0e533f0b934f097c1858589c106c10ec11902bbc1020863,0xc05ac059c00d060411190207821937374443420504047473918f8e0605041119020782196384c2ba2bc3f0c12f19c13e9f1d110235f0ad36f04045f08e41f01e,0xc22dc248c20a0804bd833d1a33333a3a36090404196c7a7a3a0d10100118a2c072c0a4c0a1c0ffc00b3935360b0319024505083535403f3c07040427c026c05f,0x90404c5c3c2c3c3c4c3c4d4c44009041926c026c05cc05cc05bc00d060466e6c3e6c3ebc4ebc408c52c0904be27c027c05fc05fc05ec00c060465a6c1a6c12d,0x1935c035c06ec06cc075c0040604663e73c073c0bbc0b6c0c1c005070465bd8315485f301109031610c0b1b345c04ec005232b040407190234030833333a3a35,0x413af0473cf000c00c04661c1c20201f0303040947635e34130c0e1018aac088c0acc0a7c0ffc006262d2e093b190239000813c413c427c516c555c511090482,0x60dbb1e168d340ce605e72c629c0182cdb72c50ad3a5e25523ce7bc63d27c0119ac378c36dc4acc26ec40d1f2135c026241903a2ce0308821952ef52ef163bf0,0x9c20ac21e08043e93c193c11fc214c21ec2160804be653838403f3f06040410344e47240f070a061838c01ec035c037c07ac0021a1f1c02141902260108a1c2,0x7ad80408821969c069c0adc0abc0b1c00b0704663ebe34343d3c3908040406e2f093e1f05c1701f1221301f1241301f1c1cb0d0411190207821983c183c10fc2,0x286060822e829c9f1e00d33f0a2c0ccd588c88ec0af1141c351e8ea33f080e2ded5b1c09de7c7b01840e239e268e86edd73ea7ac07ec051c18ec68ec0961903,0xa18e2c490c413c6dbc375c626573988c019061903a8c406086635353c3c38080404320ac03fc02fc076251a2101180cc2b8c103c20bc2cbc219636c65130319,0x8ecc02c74ac5716956c22f18e3c0dfc026c160c01fc10c101a781b071903aec50408d3c73dc1dbc512ca1adcc353c12509116dc04fc838ca17c76ac477934ec1,0x53f01238f0f04ff0e5c213c3cbc1f6ce48c365c01903c235f004088219c0c3c0c3cbc4c0c4c2c4420904663efec9dbc122c7c6cc582dc521c2492e11c5c01aca,0x70c119464b45111319025d02088e4ff0a6d33743f07862f0a7c39aec32d248c3a0c01198c7f34ff0775ff0ca43f0f8ecd5c31dc55bd2a3c0183e42f0e741f062,0x117565c21bc3f6c10ec12f31bc46180ec2fec1a7c2aec160c2252f2da3403e190356c101086633333a3a3509040414768e814c18151b0618f6c0c4c0f2c0fac0,0xa9cafdc4b61ec01133c2c0d304d883ce10cb7fc0a2c033c525c01897c391c3ccc483c210c44a4d2c86c07031190335cc02084bc200c0d2c157c325f8c0b70843,0x7ec019020cca02081c0032323737330a04040012c02ec028c0872a2629011808c2a7c1dbc1e1c1b1c21e7b7f7c1e0319020b00a5060684d375c41bcee1d820c0,0x70c156cc1ecca1c82ec350c3b616f0db1bd676d622e2c3e2abc01fc6fcc5abc0abc0]
def t2_20 : T2 := decT2H [0x50a5c019033dc3010896c196c145c239c239c20b080483601a4139393f3f3f0604047479908b8d060504028302601a3bc03bc072c06ec06ec003060441bc1c85,0x61b8c8b8c83dcbf8ca24cb2c0a04be35c035c074c06cc071c0040604bd8363d8c4edc260c08e120c0a020f000205000115efcf4acdb1d481d475d4501cc24b4b,0x82d404da9bd9feda9077c036c069c09018c1190288c00108550cc194c07bc147c01b651b0218ebd4fed38bd90cd915db3c69c01ec068c03c17190283c0060840,0x4048dc18cc12fc21ac21fc215080418190207821937374243440504048dc18cc12fc21ec21bc2150804181902078219404584c00cc0b5c0b811521f1c1829d5,0xb498f026c0f0cfb2f013e3f082c24bdb1bd0ffd882c22ace1902f6e001088bc87bc8c7ca9eca9dca590a04bea4c1a1c138c22ec239c20b0804bd35353c3f4007,0xbe27c027c05ec05fc05fc00c060442a6c1a6c148c22dc22dc20a0804bd83601a3333363a3a090404eac84932f0d3d75e37f0b4ddebc41bd037c7dec31889b2f0,0x95309090913190206006e0306bd3333353a3a090404dad5ced5fcdacfdaf1da80c00b041926c026c05bc05cc05cc00d060443e6c3e6c308c5ebc4ebc42c0904,0x6bf0ee66f0417df0677af0a782f0a6c3c7c70fc6c1c7a1c35ed119024cc8000884be83c17fc106c20fc20fc21e08044200a4651b06128ec140c123c20fc20fc2,0x81980c17ec101c205c205c2210804438400a267250312ebc0a9c04ac146c144c1125412121307190210007904062bc16dc7e4c307c9ebc3867ec18daac01806,0x1d111902a103083333353a3a090404c0c1a0c738c796c950c45fc0c8c018c00218ef67f07f63f09874f04976f05d7ff005c5f6c88cc83ec904c517190214ca09,0xe2c86dcbefca11cb210a041935c035c075c06cc06ec0040604436173c073c0c1c0b6c0bbc005070442bd831700c0853208122ac1d0c094c196c194c11c731c1c,0x3ff0c9c091c016dfd1c818b8c3bcc32fc474c2a7c4120e4b68c01b5d1903fc40f001081952ef52ef473cf0413af0163bf000c00c04431c1c1f2020030304e8c8,0xfc21e08046193c193c11ec214c21fc2160804be4238383f3f400604045076f050cdd851f0e390f00bc1653ff03fdf0ec1dbc81190d90776f03095f09351f01f,0xcd25c2c4c41903a533f001081969c069c0b1c0abc0adc00b07044361be3434393c3d08040429c028c064c05dc062c00b060418190207821983c183c10ac209c2,0xf02dc70146f04567f037c25dedb3d1aac13ec6119bd39453f04069f08b45f096ed59c2d1c12bd246c618d341f09941f0ce4ff0c637f07b4ff099c1b6c137c287,0xe4c2844ac2bfc32747c117c0254f110bc0b4c27ac304c228c11d2214c04a185ac178c122c208c1d5c11f0c0483222f19036dc10108433535383c3c0804047853,0x4361f7d906c301d309e0dfc0b6ce25c7e0c02fc011aac576d9a1e02cd2c8cd36c0a887c621c0185cc396c338c442c247c440004779c040241903000f78cf0306,0x114fc9e0e61931f0bfe0c2d545c12ac192c812c61886e0b2e0eee7aadb76e82ac10fc12ac11cc7f5c006c51903f8d900088219c0c3c0c3c2c4c0c4cbc4420904,0x33353a3a09040465a7c0d3c0ebc020c037302e1118b5c60fc64fc6e7c668c87058c060c061c06f5319028fc002083de762c332e1deef8cc124d6cbc8c1c130c6,0x21cc05085ecfa2c10cccd6d22dc077c88cc34dc0b311d3c2aeceefd128cdfac7aa11c065c2a9180acd3fcd58d190cb8bd0af7a4e2dc29098190396c902084333,0x3d19020300840106bd67d353c264ce19d878c0cbca06c55ac02d1164c416d34ad8eccd91ca5dc013c0f6c42c1813c43fc494c4fac2f0c4593d84a6c0760b1903,0x1866e099dbdee0f9dcd9e7f4c08ec58ec318c6f4c0aec01902dcc7020883c17fc112c204c20fc21e08044200975e190e12fdc1cdc1b1c295c2a1c2266b262626,0xc7050887410fc3c03fc056131244c4c2c348c548c548c54e37c04e4e4e3819028dc00208bc1c0032323337370a040421c2a0c95fc39bcb28c68fc18ec305c186,0xe534324011272538d8f8f062405050501190248050865c1fac9fdc6a6c21e12646a30770d0e2c0d01154ad3c9ce6cd872d82dd80ac06ec4afac0ac02c1903d4,0x9122fc0b566c066c066c014511414140b19028c02080a0a0b0b0b0201049cc8c2d7c16dc00212ffc58dc486c773c794c75803c15859580319022fc208081a87,0x1f98783f]
def t2_21 : T2 := decT2H [0x225c20408663b3b44434604040437c937c932cbf3ca8acb0a0a041902664002bb0265831a1c1c202020030304b4c1b4c136c22cc241c20708041a6441bc1c85,0x404f1c814c9ecca9dca31cb2d0a041119020782191dc246c055c3e3c434c0a3c103c0161311ea74f0c877f0b390f0aa89f0878df031c1828263c10fc221c119,0xdd7edc3ddd1a0b041902436302bb0242831a6439393f3e410604041f758d7f3a0a050b0118acc17dc1b7c1b9c139c20b3b403a0b0519024505083b3b44424604,0xc436ca3dc7fbc365c116a0c0b61802f0f0d4eaf07f1b01f1a61301f1ed2101f13fc0d6c2e4c49ac33fc012d21902fac40108433b3b46434404040429d829d8d1,0x414141c4ce41e6c61902b9e600086542831a3939413e3f06040421c02ec054c04bc053c01006043b3b46424404040472798e878c07050418190207821996c01a,0x658c97d5c0d9c0d9c044c01f101ac11ac178c13fc082c10707089c07131902e0c0020802bb87cb87cb13e978e678e635d722cb10eaefeaef163bf0fbd9163bf0,0xcd10a9e3a7e3e9e934ceebe947484882cc47dec4190272ed0008bba99d13c10ec10ec161c007108ac18ac113c298c009c21c1c1c09c01c0519022ac1050802bb,0x21c10ac1f1c034021902fec109085ec45ec43dcadfccdfcc0ac93510fac9fcc925ccf4c325cc29282a3ec32a16190207cd0508e2cee2ce16e42bed2bed31e02a,0x836190339c50108a6c1a6c13bc22ac23cc20a080440bd831a644139393f3d3f0604041ec0edc244c3eac2cdc11dc035c04dc00118e7c84dc688c767c7deca32,0xf03dc772c01902c80101f108086340bef6c9e3c016c780cc2cffc4f9c1321fc01127c1f2c984cc54c700c52e30dac11fc018d3c1d3c179c22bc17dc20d0d0aa6,0xc628262693c0263b190284c10208084df0044df07b8001f1cbf9f0cdf9f0d063f002c01096d902f199d902f1329d03f1625d02f12c9d03f13ec73bc73bc7f89d,0x2078219634028c1e5c0f3c699c498c494c15310efccefcc30d0d5c94bd06a6a67abc266751902ffc403089cb841c25ec15ec134c02910c8c4cac429c6abc31f,0xc022c00b2c4f44183f41f06640f05651f07a32f00b53f06dc046c122c1c8cf6ac026ca1903e8dc0008373744434405040482c181c113c202c2fac12008041019,0xc001084dc104c114c7d8c4d8c4d5c119c0105fcc60ccc3cf7ac9dacf5a59599cc2595bc0190231c5010863f6c763c9bfe5dcdadada12cc9ec71036d3c0dac0ab,0xa0b0b0b02010409302b32210b0e0d0118af97b0ac19c0071e1b1c070319022804085d5d7bc03ac03ac0842610f8c0f7c06dc174c06dc10b0c0b800b25190244,0xc8f584f0631882da01f13f5ff07e4901f1d24c02f161c77cfef0ae80f0b1c76311f4c736c7b2ca9dc6dcca9b3ac05d7fc144021903bb0701f1090865bd831a0a,0xd2c11b1b90c03218f9c342c074c22ac50fc5c18ec00e311118171a181c0001020301011903e1c102086640ce48f012da01f1bd4802f1f04001f106fff099c734,0xe6182fdd01f16f6af0345101f1985502f183c538fff0047bf0d4c4eee511bdc3b1c119c45bc33fc30054c05cad975c19030005050801f10106bfffc319c58ec2,0xe0000865687a79c06ec06ec0bc2e10a4c0a4c0f2c002c0fac006060678061d190274c001084449f080e001f17c4802f1523401f1ef0101f108c7ccc7858cf056,0xbe3bc82435f00a42f0eee598dd0cc204c2c4ce70c8185734f0c9cacde46741f06ec1c0dc69ce20c132c8116dc746c713c9acc5bcc858757f58c18aa6c0190301,0xc0010850c7b1ed9e38f079def1d800c100c116cd641873ed02caf6de3239f0c6c0b3d88ccca8c0631130c02bc061c037c011c0060a091b240219037cda050840,0x61ca02c2edc6d2cca69cc5b3c29863113c1c483925001202090e02190352c6030840617b75c063c061c0af2c10b1c0b1c0ffc012c00dc10d0d0f7f0b1f19026e,0x6ac31096ac8d0f0719020dc0050890acc8c0b9c0b6c02bc0171026c122c188c169c092c11e2023aa1c111902d5c0030855c182cadfcccdc6acc5a5b4d6c26418,0xf8cd7ac79cc52f3275c237c01842445b41590504010d02061903d1c5010842bd831a6414141615160402044872c0bbc07fc0be392641031885c2f4c10ec23fc2,0xc2bec1110e7ec06118fec3ba6dc203c515cdc199c01e63111e31362e3a0a00030702041903ddc1010843631ecb0ec144c7e3cd309ec590c23337c0119bc120cb,0xc1de42f0d9c8189beef0e7e33ea5f0352201f131c43781f0fd40f0d1c40ac91167c1c3c252c28bc272c3b9007b7d1524190300044984f0020640c0ebc31ac585,0x4190325d30608426ec583c44fcfacceacceccc8031038d23ed2e7d607ca54d66e6b6994c57c02190215cf0a08c034f0c8ecf0fa2801f1b79bf0b07ef064c2e3,0x26350708190371d0030863bededf12c5f8d6bce7eac0bdd1bbc8ecc0241153c663df79e700d646d171c051c09fc82318cec2d0c231c3e6c1acc33837574cc036,0x60c088c115120ca317291903cfc001089cc51cdb0de203d297ce13c0b464c72ec01828dc4fc4f6d2c4e1a7c098cf18c814c13ec011172fc00bc003c065c07407,0x11f8c13fca88ccbac685c59f9eb2c234c018505d7052710b0405130508190349c60108639e8ad2c0b7c0b6c022c039101305021c030d0c01021122c127c1aac1,0x6185ec11ec173c162c1ddc11e6154531f13190279030828225d5c5c3a071072728a438b07070729070519026302084eca51c1e2c6b8ccb9a6c5c4c200c039c0,0x9f19032ac8010816c116c112c421c421c461c2131089c489c4b2c5fdc1c8c515151515c1150b190236c4050842bd831a1414161516040204329892925c1d2527,0x7fc781c75fc99bc359c96b696952c26cb61903cec70108b0c275c2b6c604c804c853c594c0100a050a0d010502010111d7c6ddc689c8bfc283c825222316c226,0x2081c0014141615160402040f35413227100d1303189f868e9405c00920231d0907190230020871c27fc292c663c75cc7b2c47cc0101505081e020d0a000211,0x111111111106020474ddc1edc119c243c130c029c013c02718bac487c37fc353c3eac5499fc0a5c0bbc0493d19028cc1]
def t2_22 : T2 := T2.S 2 12 t2_20 t2_21
def t2_23 : T2 := T2.S 1 12 t2_19 t2_22
def t2_24 : T2 := T2.S 4 30 t2_18 t2_23
def t2_25 : T2 := T2.S 0 8 t2_17 t2_24
def t2_26 : T2 := T2.S 3 8 t2_10 t2_25
def t2_27 : T2 := T2.S 2 8 t2_3 t2_26
def t2_28 : T2 := T2.S 1 8 t2_2 t2_27
def t2_29 : T2 := T2.S 4 26 t2_1 t2_28
def t2_30 : T2 := T2.S 4 17 t2_0 t2_29
def t2_31 : T2 := decT2H [0x21402a83f0297185e00009393461d1d0116a2c03ac038c0a2c0aec0072f3107070219023a004c0506021402a80262029718000218a400021802a45e3b0293ad,0xc130c106c0031277c6bec309c577c674c62f99c0302f300519025fc10708021400bac032c06107123ec3dbc17ec249c346c316a71616170d1902390048c00406,0x406021400b3c400c611c217270b09b476f0cd59f01457f0856ef0b476f00001fac1eac100bd1902550011c205060214a8623f493f3f454902040497180068fb,0x8e32c040c000003100000819025d020802990214a867c0f5c505c43ec12512003b3f551f0e070301185cd18eca79cd39d192d1607dc2817d623e19030e0084c4,0x57c08dc095c0082a0808081719023601089902146200b5b7652b2a0316e1c056c056c0d8c0e4c009444409090519022f006e04060214147b5d2c070740c001c0,0x145fc572ddc1d5d1c9f4c012011008190a070b020115d540f02ae68b33f0553ff0bd40f0ebc0e1cceac0eac0f3c072c1190376d702080b4a2e0d071295c035c0,0x2308046259c03cc03cc05fc061c00806043f97009497995e2a28280318afc036c033c037c0afc00e4144430e0519020c006b04067dc22dc22dc22ac27dc20703,0x605040071738a2f040202071827cb40c83ec8a0ca27cb194446461901c019022100480106023d1a02991ca8623f403c3c3f40050404e1c1a8c199c1f1c1e1c1,0xc061c06ac0070604991ca8003ffec08dc098051224c3afc16ec23dc33ac32116c0222122071902aec0050861c033c033c06ac06ac0070604991c009073739090,0x2e13130716bf8383bf01c009242409090d19020c003701061c001ac049c5c7c359c157076bcca1c90cc7fdcb5ccc525101c2555771190218c402086ac033c033,0x1555cc63c7c2c96dcc5dcc65f1c1615961731903efc30208aa410fc3c03fc056131248c5c2c344c448c548c54e37c04e4e4e3819028dc00208991c6200004c4c,0x3f091266c0b52fc066c066c014511414140b19028c02080e53432401128d53728f8f05240605050119024805085dc015c58ac338c153123b29223301070d0402,0xc059c00806045e867f8695960305043bb6931111111111060204009595965d2727280318a0c029c029c02cc0a0c0124848471205190209006f04061c001f9878,0x3dc053c053c00e06041c6241c038c041c057c059c00c06043f3e3e3c3f40050404b17a7d7d81820905048e4fc03cc049c057c066c00806041849c03cc04fc066,0x520303ba18f8ca1dcb89cb1bcc7acb09035e3b30353033340b0404106f3a653d1329170118b6c083c08fc080c0d4c018422b3d180319025405081c003dc036c0,0x9e9b9d9c9c0403ba185e000111837171454111169b655001c009c004343504040d19027501083d3c3c3e4602031470c06fc073c080c089c00503628e4f4d4b4e,0x2bf0508021402623f8eba18000100ab97590b1211c09041c04ac04ac00a4507070709190201009e02069a979d9ca504031470c06fc07ac080c080c005033f8e,0xc134c116c108c116c218817b8d1705190211c00508021437c417c4b3c4e2c404c526090462277ac060c0bf45470316e1c142c11cc137c261c2007a7800000519,0x97ab7c40413e01183dc0b4939766c0084443460801190284060841403d3b420203144f504e4c4e0303623f403d3d4002033f3166c040c072c0ba5057440318b1,0x10c956f0c183c14a471119027dc50508abc19fc199c1a2c1ecc106031412362e1c07123927454a4a03140202020519023001084d4b4c4e55030314623f8e21b8,0x712764c8b8f930429040404051902610208143a311e03123c2545474c021502020202190233030814624ec047c61cc436c5d3c243c3171601c764c43fc4c1c8,0x8ac00118dcc382c2b1c225c2f5c42b9ac054c0a3c02b011902edc10908080cc0bea6a85b545f011858c007c098afa5c01460675c13011902bb0708141e6b5d39,0x1c620010a083611f2a0316f5c0acc0a3c033c140c110534910100719027104081c3ec038c058c06ac063c0070604623f8eba01bd89c2a7c170c2c2c193c0d9c0,0x2f31320c0404083e3038260e13100318a7908e8e00c00a221d200a0719023002081c0000a04a1a0112e7c0b8c00ec11cc11cc114441414140319023d005e0506,0xac5901128ac021c09dc0b6c0b4c004580304050119020300af07061c6200053df0e13ef0133cf0a33bf01f3df00b031ca9c1c3c1b3c1b1c1a3c10603623f2e33,0x7fcf4fc1bcc0e4c00b1902dce509081c623f8e13171314150803040e16c09aa095415152091891c02dc01ac030c0bbc010645453130b1902a503081c00001fc0,0xc104081c62003750c0bf26c08d9b071661c0bfb6a1c0a9c00d66580d0d05190233c004081c004ec393e860e4e3d50e12fd31f0b5e11a3bf04340f0dc3ff056c1,0xc0b7c083c0b723c0aa311885c1ecc019c1aec006c221ad81b920331902a3c001081c007156c115c15fc00e12b1c1eec01fc237c23bc2241bc02526240b190239,0x165834385b5e021411020203190202001c020602149d9797a0a4040362b14e4d4d4e5203039718004e4b4c52520303185e3bb60114151314150803044bcbc038,0x1154ac0982dc068c054c0115207070e08190307c00308211e1e1f210103147ac06fc070c080c080c005033fb19d9b9e9c9c040397185e00010029261a080b02,0x120c19039bc104080214623fb15fc264c243c22ac24dc207038275787f810a05048e7b7e8f9304050462023fb1971800014917c0b56d0b1223150e1b01080b04,0x8090316493031494b030f0e03030519020400170106423c3b3d4402031467ccc17dc19bc011124b2f192c000c130c011589c20cc102c2d4c2ccc21e35c0150b,0x8e4e4d4b9304282323040119024205088dc06fc06bc06ac08bc00503141e8575480712b36293b3ba0431040504051902790308423c3c3d4202031462001f1e14,0x1506041c0000b24c1b011222c1cbc0fbc030c130c1144514141403190251006005061c620085787b898b0705041c00021c623fb19701055c55553e1a1f1f0118,0xc27ec22d25c02021280c1903fac004081c6200b3c1c3c1a8c1a2c1b1c106031c42c264c24dc24ec23cc20703623f18191718190603043cc02ac02fc03dc03ec0,0x1317131415080304007f582f05122ac0b429c036c038c0113b11111107190216006903061c00985bc1cdc00ec00c1244362a4001080e05011533c231c125c28c,0x4081c6200009c995e22270716b7c03fc049c0c3c0c9c0104c4710100d190219006e02061c002773633d0312874a749494062a0504040219026704081c623fb1,0xad00c0853f483f0218e4c056c06cc057c0f1c01663525d1603190217009a05061c007156c115c15fc00e121fc2eec0b1c137c23bc2251bc02426240b190239c1,0x10114151414150803040004c0]
def t2_32 : T2 := T2.S 3 17 t2_30 t2_31
def t2_33 : T2 := decT2H [0xb401f1a1c001f1ce4302f180cd45d5dfd480cd80cdaa4bf0190293d500080276021402a885027418000218a40078c078c070c070c089c005031802a4813b0270,0xc090519026b0408021400a968260307e9c0d5c044c08cc0f4c001014301010519021c006904060214a8a5c152d175cd53c74eb4b6c116052f02f15d1202f1de,0xf0d64cf01902e365f00208027764c064c02bc02ac06ac00906043d021602aa0276021402a83f027418810018858b622c280316afc033c027c065c0c0c00a3f44,0xc0300519025fc107080214fde38dc3b6d926d1e6c07fd008c410c78ac011048a08f136a908f1890307f146e506f1b88508f13d64f0a454f0a454f01b61f0135e,0x1457f0cd59f0b476f000eac1fac10100bd1902550011c205060214a8853f49453f3f4902040474180068fbc130c106c0030277c677c609c5bec374c62f2f3099,0xffc1190375000fc701061bb3985409050d16aacac8c9b9c717c8f2ca115b611011bb19026401083d0216aa027602140000c6b3c411c227170b16b476f0856ef0,0x23c2190804833d3fc21bc28fc18fc14dc20e0804169ac0b1c9bac525c13bc0020044c2d0c18dc16ec01912552e18d2ea9de7b9df66db44eb277cc083c0d6c428,0x1724c21dc28ac186c11cc2170804ab2ac51dc50ec406c44ac5130904778302393022090b01161ac0a196af1fc007211f070703190229040816c20fc288c188c1,0xe01028d8b725f8b0707071a0702190228040806c2ffc180c17ec105c22108043e2f39f0a438f0b7ed6bed6a39f0fdc00c047861c05bc027c026c060c00c0604,0x9f7a380907a0c08ec005c04ac0a0c000004200000b19027a020802760214a80042373d210a0d0a011827c0b4a2a229c0061d1e1e060319020b00270406082e21,0x2e0d070295c08dc057c035c095c00808082a08171902360108760214852d50c04cc0bf4e4f1d16eac1e5c0e3c05dc1f1c110818110102e19020fc00108021401,0x680dc248c123c04d02065f51412c0a001706180015130e0609010911151209070901034fc6dec57ac463c34ac611344797c013731905090779c10106aa410b4a,0x10247453929470303031203011902250408b7c08ac65fc494c14f02001bc0b0a84907102004185bd075cfadccddc95bd067a89f9cc26974190352000ec50306,0x69c046c046c06bc0030604853f74009994975e282a280318afc037c036c033c0afc00e4341440e0519020c006b04067dc22ac22dc22dc27dc207031402282213,0x2b800a8c004064dc242c297c19bc154c20608043d1a02761ca8853f403f3c3c40050404e1c1f1c199c1a8c1e1c123080485008f8b7e7e940405041c02a863c0,0x1a6ec06ec03bc03bc072c0030604aa761c00909073739006050400fec191c171c12dc00e0f2f07189c3bf0fb38f04cec6eec9a3bf07b9cc09bc079c07c01c019,0x9a27260116b4c3bbc248c2c1c2c6c31184841111031902aa070839c239c296c196c145c20b0804833d1aaa3f3f39393f0604046dc069c03bc03bc077c0030604,0xc0dfcac6c6c3c1920200a820c011c05422021006185367610b010501031fe9b4e8d2dfa8da8de973a309c002c5789bc01904500096c702060277834474c048c0,0xc00c0604ab2dc22dc2a6c1a6c148c20a080477833d1a3a3a33333609040400897b773c0d070b011812c1b0c079c07ec01ac106343b36050319020900410506da,0x19023403083a3a33333509040402c2ffc180c180c107c2210804195cc05cc026c026c05bc00d0604acebc4ebc4e6c3e6c308c52c0904785fc05fc027c027c05e,0xc20fc283c17fc106c21e0804ab049e641b060209c209c288c13ac11dc209090953091319026d03087783155f48300911031645c0b3b110c04ec0042b23050407,0xc4a6c301c39cc42d2d2c0ec02c12190240005fc004060bc162b7c0b1c0201ec02b3b11117ed2fad341d080cf6cd2a1c0a3a397c086c0b71902c1c002083e780f,0xc011c10d114ac3f06fcdf05da8f096a2f06fbff088cef4c8f4c83fcec1cdbb190292cf06081905c205c280c17ec101c2210804ac3e00dcc033c05107028fc48f,0x17c00a20201f0a03190205002904060c08c09743090271c173c10cc1b5c072c11b1a1b6f1a101902b103083a3a333335090404dfcc6dc244ca22ca4ac0dec594,0x1540f02351f05ec162c142d0aec17dc159c019036bdd04086ac061c033c033c06ac0070604761ca80037373232330a0404003c37371f0a0a0a011817c0a8999b,0xc32ec3b61622e276d61bd6f0dbc3e2abc0fcc51fc6abc0abc07ec019020cca02081c006cc7d6e41adb62cc19c007056c7858330b0118020a8051f0104ff0ecef,0x2fd0858dadb1c29268c0190531080dc50106aa410fc3c03fc056130248c548c544c4c2c348c54e4e4e37c04e3819028dc00208761c850070c11ecc56cca1c850,0xc8e8c8db33f089c62c19032600d657f009061a83c06cc673c4a6c107c0022e414949150d00070218003d3d130804010930394f151308020351d03ed0cfccf7c9,0xc014141451140b19028c02080b0b0a0a0b020104e5cd136af0144ef095e21e0200e0c403c45fc3b9c13a1ebc0118f2f9f0fdf1f0cac6f0789bf03ffbf09cc6cf,0x1111111111060204009695955d2827270318a0c02cc029c029c0a0c0124748481205190209006f04061c001f98783f090266c066c02fc0b566]
def t2_34 : T2 := decT2H [0xa8ca3a0a041ce9c1eac109c2f6c111c20b0804858686898d920305043f02b16befc1e1c1e1c1e1c12ac20f080418000218814dc04dc04dc053c06cc00606043b,0x51c051c057c0090604690048da48da3adbd1da1bdc380b041e026987e1c1e1c1eec1f9c115c20f0804419fc09fc0a0c0a0c0adc0030704b3cec9c9c9ffc9ffc9,0x43fb173c472c47bc47bc4b0c42f09047fc088c086c086c096c01007048dc092c098c094c0a4c00907048847c04ac04cc04fc05dc00906044202b41e47c04ac0,0x874eda1fda96d997d9a0db910b04415cc05ac059c059c065c00206046d8d898686910305041c54c05ac04dc04dc05dc00606048554c052c04dc04dc065c00606,0x850047c04ac04ac047c065c00906047ac077c077c07ac078c005038702b3026d1c00021c853f90c08ec08cc08cc09bc00c070490c093c087c08cc09bc00c0704,0xd51ae11ae192d784d726c5000035c45ac57b190229c904089dc49dc4bec4adc40ac51209046e9f9d9d9a9a04031a7ac07ac07ac077c074c005034102b3026d1c,0xc08cc08dc08dc0a3c00c070410ca0bca49ca3acaeaca190a04874dc04dc052c053c068c00606044102b36d1c006bcc30c3c4ca77ce43c329c935c40fc34d114e,0x68b4255c2f1207114ec1bcc1c1c167c168c13d0505324f1719026102086f02b4026e7ec077c077c077c079c005031a874156c052c04dc04dc063c0060604b388,0x5f0a041a87d0c1d8c1d8c1cfc112c21808044cc71bc22ac6e3ca0dc2a1c59bc2e9c07c11d3e0e5e7e5e7dbe180e229c356569bc24ec4b8c01902f6c502087b27,0x47c04ac05dc0090604b4c2c63ec1a7c502c88dc1efc42cc265c10b1113cdccd31bd48fce61ceccc22a2a2cc2f4c213190218c506086ea3c97fc97fc9a4c988ca,0xc9a4c9a4c95eca5f0a046fdcbac888d9d8e391c999d64ccbcac7b511413cf02156f02756f0b140f07e3ff006cd01c0be4ccbcdce7fc0190257d704084ec04bc0,0x1e8764c66ac136c757c88cc2b2c54ac215c205115fcbabd1ffd14acbe0cbcec268670fc344c307190219c6080841bec4bdc4bdc4bdc4f6c40c0904b36d84c9a4,0xcb7fc212cb17cb58c49bc983c40cc50811bdc743d290d247c849caafc42c2c83c4fcc3071902c6c90808b51136f01136f04937f00f37f0673af0700c044202b4,0x69f0090855c055c056c056c063c0040604b41e0098c71dc271c776c7a2c247c6d6c233c30b11e8c334cb78cb87c4dec51ac33435e5c288c20919027bc607082f,0xc019029ec70008f66af0d7e2516ff07674f0ea32f0b561f07d32f01735f02611ac5ef0f5bef0bdbff03f61f08670f05036f0c1c6bcc6bb36f02134f025190231,0xc97fc94fca5f0a0400a1c0a1c099c099c0b7c00307041e8741b32ac8f6c158c8e4c66fc340c760c372c4adc1116ec110c91ac95ac1e7c36fc35e5e7ec36dc2bb,0xa4e56dd08ee186d1b5d2a6c911d1d9d33cf0963cf0c6dbf7e09fd27ec17ec186d157d062c81902cce30008007fc47fc460c472c4bdc42f09041e87aec9aec9a4,0xae03c00719028dc00508b43ac244c05bc20ac382c0cdc17cc055c0051139c4cfc6edc649c484c49cc01110a2c0c9c0071902ddc106086e1e874141e7d9cacbe4,0xc49ec9adc4adc309c0118dd4a5dee2de02d576d507c5bbb8e8c4e9c56bc0190255ca02086fcfc08bbfc026c19d85c0a08a0511c6c116c308c3bcc1e5c1b00808,0xcc675c019023fca02081e0017cef6c487cd09d291c523ccd9c5bfc40511f4d718e518e584d88ad921c64f4fd9c5f3c607190272cc0908b0ca7fc3a1ca56ce93,0xd07ecf1719028fe20808afc4afc4afc4adc4f7c4120904b46e1e8700cfc9efc287ca9acd77c418c91bc473c3bf11a4d558df58dfecd476d608c567c067c064c5,0xc00811f6c00cc3fec20fc15dc158c00d0d4bc03ec007190255c10508b43de7e8cc18e736e858d00ee2e8d051d21b1101da2d3ef0193ff0f6db24e277d18181e8,0x213c1040844c105c03fc19cc12ac00bc133c025c00711afc171c36fc3cec1fec13bc01a1b33c040c008190225c1050842b9c11fc09ec1c1c13ec048c14bc057,0xf0104af049c849c89e46f0ce44f027c119023b8df005086e1e0066c101c05dc14fc119c00dc12ac045c00e1151c039c239c285c0dcc03ac006062ac00ec00b19,0xc596c582c2f3c21ac13a3a04c1f9c034c01902c7c200088893f07931f05e90f0b49bf02b43f03284f09e46f06e48f041c1117577f006fdf00ffdf0e581f0b493,0xc3c6c0a5c317c34cc127c34cc1c2c13d1195c049c44bc495c0bdc14cc132314cc1d6c027190258c30308ecc289c0d8c223c3eec08dc204c10ec140c01140c296,0xa5]
def t2_35 : T2 := decT2H [0x19022c020870c06fc077c07ac089c0050383699997999da90403169b99999da40403bc3d3c3d3e46020314856b4f4d4b4e520303ba180098989d9da404031881,0x13a4fc04cc008c0555103168dc10dc1f2c003c234c216898d16160519021ec005084d4a4b4e5803031401153c43260c0b0316a5868f09c014c0062021060607,0x0]
def t2_36 : T2 := decT2H [0xa1c1a1c1b5c1afc1cbc106033d69a5c1a1c1b5c1a7c1d2c106031677c077c07ac073c080c00503bc4d4c4e4c550303143f6b9bcb9bcb89cb00cb74cb0903ba18,0xf7f0067cf021c321c11150e2c1e124e7d3e029e83d98f8c0a7c3a5c0241903eafdf00608a7c1a7c1b5c1abc1c6c106033e6875c073c07ac073c084c0050317bd,0x41bcabc1a1c1b5c199c1d7c1060314010101a135f019d301f1813b02f15d3c01f1adf8f0a4c490c3897df022c118a8d201f1ff6ff0353e01f1e24e02f148c4ee,0xf080ccc3e5354af01a94de54cf6b33c01151c2a7c281c3f6c2cdc35a2f2153090f1903dede040868b1c1aec1b5c19fc1bfc106031702bb699d9b9d97a2040316,0x10f5c2f1c2a3c3ffc0bdc30b0d0f8cc013971902c6c3000802bb426952c249c252c230c260c207031601015cc79d3cf07f48f032e76bde1b2977ce32c018df3c,0x82c06fc084c005037f16410169c69bc791cb10d410d411d0d4c010e4c8e4c8b4ca2bc2e3ca01010140c30160190211d40208cfc037c1ccc2bdc3b9c37ec29dc0,0x1824c477c062c26bc509cdc197c0080211b5c1b0c14ac224c25bc20106000202011903dec10808688017bd69010151c543c564c52fc595c50803bd6972c072c0,0xc584c64bc36bc21211cec036c01835c5abc010c3c3c60d65c2e4c00b34c0113f3d473e4a00010306020a190378c200086801ba22c432c586c2d4c10b1185c002,0x11c010319025d0208fbc282d7d7dca5cf1acc4240abc5641852d7e9c402cf9bdd3305ccd7c52263113e333b321c0006080c110119034dcc040840680127c034,0xd6ca38cdbdd8bcd8fed3ccc0100e29177d383c3a0c0411bccac1ca03cdd4c21ecd74717476c4a564190369d903080101011f2a4d5c5c4107104a4a5a205c0101,0x1b1c8]
def t2_37 : T2 := decT2H [0xc078c077c073c07cc00503026902b802164102148528c0edc3fdc3c2c1686e011685d97ed615d7f8db87de065bc156c10203051902c3c10908021402853f6bba,0x27fc00208b99bcb74cb66cb37cb89cb090342b8c1b5c1b5c1a1c1b0c10603833fc042c05dc055c068c007060402836902b8c1c1b0c1a7c199c1c0c10603167c,0xaac1aac0aac0b9c13cc25d190271c205086abcc1b0c1aec1a1c1b7c106031746c073a8c08cc19d54c07920151131d1f9d17bd3c1d1b9d2a22b2c06c05fc0b319,0x34c030c080111719011884c6f7c548c64ac6cbc70d7c76750d0719028d0608874102140161c116c0c3c115c307c007c1b83507115feb0eee1733f0d3ee7232f0,0x121a3b011884c6f3c54ac66dc6c1c71c7e7555190719028f06081687173dc0bf22c08f213e2f0b1847c3bdc2ecc2dec2fac30a7b59680a2719029702081936c0,0xc323c3ddc332895f5e32211902a5030828b3c095c0cfc029c0425433071879c7c1c6fec69cc6cac83b22c011c031c03c21190264c0040802b83635c02ec0a877,0x3506051319026603089e9b9b9b9e040387416d413d3d3d42020314b8c1b0c1b3c1a7c1b0c10603859e9a999ca004033f1905c06e6c731d4647071833c3e3c221,0xc84bc9efc9f1ca868ec018c08686151902cec0050801bec1b0c1acc1a7c1b0c10603b8403e3e3d40020316872ca9746119310616b6c15bc17dc1dec124c2054d,0xf6c6a1c4a1c4bdcf1902abce0008017fc078c077c074c078c00503b8403e3e3d400203168756c243c244c24ac256c20703416c04c10ec048c042b7041641c99f,0xc005033d697ac073c073c073c089c0050316bc9a979999ab040314853f6bc0c3acd082c54ac9a7c1f6c64bc2165564f0695ef00f66f0b96af04575f0a1c444cc,0xc1a7c1afc1ddc106033d69160110797b43060d0116b9c16fc1b3c121c252c205423c050505190248050853c54dc556c542c583c508038377c073c073c077c085,0xa7c1a5c1afc1afc1cbc10603bd833d69010b4f5936110f041647c01dc02bc079c092c0082d2f08080b19023e02080176c072c077c073c089c00503bd83a5c19c,0x11b5b207c0ac19c001030b17061d190360c2000875c072c077c075c086c005033e6817bd8313373f270f0d0316a58c930ac014c0061d1f05050719022c020801,0x8ba2bb07c002100e010105190212030841c240c24ec246c268c20703823e6801b1eac42ec640c354c22119c4c02fc018ebc49cc007c387c60c3cc2c6c00628c0,0xc1c831c7c021c12b2c101902bac1050801010e59786c421810150118b2c085c0a4c0a0c01ec1052b333201031902430508181119030782021c1e11030401169a,0xc0bc862d31011642c1dbc0d3c08cc1c1c10059550000021902860608bc76d7aed6c1d648d7f9d90a0314014fc054c24fc390c134c0990916b4c60ec5d6c442c8,0x5f3bf0bb41f00b03417ec073c073c06cc08bc00503bc14854ac02ac3b0c161c2d3c064c10c164cc577c33cc464c6e6c62af8c066c02a2a0d19028ac20508200c,0xadba56c23bc01839caecc1c4c5a6cd3526c581c22525c01137c00bc055c07352c003190d5813141903ecc5010883693e3c3d3c47020312883cf00a3bf0153cf0,0x19023905087ac075c077c06fc084c0050383691641bc0118555f53421c1b1f011834c005c011c013c07fc0062b2d2804021902460508a9c157caa6cc5ac7b4c5,0xea6caf6c413fbc01132c4a1c399c4b0c378c50e524fb0036419031dcb0108681702bb83690121757b77390a0d0e011849c10bc13ec139c1c8c1002f2c2b0004,0xc4b8cd31dc0241cba3c50129c011d9c1acc10cc216c278c20218271a011a1903b5cb02084068014dc2ead532dae6ce07cb2528b7c409c11888d527c498cdc3da,0xc572c2cec10a0988c063182ac44fc06ac249c508cec18cc00a631115191c151f0200010400021903d8c1010887c2d5d67edb99cfb3cb5d5039c532c018a8d662,0x802bb52c246c24bc234c266c20703428369160142cdc012c10ac154c05c5151151825c750c6ecc6cfc6f8c806bd07c008c0054f190258c002080102c025c415,0xc212474c40103d19026c010814c5b9dcf4e195d1f5ce95b36ec734c01800dd25c6cdd106e459c06ccfd1c75bc03bc01170549f658719260f281705190327d003,0x1f1c9de01f1a62702f1b70602f1221f02f122cb00c100c182c9dacf15c11902f1d0060802680217bb428369011d7791735c25202c0e1837c2fec138c238c2ea,0xcb15cb95cb0903026817bb7c9e58c0cdc0cdc06dc003103fc03fc06bc06278c00101026201011902cec006088fd338c606d42ae310c531cfafc657c01f1162cb,0x4111902078243efc010c1e2c297c39ac34dc21110b4c2c3c269c3a2c078c3554d4ed9c050081902e6c305085cc45ac42dc5fac453c5050904436895cb76cb7e,0x13c004107c78932497020402360201190249c0050890aa24c0c4c0c4c07bc03b10bab61ac03a22c00c0e0c570b101902cfc0010809d861d8dfdbe8dadbdc7c0b,0xc24b4b4bb1c04a07190277c50508a72ac2f0c1cdc14cc1b13ac042c09f1848c739c587c66bc631c945dfc097c091c04495c0190290c10008426372a047c047c0,0xc0dcc096c0e3c0074500200836190300029bc500066878c072c077c06fc08ac0050315bd836916410149c1a0c1c8c22dc52dc506c417102ec26ec2c0c259c0da,0x3936281010110318a78c979614c0051d1d1c050719022d020801010ec1ebcaedcc62c791c53f7a51c22ac1188ccaddc12cc6a8cd0a27c571c20809c1118dc010,0x1903bdc50508fdc038cbc1cd89c7b4c536346ac2321842cb21c2f4c680ce108dc58fc20c31113f3d4634470001030b03011903c3c50408406817bd8369010735,0xb721c089bf000a0a331508190370d902088240680187c122cbb3cd98c7a2c5413b59c21918facaf4c1d3c624ce1972c571c20c18117568742973050b11330f01,0x20101820c2b8c12cc219c2dec204584c4d043b19026d010873c624ef3c3af00ee00ad917c017c014cc34c118ffeeaeca52de113cf0678fd86bcc512bc11108c0,0xc089668f0218c8c2c9c1bdc102c2c1c30d0fc032c009c00d03190298c00708010125326970704a1110636278267c01010127010819027101081fb1b2af691521,0xc24dcc668d79f2c37317190281d30508691ac3f8c3e9c49bc99bc9b1c7a110cec3b7c38ec492c0f8c426262650c126271902c1c90308160153f2c05fc105c18b,0xc0c27cc27ac2c4c14ec05dc05ec0271883c6bcc49ec4a0c493c82fe5c0d6c0d5c02f3d1902f3c1030814017ac63fc8b5cb1bd314d3dece4d10d8c98cc9bdcbe1,0xc0c30600c091c026c0060319027ec2070887dcc060c97cc8a0c8edc5abc1eac1f3c11a18b7d7ccd28ad203d361dd1593c354c34bc311311902fec5050841bc8f,0xc20608415a72c05dc00bc01ec0726c95071875c09a7608c0b8c00672784f0605190224c0040843c073c180c28ec179c2bfc12dc199c10518f9c210c2e1c0a7c1,0x65564e7555565a121852232028660323221e030719027801085cc01ec335c23ac2d1c270c1b1c1bdc1071818c2ba4bc06fc0e8c206a7c066c05ac006031902d7,0x12f]
def t2_38 : T2 := decT2H [0x13133d19027001080b3e40200304021619c203c222c263c299c21532311515171902350308871c0080808b8b940405049d9c9b9b9e04031a026902b81c853f6b,0xc239c20b08046a02b97ac07ac07ac073c079c00503831a60c460c4f9c4e8c42ac50f09046902b8411c850015a3725d132b0e164cc2fcc11ec29bc2d4c2135e46,0x26fd4050802b70242021a0269b85cc159c087c281c397c07ec12bc096091112cde0ce31d058cdc2cd97c0707003c158c11f1902eec1050801c9c1ccc110c207,0xc22d2d8bc23cc3efc01902e0c30308026802b90242831a69c7d648c793d828de55c919d446c9d1c751113ce9843ff0b843f096eb94ec5aca565669cadecb7719,0x8247f071c34dc14dc17ac360c4441902e5c4060802b97e808d8b93040504429fc405c165c654c816c1b3c395c0a54511e832f02438f06b3ff0b136f0ce38f00b,0x50c072c02e190230c103084cc04cc069c061c06bc002060468b980808d8b9104050442afc3a0c060c4a0c6b4c0d8c2abc0850711ec3ef07a44f0594bf0e444f0,0xc1abc10603b9b5c1b5c1b5c1a4c1afc1060342831a52c952c955ca05ca82ca4d0a042cc1b99fc110c238c01cc120c0be1d116fc335c5cdc5aac3aec338c01515,0x804b942011119020755c253c253c239c249c2070319ba3b27c054c029831e110111dbc58fc670c763c6cfc65e04046976071902870608436ab8c1b8c1b5c1a1,0x2fc00d110151f00c5bf04963f07d57f0c65bf023c50bc00cc0a3c4aac557190299c606086ab9017bc081c09fc099c0b1c00a07046ae0c1dfc115c20ac241c205,0xb1190256c7050819bfc1cac10ac2f7c127c210080443846abcc1cdc1f1c1dec113c21708046dc567c562c539c54bc508038429ca41c202ca03cdbac0d0c536c1,0x8cef7caaccad3c05757e0c081c135190266c20408bac4f9c1b7c84dcb8cc21ac503c12bc017115153f0f859f0d162f04a57f08d5cf00ac47fc17dc195c56bc6,0x1711b9c941cc5bcd0cca1bcaefc06b6b35c1a0c13419029ec20408420128c037c044c03dc04fc0120604dec188c06ac212c4d3c00fc2c6c025c01611fec9b6cc,0x47dc128c0e4c1cbc268c073c158c008c0ab11b1c5c7c78dc816c603c668c01d1e7ac0c8c089c0190290c100081b6ab901c27ac0f0c229c4efc034c2a9c03fc0,0x235c2090883da25ca7ddcb2e599cb69d8f7cb2cc9e0c611f836f09850f09c57f0ef3bf0003cf055cc4545f7cbc2ce28cb1902aed80008841b81818a868d0505,0x8ec0e5c091c01902b1c100086a45c045c054c04cc05dc00906049cc13fc059c25ec3bbc0d7c180c02dc00111efc66ec902ca05c71fc7bbc05f5ef7c049c10219,0xc143c145c1a6c11138302f111519024402088284898992040504b887411c00017bc127c094c17bc24fc05ac163c00dc0a31176c590c756c828c6f4c5a4c05757,0x82848b898f04050469b8873160c219c1cac10fc16f49c0b80e1833cedfccbfcd5dcd9bd08524c18bc0dcc0853d190293c104080d5b4c4a330c1415041851c12c,0xc1b3c1d3c132080469b6c1cac1dbc1d0c1fbc11e0804dfc1e4c1fdc1f2c11dc20d0804b742c047c050c04fc061c00906044243c047c050c04cc061c00906041a,0x89c0190704b86fc195c19dc192c1bdc13d0804221dc039c015c079160a1a2518f7c90fca1eca0dcabecbb659c065c055c0b60fc119026fc000081a7bc1a0c1bf,0x98c198c1a6c1b1c1cdc13308044187cfc149c13fc107c103c031c036c00718d4c7dcc6cbc6d7c610c96eb2c085c07fc06e12190275c1050867c077c074c074c0,0x3f19c024c01ec01ec029c0200604757577757a0d050400310101f1310101f1cd0a01f1b70601f1971301f1eec70d041e43c043c051c04dc053c00b060469b887,0x3873c25c0a8811f3b011637c3d2c2f0c290c3e9c31d7f641d1d0419029e0608017ac078c076c079c078c00503b8876d1c0078c078c079c079c078c005031c85,0x274c1050842bac1b5c1b3c1a7c1abc106031ab801b5c1b5c1b3c1acc1a9c10603b8416d1c85000152c247c244c252c24ec20703b84dc247c24ac252c24ec207,0x11e7c29bc4d5c43cc324c326c00c0c0dc045c0051902d9c00608b778c11fc093c1adc24cc04dc153c0b008111bc61dc898c880c66cc668c0272761c0c4c01119,0x503b8410116cbcbc33ccba7ce3ac4aac98bc487c30ac0112ed40edfbee0f5d5fbd5dcc42c2c8bc48fc56ac01902d6c902081fc18e00c1a4c1b3cec00dc09503,0x1d11f1c0bbc1d1c1fbc00ac16803036b782e190201c00108b7b5c1b5c1b5c1acc1a6c10603426e7dc07ac07ac074c075c005031ab8017ac07ac07ac077c074c0,0x1ab887010517100d03060116b5acaebd0cc006100d0606071902130208b8014cc465c485c485c4f0c42c0904b887416d1c0001010122c05632c066c059bf5649,0x1b19022ec00308b708c0510bc085c06b06c0714403110ec2d5c2ecc23ec22dc27c212176a307190227c0050842bc32f07033f0b134f06634f0a638f0fcc00c04,0xc135c0dac045c0941f1187c409c620c6ebc483c455c0707045c0b6c04519024ac1020837c05b22c09bc06715c077490d11dfc1c2c2d8c217c2f6c187191977a5,0x27117dc675c799c7bbc6d0c6b95150bf53c0a1190291c001086e7dc078c077c077c079c005031ab88741018ec1aec1a7c1a7c1d3c1320804b801aec0a9acc0c5,0xc077c00503426e1ab8870123c0b8c235c134c16f63c04c1634d582d352d4a7d5ebd77538c184c07274e8c01902a6c10108b801012ac07448c01ec19841c0923e,0xc037c20dc4d7c039c2f8c04dc0171196c998ccd2cc49ca13ca18c17776f8c0a4c1341902afc20408426e0101adcb75cb6acb50cb57cb0903b77dc078c077c076,0xd7eec065c14fc1f1c0eec00dc11902efc10108b801010181c07aa1c005c1996ac09173091142c26cc37dc34dc256c2ad1c1cb514c010190286c00408b746c27f,0x2c91902e7b6f0030887693883b858834e3b0111c2c018c122c1bbc0b0c0582d2d6276021902b00608416d01745dc02bc041c08ea02716c1d444d5cbd487d53b,0x1ec029c02006048ea0f04142f091b0f02fb4f0745bf044a1f07156f08c5bf006c91101a0f0a12b01f1763301f1f59bf0ffb3f0745bf0e4d4e3d47760f05c5bf0,0xb88719c024c01dc019c02ec0200604010001b35a14c079c07905c06c48031125c2bbc2c8c21ac215c2792e2f86ab07190232c005086e1eb8874119c024c01ec0,0x81c3b8c395c395c3d2c39e0904010049c274c029c260c28fc0e6c1a9c0b4c067118dc13bc43cc4d4c132c2c3c02c2ca9c09ec061190212c201081e]
def t2_39 : T2 := decT2H [0x434504040429d829d8dfdc7adc35de1a0b0419023e6802bb830832351e060709163dc021c038c06cc07bc0051d1d050529190223000802833d1a69bc1c853f6b,0x30304a6c1a5c1afc1afc1c8c106031968bd833d1a690139393e3e3f06040404555633090d031656c12cc163c1afc1d6c106302c0606111902390308013b3b44,0x1010419020e0208161119030782193e68bd83ecc2afc990cbe4c657c2dbc10316bbd63ad1c3d155dcdedd531bc499c4414a05190225c7090801011c1c20201f,0x403f3f060404041c221f1003020301189a8d9e9e02c0020f100f02051902120308181119030782193838403f3e06040406151a0d03020116635762777d010b0c,0x887bc1c000163636b6b6315050460c7e0d8aaddb9cf65c407c30d166d54f08448f0694bf0cd64f0c568f0e4c238ce95cfe3c2e3c22519025cd3080801013838,0xc00308289994743933071639c0b1945cc06ec00440450505081902780308b1b8c1a8c1f2c0aaac211695c57ac46bc485c60bc7337ec079c0373243190224c102,0x7af08377f0f27af00c03195bc55bc55fc541c567c50803400268bb831a6941bc1c85005926c0a606c06f840c16bcc060c074c004c121c10d644f0d0d0d190213,0x1c1dcac42fc118e7d7aec4b8cd94dd0ef3cb6dc6142dc1118e86a971bb060a0721010c190317cc010819406841c041c065c05dc06fc00506046a7af0237af075,0xdce5cef8cb343dcbc537c01885d7a1c436cff6dc7934ccdec5803bc01125132d1d3e0710070f0002190378cc02083b3b44424604040487c2e5d78cdc1cd103cc,0x3e3d4106040464c15ccfc4ce9cce6cc8d1c0e4c1d9c108c2180a68f00561f0876cf0fc6af0877ff013c1afc89cc7a7c713c100d019023fca00080137c3a8d73d,0x841c041c065c05cc06dc005060432c446c4f9c4cdc42bc519090411190207821939fff039fff0632801f1aa1f01f1822e01f12ec00d0468bb42831a69013939,0x7ac053c153c1edc0a1103ec03ec065c04b6ac0010101680127190254c10008bb82a051c0a8c0a8c04cc00b103dc03dc06bc06a73c00202025e02041902aac004,0xc0105ccbd5cb8acd21c430cea0a0a074c4a0851902c9d202084206c024c07cc052c152c1ecc0a11034c034c061c04866c0030303690327190255c10008b614c0,0x4068bd831a69410174747f7b810b050415c03cc0bdc0b3c1b2c135c1131085c09ec0c2c07cd0c01e1f1f9c1e061902d1c1040840c5d5c6c8cc29d229d295cdaf,0x34108d8dab3eb00202023602171902ad00081c1c201f200303041263706742131417041895c054c081c07fc0e8c00332312e040b190245030818111903078219,0xc70208690132323635370a0404ebc0d6c651c7eec6f7c49ec1b7c1d5c1591815cc30c737c845c85fcf61f7c2ddc2c0c25d6f190254c5030801013a4e95abab77,0xc2d0c1d2c198aac0190267c301088741bc1c000114c2c0c22bc4fcc6fac650c596102a1d1b5111221e0503115ec37ec34fc4d2c033c445353723c1502f190351,0xc03bc068c01ec0637663111867c1ddc0d7c0bfc0d8c114917e8f1617190232c0020810c0e0c4e9c3ebc3cfc268c0d7c0d6c08a183ed016ceb2ceaecee6d3983f,0xc21933c043c049c01e0b190226c104080139c204d009cf03cd94cdb1c63cc702c80b18bcd443ca6dcb63cc9ed88fb1c627c67ac5a909190222ce080869873881,0xc19ac0b7c0ebc029c065c05dc00d18d7c06909c001c03bc11113c0969e10071902fbc00408419387c165c16fc10dc133c023c01ec00e18d1c1a2c04ec042c047,0x12d2d2b2b2e0e04045312c0a78320c097a0b21118b3474f711cc00c554b3a0b0819022bc002087d41]
def t2_40 : T2 := T2.S 4 30 t2_38 t2_39
def t2_41 : T2 := T2.S 0 8 t2_37 t2_40
def t2_42 : T2 := T2.S 3 8 t2_36 t2_41
def t2_43 : T2 := T2.S 1 8 t2_35 t2_42
def t2_44 : T2 := T2.S 4 26 t2_34 t2_43
def t2_45 : T2 := decT2H [0x2006060719022c02087ac077c06fc070c089c0050383af504c4b4c540303169d99999ba4040376021485b14e4b4d4f5203037418009d9d9898a4040318813bb6,0x143fb19d9d9e9a9c040374188100011d8388642a2a0316a1c01cc026c066c0bac00b45450b0b0519026f040802140115433c260b0c031609c08f86a514c00621,0xc0190236006cc1000676423e3c3b420203140101b5c1b5c1a7c1a2c1c1c1060377b5c1b5c1a1c19fc1cbc106033daf504e4c4b520303169d9d9b99a004037602,0x421e051010c010c0ac8513c00606062a060719020700480206afa19d9896a2040316410039c06fc229c128c1a4941041c941c9c6c786c69cc9444444c8c043a0,0xd1c0f6c048c104202104040d19020b00270306021402853fb1741800010047b385844801105ec05cc02bc0b068c00d0e0f4a0d0119020c009206060100246142,0x3fc0150604b3423d3d3d420203149f9c9c9a9c0403859f999a9ca004033f827b7878810a050409c2f9c1b9c1b8c122c21308048500444523070602162bc1ddc0,0xa404031676211e1e1e22010314853fb108301ec085852308104dc71cc71ac7b3c6d2c7abacac4ec0ac43190270c00308a09a9a9b9e0403413ec034c02fc02fc0,0x50377833daf82c073c06ec06ec089c005031601009d2fc13ac03ac02b4c10e1cb9ccbdfc90fc962cc1f1f1f2fc01fe8c01902380059c00006023dafa1999999,0xa715131902250018c00406ae7dc077c072c071c084c00503177783043430220b0b011617c0a496af1fc0071e1f0707031902290408017ac077c072c072c085c0,0xc30bc219c004c075c00b184cd0f7cbebca5ecbadd066a1c1b6c164c16c1d1902880071c2050601010080a5c003c005c0340610f2c4e9c4f2c359c319c5151314,0x9bc076c0d5c038c1134d6c1313071902ba04081a5f5f42181a011664c004c00ec03bc077c0042d2c030302190245050876423c3b3c44020314010083c439c475,0xe6c2cb2fc510fecbf0cbc7f094aef0c292f009d6f03fc140c140c1e5db3fc1d9cc1902fcc20066e801064176a6999795a504031485368c1ac0a76d4f051627c1,0xe065dcd0d7ced202e21087c0afc0b3c50a1b1903aa0006cb060616410018573b3b1909101cc017c0b99a24c00a0a0a2d0a10190245010800a6d22142f067e666,0x406004803c084843b0210fbc0f7c0abc05ec000c10e0e0f580e0319020d0092050683af00c2c40fce74c977c9f0c314108fccc29dc20dc2c8c04823b003182f,0xd5c152c153c174c0081013c301c376c283c13bc332302f4fc02f0719021c0081c105060100746c76441e1e1d02183ac0a99da440c00329292b030319021b0047,0x40504021a02af02721c853fb174010083968c632f272d0318a5c02ec02ac032c0b3c00e4148430c0519020a006f04068dc06cc06bc06bc08bc0050314002bc0,0x73411e0f011670c11bc108c13cc195c10e31400e0e0419024f050815777d410d06011634c4bfc385c3c2c38ac41c4f561b1b0919025c0508871c008b8b808094,0xa041c00bbc1bbc17bc199c1d3c1320804005b17c130c031c01e491060d860d80ad68cd5b1d90cc00cc00cc0dec00cc0dfc219021500fcc00006411c85001553,0x37287b31c0079c079c078c078c078c005031c853f706f6c7274100504383739363b0804043cc03ec035c035c04ac0120604874124c9d9c8a1c8a1c841c90dc0,0xc24ec207037252c24ac247c24dc24ec20703873d43c07ac008c0553e061680c480c373c313c4eac412879c14121319021ac004080179c076c078c07ac078c005,0x295797c0bf03c02f031013ca19ca26c904c9a0ca15c012c011c0a5c016c0161902d4c0050801b3c1b3c1b5c1b0c1a9c106037241b31c85000152c244c247c252,0x51c13f1903130085c7060641b31c000138153446152e191207117dafab8b851d040419200d19023201089f9d9d9b9a04031a7289cb89cb74cb5ecb50cb090341,0x1a728741b0c1a5c198c198c1d0c1330804c4c0abc5c4c5ddc2bd9f0716004ec029c4d7c1d6c14e05107643f0873cf0203bf0893cf0f247f053c138c451c49bc3,0xacc1abc106031a7287014d6f37c07b5716011676c647c6f5c571c632c73f62a43f3f071902b906087201014ec04bc047c047c062c0090604b49f9b9c9c9c0403,0x115fc921cce1cba1c943c9bbc15ac059c079c136c21b1902b2c3050841b319c01dc024c024c023c02006040140d633d62ed642d761d883c10b04bcc1aec1b0c1,0xc0bb67011141c375c465c447c312c309c02f2cbb51c0021902b6c00808b41e7287411ec01ec019c024c029c020060493c2a3c0f1c1f4c338c199c279c1bcc00d,0x2bc522c243c42dc219c201114dc491c88fc8cfc4c7c438c216c016c02dc241c201190219c50a0819c01dc024c019c02ec0200604010001abc09388c06cc1af8a,0x67cc1c1c1d2ec01de8c019023d0057c00006830835321e070609166cc038c021c03dc07bc0051d1d050529190223000802833d1aaf761c853fb179c4d9c1cfc4,0x120201c1c1f030304b2c1afc1a5c1a5c1c8c1060319ae77833d1aaf013e3e39393f0604043f3e39393e060404009e36c13bc03bc02a4c10d1cbd1cbe9c915c9,0xc8cac6d2c5a1c81e1e1e4ac01e9719024a00a1c00106ae7783ecc290cbafc9e4c6dbc157c2031655dcc3d13ad1bbd6dedd4199c41bc4534a05190225c7090801,0xbcc1050887761c00016b6b63636315050400393535200b0b0b011812c0a5999914c00b2020200b03190205002b04060101001cc092c183c083c05731104fc84f,0x70c39ec307165bd5d1caadcc89d2dcd671abc47ac4676b081902d8c8080818c08bc269c294c129c042c0091622c831c575c5f5c6b5c828d3c0c0c02a29101902,0x5dc242ce61c280cd1902dcc000c9d30006af41761c85007f7fc0b8c058c0918411164dc22ac13ac1d8c178c220a7b4202017190278c00308e3c07aca69cb78c8,0xc123c00810b7c7b9c77dc6bec506c8abaaaa18c1ab1119020800fac105060100d2c7abdca8d0add0c7c488c410e865f0f065f00057f08e4cf05f69f061c25dc2,0x959a30c003292629030719021b00470206006f6ac00cc00cc05d1f10c0c1c0c154c1dfc0cac116161685162c1902120022c00106831aaf41001ac048c250c150,0x3061c0000b1c1b3c58dc48ec454c2671037c935c9b0c76cc58cc99c9d9b1ac29f611902090029c50206011b1b19191b05030400746675441e211e051829c09a,0x1012c2b2d2d2e0e04040090a9ab733a31300718fac07cc074c074c009c117505a5a170d19020a008a]
def t2_46 : T2 := T2.S 2 26 t2_44 t2_45
def t2_47 : T2 := T2.S 4 17 t2_33 t2_46
def t2_48 : T2 := decT2H [0x940405041c59c041c038c041c059c00c0604a83f403d3e3c400504048e827a7d7d820905046b49423f4249020404185dc04dc03ec053c06cc00606043b9370ad,0x202001c02060214a097979da40403a86b4e4d4d4e520303971800524c4b4e52030318a43b1b191b191b05030453c03dc036c03dc053c00e06041c008f847e84,0x5c137c074b407181cca93c722c720c734ca3737c0b8c08ac02b1219025f002cc105060214023f6b9718000100242a1a0c0702165b3832585e02111602020319,0x9c1c0c023c01d0713151d1d03020001010accc130c18ac091c1c0c1070da50c0b151903cac002080214a83f6bb0c1a8c1c3c1a7c1b0c106030088c1a9c222c2,0xc164c158c31b3cc004c030c01b0d19026000e4c004068bc06bc06fc06cc08bc005031400514f3b1c200916a96368a0ac03221e03030b190205003e010602148c,0xb18134271902200003c002061c41c030c02bc03ec041c014060402c2a5c1a1c1e5c102c21d0804a83f6b970100c3c178c194c1c9c0a82cc0b40c1858c365c1db,0x819021a00081c00a2c1a8c1c3c1b3c1b1c106031c004e4e504e4e03031ca83f1917191719060304009160c013c08f6218440b1896c3e4c293c2bcc298c33562,0x242109090d19020d003801061c002773633d030794744a879404052a06040219026704081ca83f6b1513171315080304091f170c0707363123323603030e0303,0x115141513150803047064c109c11ec16cc063c01d090cc28bc1cdc06cc00cc2272919c022c02715190245c103081c00004c482f1417071600c08485ba02c009,0x1800011a4f7561443c0316934d4c76980421290404021902650408021480c073c06fc070c089c00503a88e4e4b4d4f520303741800524e4b4c52030318a43b93,0xc1a7c1c3c1a8c1b0c10603000ec03cc09b81351d4c041892c2bac1a2c1c7c194c20f5a764c0e0b19021a008f040602143ac2fec1b7c1d0c14cc20708043f8e74,0xc00503140f5a6b5d37390716933b4e7594042a280404051902610208211e1e1e2201031412372e1b07074d47273b4d01011401010519022f01080214a83f8eb0,0x81c02c2e5c1a1c1a5c102c21d0804a83f8e74010045c03cc044c0aa4c5f520d18cdc0b530c00ac0cdc008665460080c19022900b202068bc06cc06fc06bc08b,0x8c0718afcb54c9b5c871c8afcba3b1c058c102c1a317190214008ec105061c001942c06cc006c0564d03161ac301c20bc2a5c237c32695ad232307190229c005,0x606d06071c08060819023501081c00a33bf0133cf0e13ef0053df01f3df00b031c004e4e504e4e03031ca83f19171917190603040085c199c213c2ecc01dc039,0x1c004ec393e860e4e3d50e074340f01a3bf0b5e1fd31f0dc3ff0bcc04fc17fcf56c1e4c00b1902dce509081ca83f8e15131713150803040a3d2f1907076d6247,0xc1bfc099c01116c0c220c137c11cc2c0c22d22c047c02d2d0d1902a0c104081c003525c04cc027c0888f0716a1c08cbf60c0a9c00d6d660e0d05190234c00408,0xc12d08048eecc8a4c8fcc8e9c85ec905c00a0487828787930405048e6b18007ac06fc06fc07ac089c00503183bb69370010115131514150803046d04c1d0c173,0xafc1bdc1c7c13108043f3e3e3e3d40050404b1fac31ec416c415c44ac4620904888787878c040504b18e6b7ac076c07ec073c078c00503b3c1b3c1b3c1a5c1d4,0xafc19dc1c5c1310804b18e30353231340b040491d3c1e7c05ec19dc0791dc09f03183ac60ec56ac5dbc4d3c65d80c01dc05ec05d071902f9c006081c9dc199c1,0xc1afc1afc1a9c1c5c13108046d001f1f11030301169cc190c190c19bc1d0c1212f2f212113190201003203061c007fcb5fcb5fcb7fcb79cb09031c3fafc1abc1,0x1c017c017c001c0b92c06041a1a1b191b050304bdc1afc199c19dc1c7c13108041c00a7c1acc1bcc1b3c1b1c106031c3fb185c197c1a3c185c1adc13d08049d,0x201c020105190232030802143f8e6bba18000101143a3b311e1803163c2511474f01151b02010219023203083d3c3c3e460203148e6b4f4d4b4e520303ba183b,0x64c247c230c24dc207030c8e687e5c23302507188ec04ac04fc038c0c5c00840333e070d1902630208413e3c3c420203140f4d3d3112170316a47d7bb305c002,0xc06fc06fc073c096c00503143f8e6b0130b57e732a3f0716ddc082c097c0f1c020c10c553f0c0c0d19027e0308201f1f1e210103143f3e3e3e4002033f8e56c2,0xc00d46523d0d031902b104080727231f21141214051825150d1131000d0f0d00031902210108140d2321211613051623150d2a2d010d0f010103190222010875,0xc073c05c8d190221c101081c000b8c6a5e242f07168ac044c045c0aac0c4c00943380a090d19026702081c3f8e6bba010128b3a67ea46c60740518a461335d07,0xc195c163071902a8c306081c0078c081c076c073c078c005031c3f2e332f2f320c0404339ec1b8c02ec1c5c0902bc0b03b18ecc5f7c43bc5bfc4e4c65c91c036,0x1a11190231c003081c005ac557c54fc55fc55cc508031c3f8e1317141315080304bf2fc4c7c3e6c345c3c2c17fc168c10818c1c522c4a6c26dc2c6c66b28c17f,0x1c0010422d432e310516452d2c525703191503030319024602081c3f8e6b012e33302e320c04045366c023c017c063790d1646c1a8c0b3c061c191c11a8e791a,0x8c00fc0beae3006046b9718007ac06fc06fc07ac089c00503183bb60101292b27272a1004041671554b633e4146031872483f478b062b282406021902690408,0x1317060119020e00280406a6979796a504031400302f28181903163c1f213a3f01111001010219020200290206211e1e1e220103143fb16b9d9ba0999c0403be,0x1187e55513b890725232a070119024605081c0079c081c077c073c078c005031c3f6268686159170504b16b970101003133312216151201184d3636274b0613,0xc184c072c0011661c45cc280c218c487c44fa8c0bcc0534f011902ecc109081c0073c077c081c079c078c005031c3fb110121210110602040a5a51553f22231d,0x318341d1b173603111211030219022902081c00042e2e2718180316381d1d383c01111101010219022802081c3fb16b01101212101106020429c0a4c2e7c29d,0x3b3a31181e0316430f253b4c041c150202021902330308211e1e1e23010314b18e4e4b4d4f52030374183bb6930101010c0f0f0c0c080204002e2e2626181818,0x211e1e1e220103143fb18e9d9ba09a9c0403bfc1acc1afc1a8c1b0c10603c9c1a7c18bc198c1c2c1330804b5c19ec1afc1b0c1c1c106033fb18e741800010114,0xc1cac187c10718efc57fc1f1c2e3c102c653a1c145c187c156051902cbc30708a6979795a5040314111e2e271c180316381f1d2e3a020d110202021902290208,0xc022c011262c11110719024103081c00007aa6673424031631c1bfc0b9c004c151c10e41510e0e0719020b007504061c3fb18e74010172b4c4c7c4c4c478c36d,0x7a5e342d07167ec033c038c079c094c018424919180d19027602081c005fc54fc557c55ac55cc508031c3f302f332e320c0404113547301b1503161fc0afb113,0x2cc19bc1a6c00ec0bc0216aec365c2a2c27bc3bac34c26c038c04d4c031902b700f2c007061c0073c076c081c078c078c005031c3fb12e30332e320c04041562,0xc1fbc187c18cc33574c04dc067c0330719028e008cc105061c001a434842262b05165218274554031f1c03040319024502081c3fb18e01141417131508030400,0x101010114131514150803040017c23fc21ac259c159c07fc067c0081869c352]
def t2_49 : T2 := T2.S 3 17 t2_47 t2_48
def t2_50 : T2 := T2.S 2 17 t2_32 t2_49
def t2_51 : T2 := decT2H [0x8e0305044a02147fc079c071c073c07fc00503857fc073c071c079c07fc0050362024818e1c1efc12ac2e1c1e1c10f080481e1c1e1c12ac2efc1e1c10f08045e,0x5a30c05a47c030c0af30c002185fc02fc0772fc05fc0001758170001190247c00608c0c1aec19bc1a9c1c0c1060387c0c1a9c19bc1aec1c0c106036489868d89,0x804649fc09fc0abc0a0c0a2c0030704b388c08cc099c08ec097c00c07040287026402b31ce9c1eac121c2f6c1fbc10b0804858686918d8a0305046202b14864,0x907048847c04ac058c04fc050c00906046502b41e47c04ac055c051c053c0090604460048da48da1bdcd1da3adb380b041e024687e1c1e1c10fc2f9c1f3c10f,0x9a989d9f04031a7ac077c074c07ac07ac0050387024a1c00021c856273c472c4a6c47bc485c42f09047fc088c091c086c08bc01007048dc092c0a3c094c099c0,0x77c07ac0050364024a1c85000dc06ac138c2b4c11fc133c0ae08c049182fc66bc458c401c42fc60733c078c05ec0077f190226c1010882848d86860505044b9f,0xc109c1cbc0a39707c00318bdc4edc242c343c3bdc4022ac036c007c002051902cdc006089dc49dc40ac5adc4bec41209044b9f9d989a9f04031a7ac07ac074c0,0xc4efc3e3c1c8c1d1c15b18dac9bec54fc6cbc538cab3fec11bc211c2b46d1902a1c4020802b4021a8787c484c4e1c4a3c4b3c41d09046402b34a1c00a547c1a0,0xefc378c466c40dc2adc23ac20218c1c41fc091c17ec0edc40099c1f9c06cc10001190266c409088c8a8f8b8d020504b484848985890505041af2c0fac3d9c448,0xb40ac00d18ebc33dc269c23bc2f9c30117c032c01cc001111902e6c004084cf4c1f3c12ec2fdc105c20608044b7ec077c070c077c07ec005031a87641cc1c8c4,0xc42f09044bdac5b9d30ad497d3e7d014c8ecc8e6c752c018b1de0bcd64d049ccb1de0014c83bc741c80022c01902e7d003081a0101c034c1b7c144c1e5c00fc0,0x22c0190260cd02081a871fc5a3cfe1cf00d05ecd4fc6fdc6eec552c01821d84bcaf7cc35c921d8004fc6a2c5b0c60022c019025ecd020863c472c4bdc475c484,0x7dd8efcabfcda3ca19d95f60c6d4c5b2c65f2cc019023acd02084b87c488cfe1cfa1cf60cd2ac6fdc650c652c01867d8a9c9f4cc49ca67d80076c6a3c550c600,0x81aa2c389cbb5cb7ecbd1c95fc408c58ac42918efd104c791c999c7efd104b5c40dc48ac404221902d4c9050857c48ece63cf93cfdbcc1ac6a6c6c9c548c018,0xcb02d2006bc2fac46bc2008dc0190272d001084b42cfeada12e6eada3dead4dfeddbd4dfdbc11895edc5d8a3d2c5d895ed00a9c990cda9c9008dc019023dea03,0xc31ac35fc4e4c2a8c2e4c20218bbc4d5c18ec1d5c1bbc403bec0fac0bec00301190262c40908a7c553c8c8ce54c872d047cdb8ca47cddbc11894d173cb00c774,0xca97ca3dca43ca190a04495ac05ac066c059c05ac0020604885ac059c066c05ac05ac002060465a1c09fc0abc09fc0a1c00307041e02870264b34a74c11ac3f9,0x80487648dc58ac962cd96c6f1d15bce17cdddcf1d1849ce1bc714c525ca49ce2a01c344c47fc12a0b19021bd20708ffc1fec11bc2ffc1ffc1060804663aca3a,0x673af00f37f04937f0700c046502b41e8777c6c0dbc0e4c099c0b3bca71518c2c17ec0b2c06cc0cdc10db3abbf0d131902a6c00308e9c1e9c124c2f8c1f5c10b,0x14c3a9c2d1c28261190262c603083ac4afcf97cfa2cedfccb0c59bc65dc6351830d8e4c939cd47cba9d887edc608c65dc67e2f19025dcd0508b51136f01136f0,0x14c00c049ec09ec0afc09fc0a1c00307048855c055c062c056c057c004060465b41e00d3c1c7c6d8c680c6e2c58fc2ffc2d1c2671891cbebc4a3c6aac5dacb81,0x3c202088803c0cec168c1d4c186c16cc0bac06cc02c1884c25bc021c15fc097c2126cc01ec06cc0121f190298c10208651736f02836f00538f03636f08136f0,0x1894c404c2bac1b2c1b5c415afc0e5c0d2c01401190280c4090828c029c240c2cec0e2c1a2c0b9c052c133185ec4f0c163c257c37fc422a2c08ac0b121311902,0x80489f2c1f4c111c2f7c1f7c10b08046649b9c4b9c4fdc4bdc4bec40c090488adc4adc4f1c4b3c4b2c412090465b4eec0dec293c30ec36cc413c3dbc2efc202,0xecc2fdc2d5c35ac28cc25ac2a4c0182ac336c0bdc037c02dc30cc7c095c0c7c00c901902e1c30008e4c1edc1fec1e7c1e9c1120804fcc1fec11bc2ffc101c206,0x3f1fdb302f12f2b02f18eb102f183c01863a203f1cd8902f1949b01f17d8802f1f1a503f1b4dabfa7f08d3001f12eaaf0b4dab11902bc5b03f10908e5c0fbc2,0xc05dc2dfc383c20ec2b7c037c0afc00b182ec980c65cc695c651c941d8c059c1e1c0431319024fc205084b1e8764f92a01f10c9e01f18ff002f166a901f14840,0x2805c2b8c23bc2291d1902cac405084b1e000184c12bc503c75ec57fc4ecc179c1dcc129180bcfe7c95bcae0c926cf3507c27bc218c2353b1902b3c404084c5e,0x3cc4d9c1b8c198c1611823ca85c504c6d9c41fca37d9c1f9c11cc23967190271c402088851c166c565c7d6c5a4c405c254c1cfc11518dfcedac94dc974c918cf,0xc4adc4afc4120904b44b1e870059c03ac29dc216c2d0c194c07fc094c0011890c43ac24dc216c292c41794c0a7c094c016011902e6c109085bc1dac4cfc538c5,0x3528c2ecc1eac13801190290c40a086514c63ed3b9d32cd3a7d0ccc7c9c814c81b1855de9fccb2d09bcdcbde415cc85fc714c841171902e8d00708afc4afc4f7,0x1e005f46c046c04ec027c07383750e18bac0940ec0a2bac004776775040b19022ac003087cc16dc5cfc50ec55bc4a8c1e6c1eac10118d3c96dc4c3c50ec5cdc9,0x8fc821f8c133c2f8c12097c01902d6c700085ec2b5c3efc6b5c39ac70ac6c0c40ac684c018dbc8b8c57ec3b8c5dbc81aeac034c2eac01ab01902b4c70108b44b,0xedc4f4c5a5c3a8c3a6c30d18c9c645c28fc243c2c9c614a3c1a2c1a4c11407190208c6060897c2cdc5eac6cdc5b7c71ec5e4c41ec5d1c1186ac85bc33ec35cc3,0xf05b96f0db42f07aa6f05792f00e6ff05792f0ddcb1837baf0f191f07b52f0f891f03ebaf0bac4ddd8e73cf0ddd8bac42bc61902f4abf002084b04c2efc46ec5,0x51c24ac71cc64ec76ec606c3e5c304c30e18bbcaf3c32ac6f7c3c3ca6206c323c204c35e0b1902c8c606081b3ef0d042]
def t2_52 : T2 := decT2H [0xb5c10603bda1c19fc1cbc1b5c1b5c1060383469997a09da10403169b99a09d9d0403bc3d3c403e4202031485489e9a9c9d9d0403ba18009898a49d9d04031881,0xcb89cbd4cb090316879028c10063c06163c0161467c4a6c381c54bc54bc5282bc028282835190223008bc00206bc9a959c9da60403140101a7c1a2c1c1c1b5c1,0x11e540042244201146f5490898b0824060706011902010048050601246100421e420514ac8513c010c010c0062a0606060719020700480206463dcb01cb9a]
def t2_53 : T2 := decT2H [0xa1c1a1c1cbc1afc1b5c106036046a5c1a1c1c1c1a7c1c4c106031677c077c080c073c07ac00503bc4d4c504c5303031462489bcb9bcb74cb00cb89cb0903ba18,0xc948f00cc020df76d00cc0e8c811bbc0c3c0b3c0fdc019c107022a0b023e1903d1df0008a7c1a7c1c6c1abc1b5c106036145aac1a7c1c1c1a7c1bbc1060317bd,0xb8c19fc1bbc106031702bb469d9b9e97a104031664bc46c239c24dc230c281c207031401010198cdb73bf09c4bf02ae904dfb18791cee1c818ad3bf037c695e5,0xf4c9b4ef803bf0cedf5ad841544ccb27c118acefa3c59ddeeb39f02b43d8c7cb3a25c111dec1dcc1a5c2e9c084c2191a070cc00d1c19039ed8020845b1c1aec1,0x89e7f4ac0b1c0b1c057c038100a05060f0105040001111fc027c05bc05149c00400005b05121903b6c0010802bb654652c249c24dc230c265c20703160101,0x72c084c06fc082c005037f166401d5d3e3d0aedd7933f07933f0d2e8dace100d121b5b20251e000c11aad7c0d7eedc2bc729dc4c414070c96523c31903de33f0,0x1dc40d0dbcc15f18b7c8c2c0a0c5c5ca3053c4d2c14263116c94b78ab4160203140306190362c40208458017bd46010151c543c56dc52fc58ac50803bd4672c0,0x6345019cc0fcc470c6f6c24bc20d0cd3c02cc01823c52ac037c36dc62675c2e3c03239c011395b6e53661302030e070f190384c20008450187c18fc800cb55c5,0x7a9fc006030373090c1903aec002082dc248cb61ce36c79bc51a1581c2631850cb11c155c7ebcd2ab2c584c23064110f1d1515220801060802011903cdc50308,0x521158ea90ed6b39f0c5cd9634f09dc2f8c006c123d471c22dc31903ad68f001080101019a7778c0a5c0a4c036c01b101310131e03070500011164c06ac0b5c0,0x156ecf2e3bd36f0e264f0e164f03252f088ce106ec219c099c0aac27154c1dfc0a6]
def t2_54 : T2 := decT2H [0xc118c212080402834602b861c24dc23bc230c265c2070316b8c1b0c1a9c1a7c1bbc10603024602b80216640214859bc1a8c1f1c1d9c1e9c123080402856248ba,0x408b980cdc0a5c113c1bec001c087b7171811c6a9c419c505c5d8c60301c03ac00bc004341902c1c0030865b8c1b5c1abc1a1c1bbc1060383bdc1c5c113c2f3,0xad0603190292c00708475bc24dc23bc239c261c20703178bc353cacfce73cbabc97ec47bc37ec451180bdf71d407d618d607e2117ec481c57ec411771902bcc9,0x504b8767a837d8709050416877bc198c1c7c1b1c1c9c133080464a39a9596a6040314017a99c026c1c6c08cc0a988a6021826c3eec11cc222c2a5c306a90bc0,0x4a4c5303031456c24dc23bc240c25fc20703857cc074c071c079c07fc00503620dc024c027c01ec02cc02006041dc02fc03bc02ec03cc018060483848d878e04,0xaac0fec0b8c092c2011fc010c01fc001171902fec00308877c8ac0cec0a4c068c0978a91091819c217c130c11cc163c20697a49d060b19026ec00408644a514d,0x19026a02087cc076c070c077c080c005038764277562746a3a45380818ac587454bf083a2d3a08071902720208b836c158c147c1fdc01fc02ec01fc01b1844c2,0x550218823635328b022e2e2e0201190283050801bec1b0c19bc1a9c1c0c10603b8a09b969aa3040316872b7f7b776a353a350818bc62715a08c0003530350007,0x67cb5acba7cb44cb89cb090383aec1a7c1bbc1afc1b5c1060360467ac073c078c073c082c0050316bc75c06ec078c073c08dc0050314856248417a7b73815556,0x32c04fc232c032c032c03bc21902b50040c300060176c072c07dc073c082c00503bd833dcb0ecba7cb6dcbd4cb09036046160185c19cc110c2edc1fec11f0804,0x25000efc0050645aac1a2c1bbc1afc1bbc1060317bd01a7c1a5c1c4c1afc1b5c10603bd8360460155c1a0c4004ec231c04ec22dc0140dd1f5ce5fd55ad461d5,0xa832c01f03052c0b2219036bc2000875c072c080c075c07dc00503614517bd8301014ac010c200c8c068c8c00614adc87cc7fcca95cab1ca278ac02728271319,0x62c1460519020bc2090841c240c264c246c252c2070382614501eec4afe2c21bc62458c2f7c03830c01193c0b4c426c656c328c2100e88c022c0189a11c041c0,0x718e6d34bd2acd731d578d85533c13bc0efc0542b190250c1050818111903078285c0adc357c1d5c3c6c174a6c0ac01187fd751d57dda9dd8cbdc4598c1a6c0,0x273007ec201064514c06ec1006cc0526dc05b14a6c813c8fbca73cad3ca88a4c0868687d9c019024d00f3c0000617bd010130c08dc263c09cc2fec01d5bc061,0xdc01ec00b2f0b0b0b03190207004d04069f989899a60403bc14010101bac042c30074c19a72c156141ed222d1d7d6f1d589d64dc0e5c14fc050c04ac0dec019,0x76c287c21d7a1d1c1d1d19020b00ac020646288c00541b540d14ffc0c9c055c13dc155c1134d13131325190203006701061687bc246000421e420214b18b14c0,0xadc280808085c11902830026c5000616872482005624560d146bc048c0a9c09dc0a5c01a4c1a1a1a1b1902040070010601472bc0009032900b14fbc1adc18dc2,0xd805141442f05c33f0f850f0894ef04250f0f6c1d5cfe9c1edc1f6c10719025ac10091db0a064633c226c700a6c4b9c1a6c4e3c01437cd03ca48d075cf30d080,0x3c3d3c47020312647ec073c071c06cc08dc00503bc14854c08c0059c579c0c1455c018c096c088c092c01a5f1a1b1a0d1902b602080145cdb4e400e2d8fccae8,0x11115c113c17bc18a93c122212126c0232a190370c3010801c6c85bc5a0d2c3d3bfd3a8cc101089d4f0d31bd9c8c963da9d9da5f8c6a60919025cd40808463e,0x1d19028cc00808820263451702bb834601373a433f440504047ac075c079c06fc082c0050383461664bc13c1c0c081c14cc34ac385c29d100403040d04060501,0x63cd0ec2642ca8c0270c19033580f0060863450173798e868d0705048280c03ec244c18bc0a10a7201184949f07c47f09e56f0a052f02658f001ac82c01bc001,0x190355cc05084033f022f1f0892701f1dd9ef07d7df0bdc007c1a13ef033c01826f6f0b9dff49df0ad2101f116547ef04140f0dac135c011b4c586ca9fcd77ca,0x803658346160113c026c046c039c043c01706040186c491d7b3dc7ecf29cc6692abc5321893d764c3c4ce78dc27c3cbbec522311174269a3c86062d012c0a01,0x17bb6583460118c028c043c037c04cc016060441c01dc0d1c0c3c1c3c13dc12710a4c09fc0e5c082ecc001010187010b1902c4c1030864c54dc556c529c58ac5,0x43c0170b1903f4c2040851c417ccc4d823cef1ca80c44fc0dbc406c11826eaf0d9dcf075fff028f9f0620f01f101b2c5e3c957c50102d11902f2ca0108024502,0xc59d104cc34dc307c4a4c000c4312f3200c1312b190284c70208bbc8c07dc0fcc1dcc2dbc2e8c11c102c25354a0a140a010111e5c1f9c18fc263c05ac20f0505,0x2b5c10408d4c5fbc46cc818ce17ce28cb3a102b548d6dc06b724b02021121c72bc7c4c80fc2d5c7150f0d65c27c10190396ce050882c205c213c455c758c7c4,0x190317c905084578c072c079c06fc087c0050315bd834616640139c0ecc104c377c2b3c17bc02fc058c0131806c72ac563c556c57cc8027bc0c7c09dc0021f19,0xfc0061e1e1a06071902290208010130c315d031d4bdca49c8413cafc323182bd0c9c19fca71d4bfcec853c40ec02511a0c0acc0f5c04cc009c10f080d590803,0x8431c736c0182addc7c37bd2c1e35317cf85c77136c011961bc073c017c049c034110329170819039ecf03084517bd8346011b3d463a230b0b0f0318a68a969a,0xc0181078f06ad1d64ef02492f0bbc0f73ff05ee0d8c038c0117ac0b6c077c07ec00ec12c00424c0b031903000ba141f005066345016cc6d0dcd8e323d318cf76,0x2a10608010184c034c09ac1e7c1e7c119c134106fc175c1fec13bc0f0c10c090917c00a171902f0c102086ddcc877f0fd95f0e350f01f40f013c1c9c0a2df39,0x31e090e0d000211e4c3e9c3efc4bdc0e3c445403f6cc14e6819030001b4c9010616012709c00dc0af86292e3c011801c29dc1edc1ecc19ec21c7a73651b0319,0x84e432dc9110b18262c126c1a537c0123d041184d522d639db7ac7ded9c2c073c063c09ac92ac13319039ee6050846d5c3f1c2d5c469c96ac97fc7cac0100905,0x6d726c071817c179c083c067c074c1128a858b1208190237c004081a535d5142201b1f0518a980767813c005272c2805071902470208140166d037cdd2d77ce4,0x16069c060c05dc025c0]
def t2_55 : T2 := decT2H [0x2cc0202cc0241409d695d5aed95dd85fd80fc0dcc00fc010c00fc010c119021300fbc00106871c008080948b8b0405049d9c9c9b9d04031a024602b81c856248,0xa851c016c0404f190290c002087ac07ac079c073c07ac00503831a60c460c42ac5e8c4f9c40f09044602b8641c85007bc199c1d3c1bbc1bbc13208045c0dc100,0xc07fc35fc283c1e8c0973fc00918e2ceaecdb9cd7ccd35d06f49c05bc1f1c06e1f1902f0c10508792cc04ac1afc051c0a83f7a151806c759c6a5c68ec6f1c741,0x2b90265831a4639c3b4caabced1cbaac96bc485c348c40ac01810df92d4f9d588d52ae12baac490c5cdc42b6ac01902d5c9020802b70265021a0246b84fc0ba,0x40802b97e80918b8f0405046509c7bed926e522dcacd1e1c4f1c148c5481886dff0eec5f0f1e0f0bfd9f06dfcf0717dcc6ccf15cc71ecc019021dd205080245,0xc04cc06bc061c069c002060445b98080918b8d0405046510c04dc1c6c2bdc171c17ec002c06cc011184ec792c595c500c66bc84c7ec0fac091c04c211902bcc1,0xb5c1060365831a52c952c982ca05ca55ca4d0a043fc0f0c114c38bc2d1c191c04dc072c002181ac79ac4fbc4e7c4e1c71191c0d5c0b0c011031902e2c108084c,0x3197fe1c0c3c11dc170c0642360171897d1ffcf60d285d1d1d31c28c069c02dc01cb119028cc002086647b8c1b8c1abc1a1c1b5c10603b9b5c1b5c1afc1a4c1,0xc1020847b901c031c137c290c113c12bc0a61ac04718fbc548c49dc495c4b9c6042bc070c03cc00481190216c101086501181902076ac566c54bc533c56dc508,0x5ac4d2c47dc4b5c42e09049bcb8fcb43cb33cb97cb09038428c083c16fc2d3c157c14dc017c047c0291886c56ec3b9c3c5c329c6024dc082c052c0023b190259,0xc83b64c0d2c088c03b11190288c10508650122c069c143c2b4c149c147c016c041c04f1890c5a7c3ffc3fdc352c60447c077c04cc0047919024dc101084739c4,0x8fc971c472c331c4021803dfcfd471d640d61be21571c472c5b1c414031902a2c90a081b47b91cc03ac19fc2c7c14dc164c0b740c00818d6c704c64ec64fc68f,0x8a1c3e2c9a5ce3ccb53c957c43ac335c4c7c01878df7ed538d7ead645e21a57c473c579c41aa1c119026dc90108841b81818d868a05050473c329ca95cef4cb,0x304ec093c063c0300519025bc107084745c045c05dc04cc054c0090604703fc07fc057c021c0756a6f07184fc185c09fc087c07ec10975807b090819022ac004,0x63c40918eae50fdedfddc1dcf0e9e4c0cfc5c3c73bc7e5c01019025ecc080887641c00011ec024c122c28cc12bc14ec008c038c003188bc5cfc303c409c41fc6,0x4c601186cd8f0cc01cf47cd32da26c022c605c63dc625c001190201cd0b0882848d898d04050446b8876672757173100504f2c2d7cacfd08dcebacacfc5dfc3,0x7a7b777b0c0504b8b46dc191c18dc132c14cc051c03ac02618d7c250c187c129c136c3254cc047c05ec02525190257c10208e9c3f0cc91ceb9cd1dcc22c63dc6,0x3bd969c03ec645c6aec669c03bc019023ccd020843c043c055c04dc04fc00b060446b88798c198c1c7c1b1c1abc13308046400c01ec01bc012c01ac026060472,0x78c078c078c079c079c005031c856219c024c027c01ec020c020060475757b75760d0504dec39ccc7fce07ce13cc3ec637c6cfc539c0187ed8d4cc9fce82cc,0xcb50cb89cb89cb090387497dc015b92eb8381431c923c9b6ca26ca28ca19c0a4c01ac01ac019c0fcc01902d2c0000801b5c1b0c1a9c1b3c1b3c10603b8874a1c,0xa9c1acc1b3c10603b8644a1c850001b1dcc043c1fec07bc09f7a81021843c349c225c2e6c15ac3039f04c0bd030319027ec007089e9b989d9f04031ab874cb5e,0xb7d2c057c309c582c3d1c2fbc08dc009c1071806cd5ac90dcafbc9bccd2036c1a6c128c1230d1902f1c2060865bac1b5c1a2c1a7c1bac106031ab801b5c1b5c1,0x18863ff042ea94ecd7ebe542f055d7c9decb32ca557719026ed405087889c0efc07bc056c0846b921118a5c37dc2b2c2b7c2d5c30da1b9920d21190263c00308,0x808b7b5c1b5c1a6c1acc1b5c10603654b7dc07ac071c074c07ec005031ab8017ac07ac074c077c07ac00503b864016dc8c3d52ade08d819d4d7c9d0c77cc951,0x6fcfc509c740c66f0719025ccc090887644a1c0001010115c1b1c35bc5e9c311c31ec1a5c01bc103189eccbac8f5c8f0c811cd2153c1cfc162c12205190231c3,0x190204c10308b887327b8a7d72423e3f071828c0a09f933cc01242464613081902840308fec496cd61d21ccfedcbcfc593c45cc5051815e391d848d990d81fe6,0x11c0a38fa9556e720d18b822565809c001553c3801071902aa020801a830c149c149c1ffc022c035c01ec01b1850c2a4c000c1aac079c20522c00fc026c00517,0x801018cc011c304c549c3e4c22fc189c022c10718d8cca8c99ac9ccc978cd372fc1d1c139c1370d19021ac306084b7dc078c070c077c07ec005031ab887644b,0x74c3b0c804e1c1a6c1e1c10322190281c404081ab88725c131c43bc4dec35ac358c172c156c108186bc60dc381c3c5c2d4c61658c139c156c1100719026ac306,0x27c591c428c4afc1ddc1e1c126187cc8c2c3c4c44ac4f8c85f13c2e5c1e1c15a25190282c404084bb4c13fc588c567c57ec4e1c11dc2e1c129186fc853c369c4,0xdfc328c305c10219022bc60a08644ac1c006c379c2d3c271c2eec03ec1f1c00518d8c22bc0c3c00ac008c32beec09ec0f1c02c0319029cc2070801015cc1d0c4,0x4c617189ed8e0cec1cfe3ce23d964c143c6d1c684c664c11b190245cd06088764c14fc35dc671c466c4b6c28dc145c20118acd14ace71cde7cd0ed205c1b6c2,0xc156c1d3c10218aece3dca47ca2bcaefce85fec1a1c227c285031902b7c409084b1eb8876481c3b8c3c8c39ac39ac39e0904eec37cca4bcd6acb21cb43c6b4c5,0x7df039c98fe2a4e48fe239c998c919029e46f001088723606b5e5d363333071802c07d7d6f03c00f3639390f0819026c0208010001fbc1bfc4fdc640c532c4fe,0xfc009c06e866e031832c0487b4133c0136e566e130219021cc0050845da883af05547f04f3cf0a53cf08fe27be08fe270c818747df0c84af05d50f0c94cf08c,0x3a1ac0ad]
def t2_56 : T2 := decT2H [0x3401f1482401f18a2901f144c00d041902614502bb835b5fc0009017900b14a2c52bc520c7c8c6c8c6158f1515154019021f00a502060283601a46bc1c856248,0x31945bd83601a460139393f3e3e0604041541002106210114c5c1c5c15ec238c243c2233e2323230b19020800440406013b3b4543440404041df9f01df9f016,0xe2cefcc314d45ef0ad52f02076f0fb71f0e571f09dc028cc98c09cc0a7c00cce1902fac2003ad0000645bd01011c1c1f202003030440c23ec266c24bc24ec207,0x26c121c5a8c151182665f0685cf01472f07269f0d17af09ac01dc921c59bc89ac0e3c0190202cb040818100d19040782196145bd830101fcc945dc00e0ce58c3,0xacc362c1e2c3bfc175a9c0a0011861d749d5d7da4ad88fdc549dc1a9c072c15305190212c209081811190307821938383e3f4006040407c41fd113c770d2a8c9,0x63636b6b1505040101ebc0c6c300b3c1a7b3c11314e9d1acd097d6acd5fed53ec00ac23ec03ec03ec05119029200b1c2040645bd010138383f3f4006040493c0,0xe13775f0007945f06ad57545f01b149d5b01f1403201f11da501f1589701f1669701f1e4cbfc3bf0e8cbebcbe4cb4919027ac5001d52f009064687bc1c000163,0x291409c26ec1a7c29ac29ac21eb21e1e1e3b190219006cc00106601a46873603c000843884081410c1dfc073c15fc15fc12a762a2a2a1119020200ae0306018c,0x9a3cc033c033c0134813131326190202008d00060119191b1b1b050304102f1f30200d120d021857434a4269041712170403190224030894ccc0004ec07b4ec0,0x9180231f060ef2f38f0bd35f0ac38f00c7d5fc0b30cbf19026cc00408195bc55bc567c541c55fc50803630245bb831a4664bc1c85003999007a457a25140dc0,0xc3f6d2a2e32605cf4cc72835c01153c03dc0a0c050c091c0071201200409190344cf030819634541c041c06fc05dc065c00506049132c0e6c1e7c060c0af0d79,0xc962e5cb47f059c1debccf90cdc8119a1ac0a9c081c09dc05a3a12211834190329e000083b3b46424404040405c6c8dd9de484d318cf2e3e18c736c018b7dd5f,0x1f1632801f12ec00d0445bb65831a46013939413d3e06040452c183c1d4c1b3c1c5c138080401ebcc723cf0dc49f06be781df72c097c08ccf06c918b53cf002,0xc07dc0bfc07baac00302037a081919032fc1010841c041c06dc05cc065c005060432c446c424c5cdc4ffc419090418190207821939fff039fff0822e01f1aa1f,0xf607f10b0812c0b37ac050c150c1e9c0041045c045c071c0536dc0010101680101190251c10608bb12c0a99fc027c127c1b1c04a100003060d0606040101117b,0x9310c990f0dce5ae43f03af7f02e35f0c781f0f36af099d70a11ad8903f1e70d04f14ddc04f1744601f17c0b04f11f57f042d45ed712c001f17d76f02b19030e,0x1902bad9000840a243c00cc0964e2f431718cec173c181c189c145c2074e6f5a073419029c010865c20703f16fc802f127b804f1c16907f1a85f07f1f7cd05f1,0x30782196345bd831a4664017474817b7f0b0504b7c9aadbf8e538e06dd97dcc01caa4cb2fc718f649f0c335f09938f03f38f04157f04d7dccf9ce57cd4dd9ca,0x70c170c1c7c0221019191d2403050401011127c12bc1a2c12fc08ac10a0808b20c1019037dc103081c1c201f200303044fc061c09bc088c091c0170704181119,0xc163d7abc2301903a8c000a364f00706460132323735360a0404216569594014161d041880c051c070c074c0c4c00e3a38310e0b19024e030801013ec0bd23c1,0xc00f671902ccc10108bc1c0001efeccbe44c40f02061f02161f0e64bf097101fc100b7c0e5c1630fc09f1c01119036f07e37f02d43f0a1d4ac40f06ac2f3c1f3,0xc1eac0071878c661c478c4ecc3acc75b65c141c165c1630819020bc3060846c048c25ec280c2bdc186c07dc057c061184ec4a1c290c21ac20dc50f86c090c0b5,0x12d2d2d2b2c0e040430c118c4bfc3c3c3b4c2f3c00a]
def t2_57 : T2 := T2.S 4 30 t2_55 t2_56
def t2_58 : T2 := T2.S 0 8 t2_54 t2_57
def t2_59 : T2 := T2.S 3 8 t2_53 t2_58
def t2_60 : T2 := T2.S 2 8 t2_52 t2_59
def t2_61 : T2 := T2.S 4 26 t2_51 t2_60
def t2_62 : T2 := decT2H [0x1]
def t2_63 : T2 := T2.S 1 26 t2_61 t2_62
def t2_64 : T2 := decT2H [0xc1c0c106037b7c7b7b800a05044a211f1e1e210103149f9b999c9f0403628e87c187c179c186c1a9c1430804481800b5c19ec1b5c1b5c1b5c10603185eb6934d,0xd943d943d972d93fc00b04fdc1f9c103c2f8c1fdc10a08048c888787898a04050446888789898804050464021c0262b18e489f9f99999f0403c0c1afc199c1a9,0x99c483c48dc42b09048c838483858606050446838485858406050464b364c072c06ac06ac073c01e07048584838387060504b31c787c7f7f7c0a05046272d983,0xc01ec01ec020c0200604ecc328c41dc407c411c46909048c29c034c02ec033c035c01806044629c034c032c032c030c0180604647b807b7b7c0a050480c48dc4,0xc13d0804647c807b7b7c0a050484848385860605044648c048c047c04ac048c00c060464907f7c787b7f0a05041cafc1afc19ec1bdc1afc131080462b119c02c,0x4b34a1c00b5c1afc1a7c1b5c1b5c10603787c7f7d7d0a05044a1c628e25c15dc125c132c137c16d080497c1a3c18ec192c197c13d080497c1a3c185c19dc197,0x45c1bac01fc00a11190281c304088c646c766f6f711005042fc03bc039c034c038c01506048c64c072c06fc06bc06fc01e0704648dc08ac088c087c08dc00f07,0xd5c27fc2f5c17fc2071813c28cc171c073c113c23d925cc0923d03190211c306088c01eac03cc438c38cc177c37cc107c2a2c22118d7c314c02fc12dc2d9c30b,0x8bdfc1e5c1f3c1dfc1dfc11608046587c48dc499c480c487c42b09041e8c7b807d7b7b0a05044cc04ec055c04dc04cc00906048c64b34a01a6c0c7c0ccc18dc0,0xb6901a111902d4c0030864a5c1bfc1a6c1a5c1a5c133080444c04ac049c044c044c00d06044cc050c053c04cc04cc0090604e9c1efc1fbc1e9c1ebc111080449,0xc048c08cd8c069c07fc0b5c01f1835c0224bb339c004735d2704091902dcc002088c83f7c0c6c072c0bac00ac01fc044c0171861c11bc03ec083c06bc11a0ac0,0x3088c01e0c340cd5dca68c702cb6dc5f9c6cfc72e1801ce83c3bac69bc7fbcd976dc5e2c30ac39a1d190299cb05088c645dc18fc16ac169c169c15108048c7b,0x4abfd719d847d747d7bfd70a031ca8c1bcc1b3c1b3c1a8c106036201ab3cc086c041c0fbc0b1c088c0a0c01b18c7c046c0b117c0c7c0216b947c210d19021cc1,0x180001011233052a192a0d143c2d4a4a4a08190808080c19023200084d4b4e4e530303148e489e9b9d9d9d0403ba185e01010fc025c014c014c014c025060490,0x8e6dc589c541c520c564c50803092f3d1b210e051601183cc041c01ac03ac063c02a3d46362a0519024b0408413e3c3c42020314646e717174110504628e48ba,0x14628e480188c217c495c442c229c6f9c449c44dc50b1841c48cc2bcc0c6c29bc42190c040c13cc02004190249c60708413e3c3d420203149e9b999c9f040362,0x14161302181e0f0f0825010c0a0d010119022003081442bb0f9d609d0c142fc009c064c064c06ec02d692d2d2c0d190209c00208abc19fc1a7c1a7c1dac10603,0xfbc035c15913c0190250c300081c15c159c155c155c147c1650804628e48ba0101224c39373e292b2c02183519171741051b18180501190243040811271b211f,0x3107190271c004081c00b0c1c3c1b3c1a7c1a7c106031c625c675f5f601805045ec0b8c3acc222c3f8c24bc196c15bc161c01816c469c1b2c13ec19ec4594bc1,0x91a08147fc097c0aac0a4c0a4c041524141414319025b00084a1c628e222b2223241204045c96c048c041c041c093959e0818abc029c0b20fc0e0c035a29d93,0xc0021869c09178ad69c01b7577591b0119029cc00708826cc01bc010c065c0bf15c014c0121826c039565032c0026852530207190267c003081c00010b2a051a,0x51c01fc01dc01701190201c208081c003cae0f945b93091430c013c064c066c068c036703837360b19020ac003081c628e48019a66c040c0b981c028c026c043,0x6dc00406211e1e1f21010314b1489d9b9e9d9d040397185eb6010110130f0f100a03042a0dc215c110c1eac1f1c022c124c1021886c135c04ec052c0f1c117,0x2031462b148017fc081c074c06cc07ac00503746e646d74110504b1489718000101005cc0412ac08e2bc0071420c187c0c3c020c120c1439f4343430819020e,0x11b54474b3a2226220118714a473971122a262b120119024c0508a6979596a6040314065c204f314f0c14976378939716351616160d1902650108423c3c3d42,0x2b101d21121b1501186457564f6b14241b20140219023504081c00b3c1c3c1b0c1a7c1a7c106031c6262685e6162170504006b6b5e6b6b1405041c62b1489701,0x433c422107190214007603061c003355c10bc023c17fc024c1251469c277c1d2c16cc26cc29a7ec0999999261902bcc102081c62b14801222b22232412040406,0x10101011013100f100a03040071545f55343c34051813c09f9d8a13c021]
def t2_65 : T2 := T2.S 3 17 t2_63 t2_64
def t2_66 : T2 := decT2H [0xb5c1b5c1b5c19ec1b5c1060318]
def t2_67 : T2 := decT2H [0xa7c1a9c1afc1b5c1060347c041c046c048c054c00c06046d211e1e1f210103149f9c9c9b9d040385413d3c3e41050404b1e7c1d9c1e6c1e6c109c21308046b48,0x9f99999f9f0403c0c1a9c199c1afc1c0c106037ec945c97bc98ec9ddc97c0a044a211e1e1f210103149f9c999b9f0403856bbfc1]
def t2_68 : T2 := decT2H [0x69024602b31c8572d943d943d983d972d93fc00b04fdc1f8c103c2f9c1fdc10a080469fdc1f8c1f8c1f9c108c20a080446888989878804050487021c0285b16b,0x60804689ac099c0abc0a1c0adc00307044702b502b4021a6906daf9d9eada85dab5db600b044687898787878b040504b31c007ac07ac077c077c077c0050302,0xca510a044749c047c04ec04dc052c00a0604b58684878689050504b47ec077c073c077c07ac005031ae2c1e1c105c2f4c101c20f0804f4c1f3c11cc201c213c2,0xc094c0a3c0090704888c8a8b8b91020504b4848485858d0505041a47c04ac051c04dc059c0090604694637c434c464c46ec475c4450904a0c99bc9fbc9ebc936,0xc1cdc1dfc1200804dec1e6c1fdc1ebc1fdc1110804888c8a8d8b8f020504b44ac04ac051c04cc057c00906041a6980c088c086c086c095c01007048ec092c098,0x487b33fc460c457c464c47dc4410904c8d817d98ed983d9fed93fc00b04884cc049c04ac04dc052c00a0604b448c049c04ac04dc055c00a06041ac0c1d0c1d7,0xecc40c090445ffc1fec106c202c210c20608046af7c1f7c100c2f9c108c20a0804889dc09bc09cc09cc0a7c00507041e026946a9d9ced924dabfd9ead903c00b,0xffc1fec10bc202c20bc206080447f7c1f7c10bc2f9c1fdc10a080488fac1f7c103c2f9c103c20a08041e699ac49ac49dc4a9c4bdc41e0904bec4bdc4c1c4c2c4,0xc057c00606046a4731d939d98ed983d972d93fc00b0488afc9a0c9a7c9c1c9d1c9660a041e9ac49ac4b3c4a9c4a7c41e0904bec4bdc4e2c4c2c4cbc40c090468,0xc05bc063c00206046ab502b41e00f3c1f3c117c202c217c20608041e6946875ac95ac961c99ec974c9890a0446c046c046c04cc04bc00c060452c052c055c055,0x5060411ca10ca8aca4ccaafca160a041df3c1f3c111c202c21cc2060804456ae5c1e5c1f9c1f4c105c20f0804f9c1f9c10dc203c21ec20508044557c057c061,0xc21f190236c804084ce403cbb5e500dff2cf4ee0f2cfa8d4c1c1114fc509e664e719c60cd1f2cf5555f2cf3bcba7c01902a3e002084552c052c05bc055c05dc0,0x1ec203c20dc20508046857c057c063c05bc061c002060447b502b41e690036c371c210c2cdc6bfc624c895c76fc54511d6c4a0c7ebc7bcc6a5c2b7c01212a207,0x98c700086852c052c05dc055c05bc005060411ca10caa0ca4cca99ca160a041df3c1f3c11cc202c211c20608046847e5c1e5c105c2f4c1f9c10f0804f9c1f9c1,0x80c21ac2b1c249c61016c176c116c1103f19025fc6020835c284c834c7dec883c76cc398c46cc3c1c118f2c8c4c0b0c3f7c049c9156cc340c26cc315a7c01902,0xc43dc464c46ec464c445090453d953d916daedd954da0ac00b0447b5d7c1d7c1e5c1e0c1e5c1190804b41e00cac1bcc33fc526c44fc689c429c489c489180cc6,0xc3dec323c3a3c2121162c1d8c2fac28bc188c01bc020201bc09bc0071902fec3050850c050c059c055c059c0060604c7c9c7c940ca17ca4fca3b0a041d6a473d,0xc9bac90eca5f0a041e6946000143c09fc05ac1c4c016c296c15ac1a3c10b1868c168c008c099c07bc1058501c078050419021bc205086a5dc1f5c0c5c1cbc223,0x80403ca15ca45ca29ca80ca260a04b58812ca15ca1fca21ca78ca2a0a049ac09ac0a0c09cc0a7c005070488b41ed8c1d8c1e7c1dec1ecc11808047fc9a4c9e1,0xa4c0a0c0abc00307044559c059c060c05bc061c00206046a88b475c083c07cc07cc087c015070463c47ec475c476c4a2c4320904b5c9c1dbc1dec1d7c1edc11b,0xc10f08048992c096c094c094c09fc0090704fcc1fec105c201c216c206080489450eca15ca37ca24ca5fca2a0a046a51c051c055c055c059c00606049ec09ec0,0xc051c055c055c059c006060498c098c09ec09ac0a5c00607044553c053c05ac055c05bc00506046ab5884fc052c050c053c057c0070604eac1ecc1f3c1f4c1fe,0xca73ca29ca51ca260a04b5884bda54dadbda71dad6da6a0b04f5c1f4c10bc2f9c103c20a080488b41e695ec980c96fc971c9afc9820a04848484838606050451,0xe01f1ec1701f1b61001f15f1201f102c30d0488b4abc1c6c1c3c1b9c1c3c12a080487c9bcc9d7c9adc9d5c9640a04b5c9c1dbc1e9c1d7c1e1c11b080403ca15,0x70604eac1ecc1fec1f4c1f3c10f080489e4c1edc1f9c1e9c1edc1120804fcc1fec116c201c205c2060804896842da54dadbda78dad8da6a0b0447da0e01f1da,0xc00b04848487838406050451c051c05ac055c054c0060604f0c1f0c10dc2f5c1f9c10c08046853c053c05cc055c059c005060447b5884fc052c055c053c052c0,0x96c4abc428090447b588c5c1c6c1c8c1d7c1d3c122080483c484c489c496c4abc4280904479ac996c9c5c9c1c9d1c9660a0488b41e8dd8e3d827d9bdd8e8d884,0xa70a04bfc1cdc1c8c1d7c1d3c122080463c47ec475c482c497c432090447b5a1d85bd974d969d992d94cc00b04bfc1c4c1d0c1d7c1d3c122080477c481c498c4,0xd2c1e2c1ddc11d0804ecc9f3c915ca17ca28ca3b0a046a4747c447c45ec46ec459c445090482d982d9f8d9edd918da0ac00b044788b4efc85cc925c93fc94fc9,0xc060447c447c45ec46ec459c445090481d981d9f8d9edd918da0ac00b0447b58878c079c07ac086c07cc0160704cec1d0c1d8c1e2c1d7c11d08046acec1d0c1,0xbdc19ec1afc1afc131080485b13ec042c03cc03fc03ec0110604c4c1cdc1c8c1d7c1cdc12208046dc47ec475c482c48bc432090447b548c048c049c049c048c0,0x80497c19dc185c1a3c197c13d0804877c7b7b807c0a05044ec04cc04cc04ec053c00906044648c04ac047c048c048c00c0604876d7f7b787c7f0a05041cafc1,0xc1acc1acc1afc106031a46878583838487060504b36d1c00b3c1b3c1b5c1afc1a7c1060389cb89cb7fcb5fcb44cb090302b36d1c8597c192c18ec1a3c197c13d,0x446b5c1aec1acc1b5c1aec1060337e7dfc940e450e71fcdf7de6bcf25cf36c0113be08944f01546f082e68fe8b7d19f9f6bcfb1cf3ec0190296df0408bcc1ae,0xc0331127ce57d357d349d0d4cf0dc2303067c1d7c1951902b8c2030846877977747a7b0c0504b331c035c036c040c03ec014060463c472c478c485c4b9c42f09,0xc053c00906044687b36d8bc17d70c1b5c15eacc07b5a0b1120c75cc95cc9ccc793c7aec05f5f90c0b1c02719020bc1040801ecc47ac0ecc3eec4ac89c291c022,0x83868606050450c050c050c052c059c007060445c0c9c3c9c3c9dac907ca560a04884dc04cc04cc04ec055c00906041e467b7b7b807c0a05044cc04dc04dc04e,0xce62cd09d0b1c73fca0d111bcd69d2b6d219c2afc700c21919b1c723c507190222d00808b5ddc1ddc1e2c1e5c1f7c1160804b41e46877b7b7b807c0a05048383,0x21dcc40ec4311902cfd204081e0007c899c24ac909c7edc3bac788c3e2c42111cfc06bc8a0c845c030c324c3161688c32ec2111902d0c70508eec6f4c402d3c9,0x7a7b4dc1f7c01bc0190259c30008b5887dc47bc480c48dc4b0c42b0904b41e4600a9c6e3c516cfa6cc49d0aed233cd01ce9711aac772ccc0cc39c28fc3c6c122,0xb4e031f04633f0cc32f04d33f0ab34f0c9c10c0452c477c46bc477c49ac4360904fdc28cc011c398c244c1dfc24dc1a2c159c01124c164c46ac452c124c255c1,0x4cc00b19022ac3040843c043c044c04ac04bc00d06048dc490c492c49ec4c0c42209044543c043c044c04ac04bc00d0604c0d9c0d9e1d919dabfdaab0b044588,0x79c5101195c48dc796c793c0b8c387c11cc01cc0cdc321c209190259c806081ed0c095c0eac0d1c181c2fdc281c21ec21d11fdc0f5c1f6c107c14ec0a92d2ea9,0xc51902e7b8f002081ec01fc019c02cc020c020060404c40bc4ecc328c427c46909044687b3a2c1a2c1a5c1bfc1abc133080431c30ec2afc8fdc412c67dc7cdc3,0xa419021fd5030846876286f0af3cf041aef0ff86f01d7ff040b3f02370f09580f0d6cc117b36f0c19ef0249ef01cdcf03af0ca39f0e7c4e7c4c548f05238f032,0x19c07a9421115d22c022c02b5e490808674d11190221c0010846015dd15cc72cd0e8d145cde4d4dacef8cd90c01113c64fd54fd533ca6bc81ac73c3c85c567c6,0x1a05230c0bb98]
def t2_69 : T2 := decT2H [0x2b476c555c52fc54fc572c508031a69878dc087c088c08ac08dc00f0704b34a1c00b5c1b5c1a7c1afc1b5c1060389cb89cb44cb5fcb7fcb090302b34a1c856b,0xc1b5c1b3c1060349c155c4fac3f4c462c434c2a9c209c20218c1c462c091c131c0edc4006ec1f9c099c10001190262c409084bc049c055c04ec050c0090604b5,0x6609043fc460c46dc461c46bc44109046bc47bc4a9c48dc497c42b0904884ec04bc051c04ec050c0090604b44ac04ac051c04ec054c00906041a69b5c1aec1a7,0x925cc0923d03190211c306086901a7acc0cfc058c0f1c05ac060c098c021181dc1b014c080c01fc10197915900111902f1c002086987f5c305c40dc43ec421c4,0x8dc487c42b09041e697b7b7d807b0a05044cc04dc055c04ec04cc00906046987b34a01a6c08dc0ccc1c7c0d5c27fc2f5c17fc2071813c273c171c08cc113c23d,0x33080444c044c049c04ac044c00d06044cc04cc053c050c04cc0090604f1c1f1c103c2f7c1f3c10d08044968dfc1dfc1f3c1e5c1dfc11608048887c480c499c4,0xce27ccaac950c7cec5051871cf73ca7cc60dc3b3cf33f2c14bc4cec5330319025acc0908b5ddc1ddc1f7c1e5c1e2c1160804b41e6987a5c1a5c1a6c1bfc1a5c1,0xef4237f04cc17c1902ebc3f006080093c29dc203c7cac1bdc7a2c6e5c448c7211871c83bc639c3c3c7a6c8136ec02bc28913111902d0c70508bbc313c6fecb53,0x4687dc47bc4a9c48dc487c42b090488b41e693a41f0ae45f0a784f04e9af0dfc1f0c1abf05a93f0a98cf0b8c0182b84f0ef57f00feb65e07486f04cc16ad7d1,0x2a44f0fc47f049186f48f05eddf8d752de0b4af01fc0c4d5acd9c4d523c01b1902805ef0080888c9c1cac1d7c1dbc1cec1200804dec9e1c92ccafdc9f3c9440a,0x311902b061f0070888b400c075c080c076c04ec1e6c0e6c0e6c0041853c04a4c4a59c0036b6b6b0301190251c10608a0e1363bf08049f0cb3df0c15df0fc47f0,0x604ad7bdd44ad7605cc319022566f00108496839e01046f09545f0b548f04261f00d46f0b749f00d46f097185743f02dccb0d508cd9343f06ee3da39d7e3da6e,0x51c454c46fc477c456c4400904dac1dcc1efc1e9c1ddc11708049fe12740f0cd40f05942f0c565f01b4ef0a850f01b4ef0acce18d139f0e4c986d07aca373af0,0xc3b0c27bc6769ec168c19ec16f1d19029ac50408aac229c77ec870c70ec9dfc58dc5dec5131855cafdc3c5c326c46cca9501c350c300c38f0b19029dc9060888,0xcf41d277d625ecc9e789e619e6a7c218ffcc78c40dc2aec13bcd37d2c313c582c5378119025bec020865c13dc4e8c33fc42bc53cc376c33cc32e1866c6afc22f,0x53c11318c3c06fc07818c0c3c0113e9d7011061902c3c1040869014f9a06c03dc013c094896c101833c0756b3033c005444f6c0509190218c00208698770ce26,0x1010171717179710f0504b36d4abfd747d747d719d8bfd70a031ca8c1b3c1b3c1bcc1a8c10603850129c0bfdbc08bc0b3c185c126c1]
def t2_70 : T2 := T2.S 1 21 t2_68 t2_69
def t2_71 : T2 := T2.S 0 8 t2_67 t2_70
def t2_72 : T2 := T2.S 3 8 t2_66 t2_71
def t2_73 : T2 := decT2H [0x4b596289c0799982170511edcb1bccadce4ac2d9cd39c022c031c0ffc59bc03b19038d39f0040875c070c07ac06fc08dc00503146b489e9e9d979d0403ba1881,0xc073c07dc0050393c08fc0a5c09cc0b4c005070446b8a09c9997a1040316413e3d3c42020314856b48ba18000101cbd5dfd5d5d42738f01d38f04c32f0f4c010,0xc45dc4fbc010a8c0adc0d2c04ddbc00c0c0ca60c39190202c50008bcc1b3c1a7c1a3c1b8c1060302450217b99bcb8ccb6dcb19cb89cb09038369467fc07ac073,0x60446b89f3ef09a3cf05f3bf0413bf0e83ef00b031687514d4b4b5303031456c24dc241c240c259c20703b8c1b0c1aec1a6c1b5c106035ec15ec172c1f6c4f6,0x64c227c107c850c9c232c2c8c24e08190239c80608e1c796c8b7c88fc84ac933c00a04465f3ef0fa3cf05f3bf0043cf0053ef00b0345c047c050c04cc05fc009,0x3d185c4a183467010f2618010e190209c00008737a77777e0c0504b862c186c182c183c1b5c14508041600c374c784c668c7ecc7b3c447c5b3c411180cc72bc1,0x856b0101bec1acc1a7c1acc1b5c10603b8a09a999ba1040316b8c1acc1acc1acc1b5c10603876d413d3d3e420203149e9c9c9b9d04038548536f5308c0baa3b1,0x814856b480101554b6d4408c0b9a4ba3d185c481a4967010f250e000e190208c000089bcb5ecb1fcb5fcbbdcb0903874a413d3c3e420203149e9c999b9f0403,0xca6bc958101b171347121c1a020111a5c1b7c127c27606c22a21218cc03a0b1903d1ca040874746c62c062c045c016104444501457040404210403190266c002,0xc082c01b1d190204c302085fc05bc1cdc16ec1c8c113c1c6c0f6c00518f4c1fbc048c0a8c0abc2261cc067c03ac026031902edc1060814cdc3cdc392c395ca95,0x23c204080468eac1eac123c20bc229c20408044502b7021a6946b81c856b48ba0101b6c099c2dac131c2e9c2a9c1edc1c2c14718e8c1a04fc0bc71c21c9bc058,0xc1efc11cc204c221c20508046ab7bac1b5c1aec1a6c1afc106031ae0c9e0c9b9ca42cab9ca1b0a048ac490c4fdc4c2c407c50d090402841beac1eac129c20bc2,0x28c129c11f4ef06a51f00d19023c9cf00b08456a13c227c00ac25dc266c0adc17dc070c02f115fc2edc43dc5b6c2ddc294c00d0d7dc08ac0351902bac10208ef,0x2674f009087cc07ac077c075c077c005031b18abf0b33bf05bb4f086cbf0464cf0549af01f4ef0d34af00c11adbef0cd5a01f1087501f168d0f0b4dbf0f84ff0,0x45c019027ec5010845427af001ebb682f0c478f0133af03071f0133af02344f02c11d233f00aa2f0ceadf0c639f00f55f0133af037c236c2133af045ef1f1902,0xc121c204c21cc205080447b7bac1b5c1a7c1a6c1b5c106031a690134c6bbc167c659c738c26ac55fc23cc22fc011c8c62ccd18cea2c718c886c214145fc282c2,0xbd32dfcddf7fdebd0d19027d3ef00a08684720c1dfc448c5c4c4ffc37bc1a3c1adc1251865c95dc467c50cc5f5c91bdfc1b8c1adc11b2619021ac40408efc1ef,0x14c782c514c737021902e8ce0a087cc07ac075c075c079c005031b17d75f44f06351f02548f0c03df0cbdd31dd7fde0c18c48af05a4cf0ed57f05e53f04395f0,0xcee0ce98c8188645f0aee56beb15e9214af06834cf8bcfe0ce6870c919027fde00086833c51ad081cf41d1b1ce14c7a6c814c703187ed444c51aca09c602d637,0xd3c587c0d5c5151616cfc1153919022cd602087cc07cc077c071c079c005030245b9831a69467ac07ac077c077c077c0050301bccb2de1bee707e317de8bce34,0xc34bc080c34fc40bc0f2c117c09a15112bd0f1d3fdd584d149d252c12b2b46c183c14f19021dc20408026845b9c2c7c2c73cc817d617d69dd3fbc01010c50ec5,0xee6885f068a4f03295f01d7df08f3ef0b73cf08f3ef0bcc818451201f1bd94f0f4adf077a5f06f3001f1018f3ef06740f08f3ef0014cc919021e7df002086843,0xc127c20ec22cc20508041b6845b98dc48dc4c8c46ccd6ccdeacb1610d6c2e8c249c319c058c32c2c2ceec02c03190298cd07086dc561c54bc542c55fc50803b9,0xc05dc00906044bca4ac326cc96ceb2c4dcc970c4cac30ec011a9d3fbdd46e10fd55dd5b2c44947f4c49ec566c0190223ca0208841b81818c878c050504dfc1df,0x906047ec3b0ca00cf90cc28cad8c4f8c399c411184eddacd263d40fd482e047d8c4b8c516c5471719026fca0708841b6881818b868c0505043ec045c059c04f,0x66c217171789c017391902c2ca01080ec10ec18bc027c427c4efc3131082828f198f0303033b030119022ac4050881818c868b0505043ec045c05bc04fc05bc0,0x99cb0108e0cf15d326ccffeff8efc3edbd1028c412c4a8c416c0bfc46e7975eac1770b19022d31f0050883c383c3a8c3abcaabca79c9fbc0101cc21cc266c2a0,0xe4c109c2f4c111c20d0804b743c047c055c04dc05dc00906041a6946b8871c004ac489c372c297cb98cb13cb1fc11054c054c070c01d70c00202028702151902,0xaac27ecb93d0a3c1c9c87fc389c125116544f0d653f0f856f01c4bf0504cf03bc915c215c25fc754c9a319029dcb05081a3cc044c04fc047c053c00c0604dfc1,0xc09ac06dcf05d043c0190299df040841d3b5c3d2cdeece62c2abcb7cc57dc531c011d7c79fdadedbdfce14d012c98989f8c5f7c543c0190234cc02086ab788ce,0xc2a4a47cc2cbc252c01902b7c50108ded7a9d88ed9f2d81bda6dc00b046ac1e252cb6ee279e656ce3fde6dcfd6ce31c0114fe36744f0e446f07ae75ce983d09a,0x7046847b7b9c1cac1e7c1d1c1ecc11e080491c091c0a3c098c0a6c0070704b71a6950c5a1c172c59bc650c213c57cc22cc222c01139c72dcd8acd23c82bc8a7,0x4cc585c772b1190259d002083fc047c04fc047c050c00c0604e5c1eac112c2fac112c20a08048690c091c0a3c099c0a7c00707041b8ec091c0a6c099c0a5c007,0xc1dbc132c210180ac41bc062c1e3c162c40852c1c8c074c00509190263c305089cc50ed170cecad1e8cf15c84eca15c883c018a9d126c298c78dc2b4d27185c7,0xe93cca1160e79e73f0e278f0e530f06c3df0d1e683c183c1a1e4f7dfccc71902c24af001086a47b77dc078c073c077c07ac005031ad6c0fec346c353c25ec352,0xc036c2bac1cac0d3c194c0e6c049c105183bc2b6b2c061c199c21594c042c09e14031902e7c106086946010101e252f015d92954f0f04ef071e27f48f0a1e44c,0xc0a0c342c248c227c3111851c3e2c0f9c0a9c2b9c310aec0a9c08910081902b0c305089fbb780ec10ec1fac00e103337380f3a0808081c0801190216c1040826,0xca09ce56d092c9b0deabdae0d847dc3d1832ce08c725c3f5c92fcf1459c324c5bec1140e1902c4de0608bcc30cc4f1c3f2c32fc474090446b80cc1c9c2d9c2f9,0xc41a0904456ab71e0065c465c4aec484c4aec42c09041e6946b887af64c06cc025c043c1f4c0d9c0fdc0271857c09a579f73c00857724e080b19024bc1020886,0xd567ed15ef55d6bad32ccc24c024c02ccc36ce12c6190213ea00088383868387060504df34f0de34f04637f01036f0fd37f045c00c041d89c489c4c7c4a8c4dc,0xf01036f08f37f045c00c041d89c489c4dcc4a8c4c7c41a09046847b71e6900cac1cac1dbc1d1c1e7c11e0804c8dc62cfa1de76e527dd2fe927dd1ddbf6cb1157,0xf0615cf0de53f03fecbc37f03fecf6cb184f5cf0d1cd3ae8cccfaa5ff008c1e7e72adde7e708c112c61902a655f001088383878386060504df34f0de34f0b337,0x7dd11cd2ead51cd279cfa0c011e3ca7dd260d37bcb98c697c38a8a97c33ac694190273d603081d6a47b71e00cac1cac1e7c1d1c1dbc11e080485dfaf58f0694c,0x3081fed47ef15ef41ee96eec5c30c04692ed642d7bbd6bfd65ad783c10b0446b88ec18fc197c18dc191c1400804000101018383868486060504dac968c743cb,0x10165c565c55fc54fc542c50803b86d1c85696f69696a130504a1c0dfc038c11ac12fc3cac289c2a2c23d18e1c027c05f96efc0258c0bc0b2250e190254c3,0x56c581c14bc5c5c6f5c1afc42dc2a7c113c011b6c848cea3ceb0c92ec965c26b6c2dc2bac261c019021ac50108b7bac1b0c1acc1acc1afc106031a46b8876d1c,0xf8cbe0cd5acb1dd05acbb0ca831175c7f9d06cd1f6c7f0c69ec49c9a9ec448c5451902b7d0040846b8876d01010126c036c030c032c03dc017060446b8010101,0x264cc198c14bc1271d19024cc5040869b8874a1c00010165c565c542c54fc55fc50803b84a1c856b010101d5c30cc4eec3fbc311c474090446b8010103cb42c6,0xc063c064c04fc1eec0ecc0efc0041844c05a4c585ac0046569640401190253c106080101c1c1dbc31fc531c426c543c3f4c243c32e18c6c61ec3efc256c32dc7,0x1825c0a676a42ac01a3f543e1a01190261c0060801018493c05ec0a5c078c0a410c0a41318a2c03aa644a9c010a478a4100b190288c0030869b8874a011bc074,0x2a33f086d0103c110a58092826000c11b7cbedcb1ace19c2e2cd06c0abb2bfc50ec075c119030001cb39f000061c856b4801016e80a37b47c024c00dc023c002,0x581c050401f7c2ddc4e7c5b2c69cc8e3c617c6b3c5abc018fac586c3bcc1f5c0fbc6130ec1d7c13cc212891902aec80108bc1c0001d610d6d6d40039f0fb38f0,0x1015b5b5757]
def t2_74 : T2 := T2.S 4 26 t2_72 t2_73
def t2_75 : T2 := decT2H [0x4b148741800010100415cc02ac02bc08e071020c120c1c3c087c020c14343439f430819020e006dc00406211f1e1e21010314b1489d9d9e9b9d0403741881b6,0x8a6969597a604031406205c4f4f310c10979378639716161635160d1902650108423d3c3c4202031485b14801bfc1a7c1a8c1afc1b5c10603746d646e741105,0x6a6a6b9e6c3b190212c00108b31c8562615e6862170504006b6b5e6b6b1405041c85b148740101082521291f11141201183b1b21233b08161416080119022704,0x864c0acc112c6fec401c579c2701041de3dde36de7cdc2de01bc513c513c59cc716c5c4c01902d4ca02081c0001162e8a6868341010c5c1c5c181c182c1ccc1,0x77c16cc29a99997ec099261902bcc102081c85b148014fc2ccc1cac37ec337c332c4e7c2c4c20211d0c1c8c3c5c3a0c101c1b7c07b7c06c129c1011902adc409,0x10101100f1013100a0304164741503c24292601186535414668162d292c150119025105081c00330bc055c123c124c17fc0251069c26cc2d2c1]
def t2_76 : T2 := T2.S 2 26 t2_74 t2_75
def t2_77 : T2 := decT2H [0x1]
def t2_78 : T2 := T2.S 1 26 t2_76 t2_77
def t2_79 : T2 := decT2H [0xc09cc0a1c00507041e8c69ebc1e6c1e6c1e7c1f6c1130804468b8787878b0405041cb18e6b487fc076c06fc076c07fc00503757575757c0d05044818b693704d,0xbac9660a04bac9c1c9a9c9a9c9bac9660a04a7c49ec4a0c4a9c4a7c41e09043aca29ca40ca29ca3aca260a0468fdc1f9c1fac1fac103c20a080447a1c09cc09d,0x447e2c1e5c1e2c1e1c1ebc11608041e8c69cdc1d3c1cfc1cfc1dec11f080446b364c072c06ac06ac073c01e07048584838387060504b31cbac9a9c9a9c9c1c9,0x45c047c046c00d0604e9c1efc1f1c1f0c1efc11108048b44c04ac047c044c046c00d0604e9c1efc1f6c1ebc1efc11108048b6881d9c1d99fd99ed9fed917c00b,0x4463d403e3e3e050404c7c1cdc1c9c1d7c1cdc1220804dfc1e5c1e1c1e7c1ebc1160804478dc08ec08cc08fc091c00d07041e8c7b807b7b7c0a050444c04ac0,0x1ec01ec020c0200604ffc328c40ac408c411c469090463c076c06bc06ac06fc01e07043fc047c041c040c044c00f0604b41e8c6985c1a3c193c193c1a2c13d08,0xafc1afc1310804b18e606b646364160504afc1afc1afc1abc1afc1310804b10133c03bc034c037c036c015060497c1b4c1a5c1abc1afc13408041e8c19c02cc0,0xb040429c030c034c034c030c0180604cac306c4efc3efc3efc37a09045ac467c467c467c467c43e0904b36d9ec1afc1afc1afc1bdc13108041cafc1abc1afc1,0x8c69b34a5676617c1fc0be03c0bb11184c0e180a4c04251f270403190222c0020886c1a3c193c197c19cc13d08048584838485060504b34a1c8e6b3032353232,0xc477c456c440090444c04ac047c046c044c00d0604e4c9fdc918cafdc9e4c9440a048b6845c046c045c04ac045c00d0604e2c1e5c1e7c1e5c1e2c1160804681e,0x1902d0c10608b8c018c1e7c0f1c090c320c31ec320c3431851c03d323856c0047476740408190294c303087b7c7b807b0a05047b807b7c7b0a050456c463c45c,0xc075c070c075c01dc00d19020b00a6c00506413e3c3c420203148e6b48ba1801014cc0c4c08cc04cc0c9c15bc167c197c1051843c0374caf4bc00b77693b0701,0x1805043c4e515509c000c0b2b03d18413c1a164a0e1725270e0e190217c000081c8e6b48ba010101010016c0bb07c089323731021868c492c434c42ac431c51d,0x10101012c2d31312c0d040474012f2f32322f0c04047418b69301012c31312d2c0d040497012f32322f2f0c04049718b6010101015c675f5f60]
def t2_80 : T2 := T2.S 3 17 t2_78 t2_79
def t2_81 : T2 := T2.S 2 17 t2_65 t2_80
def t2_82 : T2 := T2.S 1 17 t2_50 t2_81
theorem ht2_0 : chkTree2 (0,16,0,17,0,17,0,17,0,17) t2_0 = true := by decide
theorem ht2_1 : chkTree2 (0,16,0,17,0,17,0,17,17,26) t2_1 = true := by decide
theorem ht2_2 : chkTree2 (0,16,0,8,0,17,0,17,26,35) t2_2 = true := by decide
theorem ht2_3 : chkTree2 (0,16,8,17,0,8,0,17,26,35) t2_3 = true := by decide
theorem ht2_4 : chkTree2 (0,8,8,17,8,17,0,8,26,30) t2_4 = true := by decide
theorem ht2_5 : chkTree2 (0,8,8,12,8,17,0,8,30,35) t2_5 = true := by decide
theorem ht2_6 : chkTree2 (0,8,12,17,8,17,0,8,30,35) t2_6 = true := by decide
theorem ht2_7 : chkTree2 (0,8,8,17,8,17,0,8,30,35) t2_7 = true := chkTree2_sp_eq (by decide) ht2_5 ht2_6
theorem ht2_8 : chkTree2 (0,8,8,17,8,17,0,8,26,35) t2_8 = true := chkTree2_sp_eq (by decide) ht2_4 ht2_7
theorem ht2_9 : chkTree2 (8,16,8,17,8,17,0,8,26,35) t2_9 = true := by decide
theorem ht2_10 : chkTree2 (0,16,8,17,8,17,0,8,26,35) t2_10 = true := chkTree2_sp_eq (by decide) ht2_8 ht2_9
theorem ht2_11 : chkTree2 (0,8,8,17,8,17,8,17,26,30) t2_11 = true := by decide
theorem ht2_12 : chkTree2 (0,8,8,12,8,17,8,17,30,35) t2_12 = true := by decide
theorem ht2_13 : chkTree2 (0,8,12,17,8,12,8,17,30,35) t2_13 = true := by decide
theorem ht2_14 : chkTree2 (0,8,12,17,12,17,8,17,30,35) t2_14 = true := by decide
theorem ht2_15 : chkTree2 (0,8,12,17,8,17,8,17,30,35) t2_15 = true := chkTree2_sp_eq (by decide) ht2_13 ht2_14
theorem ht2_16 : chkTree2 (0,8,8,17,8,17,8,17,30,35) t2_16 = true := chkTree2_sp_eq (by decide) ht2_12 ht2_15
theorem ht2_17 : chkTree2 (0,8,8,17,8,17,8,17,26,35) t2_17 = true := chkTree2_sp_eq (by decide) ht2_11 ht2_16
theorem ht2_18 : chkTree2 (8,16,8,17,8,17,8,17,26,30) t2_18 = true := by decide
theorem ht2_19 : chkTree2 (8,16,8,12,8,17,8,17,30,35) t2_19 = true := by decide
theorem ht2_20 : chkTree2 (8,16,12,17,8,12,8,17,30,35) t2_20 = true := by decide
theorem ht2_21 : chkTree2 (8,16,12,17,12,17,8,17,30,35) t2_21 = true := by decide
theorem ht2_22 : chkTree2 (8,16,12,17,8,17,8,17,30,35) t2_22 = true := chkTree2_sp_eq (by decide) ht2_20 ht2_21
theorem ht2_23 : chkTree2 (8,16,8,17,8,17,8,17,30,35) t2_23 = true := chkTree2_sp_eq (by decide) ht2_19 ht2_22
theorem ht2_24 : chkTree2 (8,16,8,17,8,17,8,17,26,35) t2_24 = true := chkTree2_sp_eq (by decide) ht2_18 ht2_23
theorem ht2_25 : chkTree2 (0,16,8,17,8,17,8,17,26,35) t2_25 = true := chkTree2_sp_eq (by decide) ht2_17 ht2_24
theorem ht2_26 : chkTree2 (0,16,8,17,8,17,0,17,26,35) t2_26 = true := chkTree2_sp_eq (by decide) ht2_10 ht2_25
theorem ht2_27 : chkTree2 (0,16,8,17,0,17,0,17,26,35) t2_27 = true := chkTree2_sp_eq (by decide) ht2_3 ht2_26
theorem ht2_28 : chkTree2 (0,16,0,17,0,17,0,17,26,35) t2_28 = true := chkTree2_sp_eq (by decide) ht2_2 ht2_27
theorem ht2_29 : chkTree2 (0,16,0,17,0,17,0,17,17,35) t2_29 = true := chkTree2_sp_eq (by decide) ht2_1 ht2_28
theorem ht2_30 : chkTree2 (0,16,0,17,0,17,0,17,0,35) t2_30 = true := chkTree2_sp_eq (by decide) ht2_0 ht2_29
theorem ht2_31 : chkTree2 (0,16,0,17,0,17,17,35,0,35) t2_31 = true := by decide
theorem ht2_32 : chkTree2 (0,16,0,17,0,17,0,35,0,35) t2_32 = true := chkTree2_sp_eq (by decide) ht2_30 ht2_31
theorem ht2_33 : chkTree2 (0,16,0,17,17,35,0,17,0,17) t2_33 = true := by decide
theorem ht2_34 : chkTree2 (0,16,0,17,17,26,0,17,17,26) t2_34 = true := by decide
theorem ht2_35 : chkTree2 (0,16,0,8,17,26,0,17,26,35) t2_35 = true := by decide
theorem ht2_36 : chkTree2 (0,16,8,17,17,26,0,8,26,35) t2_36 = true := by decide
theorem ht2_37 : chkTree2 (0,8,8,17,17,26,8,17,26,35) t2_37 = true := by decide
theorem ht2_38 : chkTree2 (8,16,8,17,17,26,8,17,26,30) t2_38 = true := by decide
theorem ht2_39 : chkTree2 (8,16,8,17,17,26,8,17,30,35) t2_39 = true := by decide
theorem ht2_40 : chkTree2 (8,16,8,17,17,26,8,17,26,35) t2_40 = true := chkTree2_sp_eq (by decide) ht2_38 ht2_39
theorem ht2_41 : chkTree2 (0,16,8,17,17,26,8,17,26,35) t2_41 = true := chkTree2_sp_eq (by decide) ht2_37 ht2_40
theorem ht2_42 : chkTree2 (0,16,8,17,17,26,0,17,26,35) t2_42 = true := chkTree2_sp_eq (by decide) ht2_36 ht2_41
theorem ht2_43 : chkTree2 (0,16,0,17,17,26,0,17,26,35) t2_43 = true := chkTree2_sp_eq (by decide) ht2_35 ht2_42
theorem ht2_44 : chkTree2 (0,16,0,17,17,26,0,17,17,35) t2_44 = true := chkTree2_sp_eq (by decide) ht2_34 ht2_43
theorem ht2_45 : chkTree2 (0,16,0,17,26,35,0,17,17,35) t2_45 = true := by decide
theorem ht2_46 : chkTree2 (0,16,0,17,17,35,0,17,17,35) t2_46 = true := chkTree2_sp_eq (by decide) ht2_44 ht2_45
theorem ht2_47 : chkTree2 (0,16,0,17,17,35,0,17,0,35) t2_47 = true := chkTree2_sp_eq (by decide) ht2_33 ht2_46
theorem ht2_48 : chkTree2 (0,16,0,17,17,35,17,35,0,35) t2_48 = true := by decide
theorem ht2_49 : chkTree2 (0,16,0,17,17,35,0,35,0,35) t2_49 = true := chkTree2_sp_eq (by decide) ht2_47 ht2_48
theorem ht2_50 : chkTree2 (0,16,0,17,0,35,0,35,0,35) t2_50 = true := chkTree2_sp_eq (by decide) ht2_32 ht2_49
theorem ht2_51 : chkTree2 (0,16,17,26,0,17,0,17,17,26) t2_51 = true := by decide
theorem ht2_52 : chkTree2 (0,16,17,26,0,8,0,17,26,35) t2_52 = true := by decide
theorem ht2_53 : chkTree2 (0,16,17,26,8,17,0,8,26,35) t2_53 = true := by decide
theorem ht2_54 : chkTree2 (0,8,17,26,8,17,8,17,26,35) t2_54 = true := by decide
theorem ht2_55 : chkTree2 (8,16,17,26,8,17,8,17,26,30) t2_55 = true := by decide
theorem ht2_56 : chkTree2 (8,16,17,26,8,17,8,17,30,35) t2_56 = true := by decide
theorem ht2_57 : chkTree2 (8,16,17,26,8,17,8,17,26,35) t2_57 = true := chkTree2_sp_eq (by decide) ht2_55 ht2_56
theorem ht2_58 : chkTree2 (0,16,17,26,8,17,8,17,26,35) t2_58 = true := chkTree2_sp_eq (by decide) ht2_54 ht2_57
theorem ht2_59 : chkTree2 (0,16,17,26,8,17,0,17,26,35) t2_59 = true := chkTree2_sp_eq (by decide) ht2_53 ht2_58
theorem ht2_60 : chkTree2 (0,16,17,26,0,17,0,17,26,35) t2_60 = true := chkTree2_sp_eq (by decide) ht2_52 ht2_59
theorem ht2_61 : chkTree2 (0,16,17,26,0,17,0,17,17,35) t2_61 = true := chkTree2_sp_eq (by decide) ht2_51 ht2_60
theorem ht2_62 : chkTree2 (0,16,26,35,0,17,0,17,17,35) t2_62 = true := by decide
theorem ht2_63 : chkTree2 (0,16,17,35,0,17,0,17,17,35) t2_63 = true := chkTree2_sp_eq (by decide) ht2_61 ht2_62
theorem ht2_64 : chkTree2 (0,16,17,35,0,17,17,35,17,35) t2_64 = true := by decide
theorem ht2_65 : chkTree2 (0,16,17,35,0,17,0,35,17,35) t2_65 = true := chkTree2_sp_eq (by decide) ht2_63 ht2_64
theorem ht2_66 : chkTree2 (0,16,17,26,17,26,0,8,17,26) t2_66 = true := by decide
theorem ht2_67 : chkTree2 (0,8,17,26,17,26,8,17,17,26) t2_67 = true := by decide
theorem ht2_68 : chkTree2 (8,16,17,21,17,26,8,17,17,26) t2_68 = true := by decide
theorem ht2_69 : chkTree2 (8,16,21,26,17,26,8,17,17,26) t2_69 = true := by decide
theorem ht2_70 : chkTree2 (8,16,17,26,17,26,8,17,17,26) t2_70 = true := chkTree2_sp_eq (by decide) ht2_68 ht2_69
theorem ht2_71 : chkTree2 (0,16,17,26,17,26,8,17,17,26) t2_71 = true := chkTree2_sp_eq (by decide) ht2_67 ht2_70
theorem ht2_72 : chkTree2 (0,16,17,26,17,26,0,17,17,26) t2_72 = true := chkTree2_sp_eq (by decide) ht2_66 ht2_71
theorem ht2_73 : chkTree2 (0,16,17,26,17,26,0,17,26,35) t2_73 = true := by decide
theorem ht2_74 : chkTree2 (0,16,17,26,17,26,0,17,17,35) t2_74 = true := chkTree2_sp_eq (by decide) ht2_72 ht2_73
theorem ht2_75 : chkTree2 (0,16,17,26,26,35,0,17,17,35) t2_75 = true := by decide
theorem ht2_76 : chkTree2 (0,16,17,26,17,35,0,17,17,35) t2_76 = true := chkTree2_sp_eq (by decide) ht2_74 ht2_75
theorem ht2_77 : chkTree2 (0,16,26,35,17,35,0,17,17,35) t2_77 = true := by decide
theorem ht2_78 : chkTree2 (0,16,17,35,17,35,0,17,17,35) t2_78 = true := chkTree2_sp_eq (by decide) ht2_76 ht2_77
theorem ht2_79 : chkTree2 (0,16,17,35,17,35,17,35,17,35) t2_79 = true := by decide
theorem ht2_80 : chkTree2 (0,16,17,35,17,35,0,35,17,35) t2_80 = true := chkTree2_sp_eq (by decide) ht2_78 ht2_79
theorem ht2_81 : chkTree2 (0,16,17,35,0,35,0,35,0,35) t2_81 = true := chkTree2_sp_eq (by decide) ht2_65 ht2_80
theorem ht2_82 : chkTree2 (0,16,0,35,0,35,0,35,0,35) t2_82 = true := chkTree2_sp_eq (by decide) ht2_50 ht2_81
def tree2 : T2 := t2_82
theorem t_tree2 : chkTree2 (0,16,0,35,0,35,0,35,0,35) tree2 = true := ht2_82
@[simp] lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
@[simp] lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
lemma uRad_pos : 0 < uRad := by rw [uRad]; positivity [Real.pi_pos]
lemma two_pi_eq_uRad : 2 * Real.pi = (360000 : ℝ) * uRad := by rw [uRad]; ring
lemma list_sum_fin {α : Type} (L : List α) (f : α → ℝ) :
    ∑ i : Fin L.length, f L[i.1] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [Fin.sum_univ_succ, ih]
lemma finset_sum_map_toList {α β : Type} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
lemma sum_cycNext {α : Type} (L : List α) (hL : 0 < L.length) (f : α → ℝ) :
    ∑ i : Fin L.length, f (cycNext L i) = ∑ i : Fin L.length, f L[i.1] := by
  let σ : Fin L.length ≃ Fin L.length :=
    { toFun := fun i => ⟨(i.1 + 1) % L.length, Nat.mod_lt _ hL⟩
      invFun := fun i => ⟨(i.1 + L.length - 1) % L.length, Nat.mod_lt _ hL⟩
      left_inv := fun i => by
        ext; dsimp only []
        by_cases hlt : i.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + L.length - 1 = i.1 + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have h1 : i.1 + 1 = L.length := by omega
          rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show L.length - 1 < L.length by omega)]; omega
      right_inv := fun i => by
        ext; dsimp only []
        by_cases h0 : i.1 = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show L.length - 1 < L.length by omega),
            show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
        · have h1 : (i.1 + L.length - 1) % L.length = i.1 - 1 := by
            rw [show i.1 + L.length - 1 = (i.1 - 1) + L.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < L.length by omega)]
          rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2] }
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
lemma aOOR_le_outer {r1 r2 : ℝ}
    (h1l : (2386 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ rhoHiR)
    (h2l : (2386 / 1000 : ℝ) ≤ r2) (h2u : r2 ≤ rhoHiR) :
    aOOR ≤ ang r1 r2 := by
  have h := t_p1_tbl
  simp only [chkPart1Tables, Bool.and_eq_true] at h
  rw [aOOR]
  exact ang_ge_of_chkCell (by linarith) (by linarith) (by norm_num; linarith)
    (by rw [rhoHiR] at h1u; exact h1u) (by norm_num; linarith)
    (by rw [rhoHiR] at h2u; exact h2u) h.2
lemma aOOR_le_aOOR15 : aOOR ≤ ang rho15 rho15 := by
  have ⟨h1, _⟩ := rho15_bounds
  have h2 := rho15_lt_rhoHiR
  exact aOOR_le_outer (by linarith) h2.le (by linarith) h2.le
lemma p1_tbl_row {i : Nat} (hi : i < 54) :
    g1 i < g1 (i + 1) ∧ chkH (g1 i) (h1 i) = true ∧
    b1 i = (if A_OO < 2 * h1 i then 2 * h1 i - A_OO else 0) ∧
    (i < 53 → b1 i ≤ b1 (i + 1)) ∧
    (∀ j, i ≤ j → j < 54 → chkCell (g1 i) (g1 (i + 1)) (g1 j) (g1 (j + 1)) (ang1 i j) = true) := by
  have h := t_p1_tbl
  simp only [chkPart1Tables, Bool.and_eq_true] at h
  have hr := chkLoop_true h.1 i hi
  simp only [Bool.and_eq_true] at hr
  rcases hr with ⟨⟨⟨⟨hg, hh⟩, hb⟩, hbm⟩, ha⟩
  refine ⟨(ltN_true_iff _ _).mp hg, hh, ?_, ?_, ?_⟩
  · have heq := (eqN_true_iff _ _).mp hb
    rw [heq]
    cases hc : ltN A_OO (Nat.mul 2 (h1 i))
    · have hle : 2 * h1 i ≤ A_OO := (ltN_false_iff _ _).mp hc
      simp [not_lt.mpr hle]
    · have hlt : A_OO < 2 * h1 i := (ltN_true_iff _ _).mp hc
      simp [hlt]
  · intro hi53
    have hltb : ltN i 53 = true := (ltN_true_iff _ _).mpr hi53
    simp only [hltb] at hbm
    exact (leN_true_iff _ _).mp hbm
  · intro j hij hj54
    have hdj := chkLoop_true ha (j - i) (by simp; omega)
    simp only [nat_add_eq, show i + (j - i) = j by omega] at hdj
    exact hdj
lemma strictMono_of_step {n : Nat} {g : Nat → Nat} (hstep : ∀ i < n, g i < g (i + 1)) :
    ∀ {i j : Nat}, i < j → j ≤ n → g i < g j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact Nat.lt_trans (ih hlt (by omega)) (hstep k (by omega))
    · exact hstep i (by omega)
lemma mono_of_step {n : Nat} {g : Nat → Nat} (hstep : ∀ i < n, g i ≤ g (i + 1)) :
    ∀ {i j : Nat}, i ≤ j → j ≤ n → g i ≤ g j := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact Nat.le_trans (ih (by omega) (by omega)) (hstep k (by omega))
lemma g1_strictMono {i j : Nat} (hij : i < j) (hj : j ≤ 54) : g1 i < g1 j :=
  strictMono_of_step (g := g1) (fun _ hk => (p1_tbl_row hk).1) hij hj
lemma g1_mono {i j : Nat} (hij : i ≤ j) (hj : j ≤ 54) : g1 i ≤ g1 j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (g1_strictMono hlt hj).le
lemma b1_mono {i j : Nat} (hij : i ≤ j) (hj : j < 54) : b1 i ≤ b1 j :=
  mono_of_step (n := 53) (g := b1) (fun k hk => (p1_tbl_row (by omega)).2.2.2.1 hk) hij (by omega)
lemma grid_ends :
    g1 0 = 200000 ∧ g1 21 = 950000 ∧ g1 29 = 1645000 ∧ g1 35 = 1795000 ∧
    g1 51 = 2225000 ∧ g1 54 = 2386000 ∧ b1 35 = 13345 ∧ b1 51 = 30149 ∧
    g2 0 = 950000 ∧ g2 16 = 1645000 ∧ g2 35 = 2225000 ∧
    p1Certs8.length = 54 ∧ p1Certs7a.length = 15 ∧ p1Certs7b.length = 39 ∧
    p1Certs6a.length = 15 ∧ p1Certs6b.length = 39 ∧ p1Certs5.length = 21 := by
  have h := t_chkGridEnds
  simp only [chkGridEnds, Bool.and_eq_true, eqN_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
lemma h1_sound {i : Nat} (hi : i < 54) {r : ℝ}
    (hl : (g1 i : ℝ) / 1000000 ≤ r) (hu : r ≤ 2386 / 1000) :
    (h1 i : ℝ) * uRad ≤ hFun r :=
  hFun_ge_of_chkH hl hu (p1_tbl_row hi).2.1
lemma b1_sound {i : Nat} (hi : i < 54) {r : ℝ}
    (hl : (g1 i : ℝ) / 1000000 ≤ r) (hu : r ≤ 2386 / 1000) :
    (b1 i : ℝ) * uRad ≤ bFun r := by
  have hb := (p1_tbl_row hi).2.2.1
  have hh := h1_sound hi hl hu
  rw [hb]; split_ifs with hlt
  · have hcast : ((2 * h1 i - A_OO : Nat) : ℝ) = 2 * (h1 i : ℝ) - (A_OO : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_lt hlt), Nat.cast_mul]; norm_num
    rw [hcast, sub_mul, mul_assoc, ← aOOR]
    exact le_trans (by linarith) (le_max_right _ _)
  · simp [bFun_nonneg]
lemma ang1_symm (i j : Nat) : ang1 i j = ang1 j i := by
  unfold ang1
  cases hij : leN i j <;> cases hji : leN j i
  · have h1 := (leN_false_iff i j).mp hij; have h2 := (leN_false_iff j i).mp hji; omega
  · rfl
  · rfl
  · have h1 := (leN_true_iff i j).mp hij; have h2 := (leN_true_iff j i).mp hji
    have heq : i = j := by omega
    subst heq; rfl
lemma ang1_sound {i j : Nat} (hi : i < 54) (hj : j < 54) {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1l : (g1 i : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g1 (i + 1) : ℝ) / 1000000)
    (h2l : (g1 j : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g1 (j + 1) : ℝ) / 1000000) :
    (ang1 i j : ℝ) * uRad ≤ ang r1 r2 := by
  rcases le_total i j with hij | hji
  · exact ang_ge_of_chkCell hr1 hr2 h1l h1u h2l h2u ((p1_tbl_row hi).2.2.2.2 j hij hj)
  · rw [ang1_symm, ang_symm]
    exact ang_ge_of_chkCell hr2 hr1 h2l h2u h1l h1u ((p1_tbl_row hj).2.2.2.2 i hji hi)
lemma cell_assign_grid {n : Nat} {g : Nat → Nat} (hstep : ∀ i < n, g i < g (i + 1))
    {r : ℝ} (hl : (g 0 : ℝ) / 1000000 ≤ r) (hu : r < (g n : ℝ) / 1000000) :
    ∃ i < n, (g i : ℝ) / 1000000 ≤ r ∧ r < (g (i + 1) : ℝ) / 1000000 := by
  induction n with
  | zero => linarith
  | succ k ih =>
    by_cases hlt : r < (g k : ℝ) / 1000000
    · obtain ⟨i, hi, h1, h2⟩ := ih (fun m hm => hstep m (by omega)) hlt
      exact ⟨i, by omega, h1, h2⟩
    · push Not at hlt
      exact ⟨k, Nat.lt_succ_self k, hlt, hu⟩
lemma cell_le_of_le {n : Nat} {g : Nat → Nat} (hstep : ∀ i < n, g i < g (i + 1))
    {i j : Nat} (hi : i < n) (_hj : j < n) {r1 r2 : ℝ} (hle : r1 ≤ r2)
    (h1 : (g i : ℝ) / 1000000 ≤ r1) (h2 : r2 < (g (j + 1) : ℝ) / 1000000) :
    i ≤ j := by
  by_contra hgt; push Not at hgt
  have hle_g : g (j + 1) ≤ g i := by
    rcases Nat.eq_or_lt_of_le (show j + 1 ≤ i by omega) with heq | hlt
    · rw [heq]
    · exact (strictMono_of_step (g := g) hstep hlt (by omega)).le
  have hle_R : (g (j + 1) : ℝ) ≤ (g i : ℝ) := by exact_mod_cast hle_g
  linarith
lemma hf2_props :
    (∀ i < 106, chkH (gf2 i) (hf2 i) = true) ∧
    (∀ i < 36, gf2 (3 * i) = g2 i ∧ h2 i = hf2 (3 * i) ∧ b2 i = bf2 (3 * i)) ∧
    (∀ i < 105, gf2 i < gf2 (i + 1) ∧ hf2 i ≤ hf2 (i + 1) ∧ bf2 i ≤ bf2 (i + 1)) := by
  have h := t_hf2
  simp only [chkHF2, Bool.and_eq_true] at h
  refine ⟨fun i hi => chkLoop_true h.1.1 i hi, ?_, ?_⟩
  · intro i hi
    have h1 := chkLoop_true h.1.2 i hi
    simp only [Bool.and_eq_true, eqN_true_iff, nat_mul_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · intro i hi
    have h1 := chkLoop_true h.2 i hi
    simp only [Bool.and_eq_true, ltN_true_iff, leN_true_iff] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
lemma gf2_strictMono {i j : Nat} (hij : i < j) (hj : j ≤ 105) : gf2 i < gf2 j :=
  strictMono_of_step (g := gf2) (fun k hk => (hf2_props.2.2 k hk).1) hij hj
lemma g2_strictMono_step {i : Nat} (hi : i < 35) : g2 i < g2 (i + 1) := by
  have h1 := (hf2_props.2.1 i (by omega)).1
  have h2 := (hf2_props.2.1 (i + 1) (by omega)).1
  rw [← h1, ← h2]
  exact gf2_strictMono (by omega) (by omega)
lemma g2_strictMono {i j : Nat} (hij : i < j) (hj : j ≤ 35) : g2 i < g2 j :=
  strictMono_of_step (g := g2) (fun _ hk => g2_strictMono_step hk) hij hj
lemma g2_mono {i j : Nat} (hij : i ≤ j) (hj : j ≤ 35) : g2 i ≤ g2 j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (g2_strictMono hlt hj).le
lemma hf2_sound {i : Nat} (hi : i < 106) {r : ℝ}
    (hl : (gf2 i : ℝ) / 1000000 ≤ r) (hu : r ≤ 2386 / 1000) :
    (hf2 i : ℝ) * uRad ≤ hFun r :=
  hFun_ge_of_chkH hl hu (hf2_props.1 i hi)
lemma bf2_sound {i : Nat} (hi : i < 106) {r : ℝ}
    (hl : (gf2 i : ℝ) / 1000000 ≤ r) (hu : r ≤ 2386 / 1000) :
    (bf2 i : ℝ) * uRad ≤ bFun r := by
  have hh := hf2_sound hi hl hu
  unfold bf2; dsimp only []
  cases hc : ltN A_OO (Nat.mul 2 (hf2 i))
  · simp [bFun_nonneg]
  · have hlt : A_OO < 2 * hf2 i := (ltN_true_iff _ _).mp hc
    simp only [nat_sub_eq, nat_mul_eq]
    have hcast : ((2 * hf2 i - A_OO : Nat) : ℝ) = 2 * (hf2 i : ℝ) - (A_OO : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_lt hlt), Nat.cast_mul]; norm_num
    rw [hcast, sub_mul, mul_assoc, ← aOOR]
    exact le_trans (by linarith) (le_max_right _ _)
lemma h2_sound {i : Nat} (hi : i ≤ 35) {r : ℝ}
    (hl : (g2 i : ℝ) / 1000000 ≤ r) (hu : r ≤ 2386 / 1000) :
    (h2 i : ℝ) * uRad ≤ hFun r := by
  have ⟨hg, hh, _⟩ := hf2_props.2.1 i (by omega)
  rw [hh]; exact hf2_sound (by omega) (by rw [hg]; exact hl) hu
lemma b2_sound {i : Nat} (hi : i ≤ 35) {r : ℝ}
    (hl : (g2 i : ℝ) / 1000000 ≤ r) (hu : r ≤ 2386 / 1000) :
    (b2 i : ℝ) * uRad ≤ bFun r := by
  have ⟨hg, _, hb⟩ := hf2_props.2.1 i (by omega)
  rw [hb]; exact bf2_sound (by omega) (by rw [hg]; exact hl) hu
lemma ang2_symm (i j : Nat) : ang2 i j = ang2 j i := by
  unfold ang2
  cases hij : leN i j <;> cases hji : leN j i
  · have h1 := (leN_false_iff i j).mp hij; have h2 := (leN_false_iff j i).mp hji; omega
  · rfl
  · rfl
  · have h1 := (leN_true_iff i j).mp hij; have h2 := (leN_true_iff j i).mp hji
    have heq : i = j := by omega
    subst heq; rfl
lemma ang2_sound {i j : Nat} (hi : i < 35) (hj : j < 35) {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1l : (g2 i : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g2 (i + 1) : ℝ) / 1000000)
    (h2l : (g2 j : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g2 (j + 1) : ℝ) / 1000000) :
    (ang2 i j : ℝ) * uRad ≤ ang r1 r2 := by
  have hcell : ∀ a b, a < 35 → a ≤ b → b < 35 →
      chkCell (g2 a) (g2 (a + 1)) (g2 b) (g2 (b + 1)) (ang2 a b) = true := by
    intro a b ha hab hb
    have h1 := chkLoop_true t_ang2 a ha
    have h2 := chkLoop_true h1 (b - a) (by simp; omega)
    simp only [nat_add_eq, show a + (b - a) = b by omega] at h2
    exact h2
  rcases le_total i j with hij | hji
  · exact ang_ge_of_chkCell hr1 hr2 h1l h1u h2l h2u (hcell i j hi hij hj)
  · rw [ang2_symm, ang_symm]
    exact ang_ge_of_chkCell hr2 hr1 h2l h2u h1l h1u (hcell j i hj hji hi)
lemma quad_le_of_ang_ge {r1 r2 θ : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) (hang : θ ≤ ang r1 r2) :
    r1 ^ 2 + r2 ^ 2 - 4 - 2 * Real.cos θ * r1 * r2 ≤ 0 := by
  have hg_lt : gCos r1 r2 < 1 := by
    by_contra hge; push Not at hge
    have : ang r1 r2 = 0 := by
      unfold ang; rw [min_eq_left hge, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), Real.arccos_one]
    linarith
  have hcos_le : Real.cos (ang r1 r2) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ0.le, hθpi⟩ ⟨ang_nonneg _ _, ang_le_pi _ _⟩ hang
  have hg_le : gCos r1 r2 ≤ Real.cos (ang r1 r2) := by
    unfold ang
    rw [min_eq_right hg_lt.le, Real.cos_arccos (le_max_left _ _) (max_le (by norm_num) hg_lt.le)]
    exact le_max_right _ _
  have hcle : gCos r1 r2 ≤ Real.cos θ := le_trans hg_le hcos_le
  rw [gCos, div_le_iff₀ (by positivity)] at hcle
  linarith
lemma boxAng2_le_corners {l1 u1 l2 u2 : Nat} :
    boxAng2 l1 u1 l2 u2 ≤ ang2 l1 l2 ∧
    boxAng2 l1 u1 l2 u2 ≤ ang2 (u1 - 1) l2 ∧
    boxAng2 l1 u1 l2 u2 ≤ ang2 l1 (u2 - 1) ∧
    boxAng2 l1 u1 l2 u2 ≤ ang2 (u1 - 1) (u2 - 1) := by
  unfold boxAng2; simp only [nat_sub_eq]
  cases hc1 : eqN (u1 - 1) l1 <;> cases hc2 : eqN (u2 - 1) l2 <;> simp only [minN_eq]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have heq2 : u2 - 1 = l2 := (eqN_true_iff _ _).mp hc2
    rw [heq2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have heq1 : u1 - 1 = l1 := (eqN_true_iff _ _).mp hc1
    rw [heq1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have heq1 : u1 - 1 = l1 := (eqN_true_iff _ _).mp hc1
    have heq2 : u2 - 1 = l2 := (eqN_true_iff _ _).mp hc2
    rw [heq1, heq2]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
lemma g2_pos {i : Nat} (hi : i ≤ 35) : (0 : ℝ) < (g2 i : ℝ) / 1000000 := by
  have h0 : g2 0 = 950000 := grid_ends.2.2.2.2.2.2.2.2.1
  have hle : g2 0 ≤ g2 i := g2_mono (Nat.zero_le i) hi
  have hR : (950000 : ℝ) ≤ (g2 i : ℝ) := by exact_mod_cast (show 950000 ≤ g2 i by omega)
  linarith
lemma g2_div_le {i j : Nat} (hij : i ≤ j) (hj : j ≤ 35) :
    (g2 i : ℝ) / 1000000 ≤ (g2 j : ℝ) / 1000000 := by
  have hR : (g2 i : ℝ) ≤ (g2 j : ℝ) := by exact_mod_cast g2_mono hij hj
  linarith
lemma g2_le_2386 {i : Nat} (hi : i ≤ 35) : (g2 i : ℝ) / 1000000 ≤ 2386 / 1000 := by
  have hg35 : g2 35 = 2225000 := grid_ends.2.2.2.2.2.2.2.2.2.2.1
  have hle := g2_mono hi le_rfl
  have hR : (g2 i : ℝ) ≤ 2225000 := by exact_mod_cast (show g2 i ≤ 2225000 by omega)
  linarith
lemma boxAng2_sound {l1 u1 l2 u2 : Nat} (h1 : l1 < u1) (hu1 : u1 ≤ 35)
    (h2 : l2 < u2) (hu2 : u2 ≤ 35) {r1 r2 : ℝ}
    (h1l : (g2 l1 : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g2 u1 : ℝ) / 1000000)
    (h2l : (g2 l2 : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g2 u2 : ℝ) / 1000000) :
    (boxAng2 l1 u1 l2 u2 : ℝ) * uRad ≤ ang r1 r2 := by
  set k := boxAng2 l1 u1 l2 u2
  by_cases hk0 : k = 0
  · rw [hk0]; simp [ang_nonneg]
  have ⟨hc00, hc10, hc01, hc11⟩ := boxAng2_le_corners (l1 := l1) (u1 := u1) (l2 := l2) (u2 := u2)
  have hl1p := g2_pos (by omega : l1 ≤ 35)
  have hu1p := g2_pos hu1
  have hl2p := g2_pos (by omega : l2 ≤ 35)
  have hu2p := g2_pos hu2
  have hθ0 : 0 < (k : ℝ) * uRad := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) uRad_pos
  have hu1eq : (u1 - 1) + 1 = u1 := by omega
  have hu2eq : (u2 - 1) + 1 = u2 := by omega
  have ha00 : (k : ℝ) * uRad ≤ ang ((g2 l1 : ℝ) / 1000000) ((g2 l2 : ℝ) / 1000000) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc00) uRad_pos.le)
      (ang2_sound (by omega) (by omega) hl1p hl2p le_rfl (g2_div_le (by omega) (by omega))
        le_rfl (g2_div_le (by omega) (by omega)))
  have hθpi : (k : ℝ) * uRad ≤ Real.pi := le_trans ha00 (ang_le_pi _ _)
  have ha01 : (k : ℝ) * uRad ≤ ang ((g2 l1 : ℝ) / 1000000) ((g2 u2 : ℝ) / 1000000) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc01) uRad_pos.le)
      (ang2_sound (by omega) (by omega) hl1p hu2p le_rfl (g2_div_le (by omega) (by omega))
        (g2_div_le (by omega) hu2) (by rw [hu2eq]))
  have ha10 : (k : ℝ) * uRad ≤ ang ((g2 u1 : ℝ) / 1000000) ((g2 l2 : ℝ) / 1000000) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc10) uRad_pos.le)
      (ang2_sound (by omega) (by omega) hu1p hl2p (g2_div_le (by omega) hu1) (by rw [hu1eq])
        le_rfl (g2_div_le (by omega) (by omega)))
  have ha11 : (k : ℝ) * uRad ≤ ang ((g2 u1 : ℝ) / 1000000) ((g2 u2 : ℝ) / 1000000) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc11) uRad_pos.le)
      (ang2_sound (by omega) (by omega) hu1p hu2p (g2_div_le (by omega) hu1) (by rw [hu1eq])
        (g2_div_le (by omega) hu2) (by rw [hu2eq]))
  have hq := quad2_le_corners h1l h1u h2l h2u
    (quad_le_of_ang_ge hl1p hl2p hθ0 hθpi ha00) (quad_le_of_ang_ge hl1p hu2p hθ0 hθpi ha01)
    (quad_le_of_ang_ge hu1p hl2p hθ0 hθpi ha10) (quad_le_of_ang_ge hu1p hu2p hθ0 hθpi ha11)
  apply ang_ge_of_quad_le (by linarith) (by linarith) hθ0.le hθpi
  linarith
noncomputable def phiExact (m : Nat) (r1 r2 : ℝ) : ℝ :=
  match m with
  | 0 => ang r1 r2
  | m1 + 1 => max (ang r1 r2) (hFun r1 + hFun r2 + (m1 : ℝ) * aOOR)
lemma phiExact_symm (m : Nat) (r1 r2 : ℝ) : phiExact m r1 r2 = phiExact m r2 r1 := by
  cases m with
  | zero => exact ang_symm r1 r2
  | succ m1 => simp only [phiExact, ang_symm r1 r2, add_comm (hFun r1)]
def phiM0 (m a s : Nat) : Nat :=
  match m with
  | 0 => a
  | m1 + 1 => max a (s + m1 * A_OO)
lemma micro_cell_assign {i : Nat} (hi : i < 35) {r : ℝ}
    (hl : (g2 i : ℝ) / 1000000 ≤ r) (hu : r ≤ (g2 (i + 1) : ℝ) / 1000000) :
    ∃ s < 3, (gf2 (3 * i + s) : ℝ) / 1000000 ≤ r ∧ r ≤ (gf2 (3 * i + s + 1) : ℝ) / 1000000 := by
  have h0 : gf2 (3 * i) = g2 i := (hf2_props.2.1 i (by omega)).1
  have h3 : gf2 (3 * i + 3) = g2 (i + 1) := by
    have := (hf2_props.2.1 (i + 1) (by omega)).1
    simpa [Nat.mul_add] using this
  by_cases hc1 : r ≤ (gf2 (3 * i + 1) : ℝ) / 1000000
  · exact ⟨0, by omega, by simpa [h0] using hl, hc1⟩
  · push Not at hc1
    by_cases hc2 : r ≤ (gf2 (3 * i + 2) : ℝ) / 1000000
    · exact ⟨1, by omega, hc1.le, hc2⟩
    · push Not at hc2
      exact ⟨2, by omega, hc2.le, by simpa [h3] using hu⟩
lemma chkMicroCellPhi_sound {i j m v : Nat} (hi : i < 35) (hj : j < 35) (hm : 1 ≤ m)
    {r1 r2 : ℝ} (h1l : (g2 i : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g2 (i + 1) : ℝ) / 1000000)
    (h2l : (g2 j : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g2 (j + 1) : ℝ) / 1000000)
    (hchk : chkMicroCellPhi i j m v = true) :
    (v : ℝ) * uRad ≤ phiExact m r1 r2 := by
  obtain ⟨m1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hr1p : 0 < r1 := lt_of_lt_of_le (g2_pos (by omega)) h1l
  have hr2p : 0 < r2 := lt_of_lt_of_le (g2_pos (by omega)) h2l
  have hr1u : r1 ≤ 2386 / 1000 := le_trans h1u (g2_le_2386 (by omega))
  have hr2u : r2 ≤ 2386 / 1000 := le_trans h2u (g2_le_2386 (by omega))
  unfold chkMicroCellPhi at hchk
  cases hc1 : leN v (ang2 i j)
  · simp only [hc1] at hchk
    cases hc2 : leN v (Nat.add (Nat.add (h2 i) (h2 j)) (Nat.mul (Nat.sub (m1 + 1) 1) A_OO))
    · simp only [hc2] at hchk
      obtain ⟨si, hsi, hf1l, hf1u⟩ := micro_cell_assign hi h1l h1u
      obtain ⟨sj, hsj, hf2l, hf2u⟩ := micro_cell_assign hj h2l h2u
      have hm1 := chkLoop_true (chkLoop_true hchk si hsi) sj hsj
      cases hc3 : leN v (Nat.add (Nat.add (hf2 (Nat.add (Nat.mul 3 i) si))
          (hf2 (Nat.add (Nat.mul 3 j) sj))) (Nat.mul (Nat.sub (m1 + 1) 1) A_OO))
      · simp only [hc3] at hm1
        exact le_trans (ang_ge_of_chkCell hr1p hr2p hf1l hf1u hf2l hf2u hm1) (le_max_left _ _)
      · have hle : v ≤ hf2 (3 * i + si) + hf2 (3 * j + sj) + m1 * A_OO := by
          have := (leN_true_iff _ _).mp hc3; simp at this; exact this
        have hh1 := hf2_sound (by omega : 3 * i + si < 106) hf1l hr1u
        have hh2 := hf2_sound (by omega : 3 * j + sj < 106) hf2l hr2u
        have hR : (v : ℝ) * uRad ≤ ((hf2 (3 * i + si) : ℝ) + (hf2 (3 * j + sj) : ℝ) + (m1 : ℝ) * (A_OO : ℝ)) * uRad :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le
        rw [add_mul, add_mul, mul_assoc, ← aOOR] at hR
        exact le_trans (by linarith) (le_max_right _ _)
    · have hle : v ≤ h2 i + h2 j + m1 * A_OO := by
        have := (leN_true_iff _ _).mp hc2; simp at this; exact this
      have hh1 := h2_sound (by omega : i ≤ 35) h1l hr1u
      have hh2 := h2_sound (by omega : j ≤ 35) h2l hr2u
      have hR : (v : ℝ) * uRad ≤ ((h2 i : ℝ) + (h2 j : ℝ) + (m1 : ℝ) * (A_OO : ℝ)) * uRad :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le
      rw [add_mul, add_mul, mul_assoc, ← aOOR] at hR
      exact le_trans (by linarith) (le_max_right _ _)
  · have hle : v ≤ ang2 i j := (leN_true_iff _ _).mp hc1
    exact le_trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le)
      (ang2_sound hi hj hr1p hr2p h1l h1u h2l h2u)) (le_max_left _ _)
lemma phiVal_sound {i j m : Nat} (hi : i < 35) (hj : j < 35) {r1 r2 : ℝ}
    (h1l : (g2 i : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g2 (i + 1) : ℝ) / 1000000)
    (h2l : (g2 j : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g2 (j + 1) : ℝ) / 1000000) :
    let p := match leN i j with | true => (phi4T.at i).at j | false => (phi4T.at j).at i
    (phiVal m (ang2 i j) (h2 i + h2 j) p : ℝ) * uRad ≤ phiExact m r1 r2 := by
  dsimp only []
  have hr1p : 0 < r1 := lt_of_lt_of_le (g2_pos (by omega)) h1l
  have hr2p : 0 < r2 := lt_of_lt_of_le (g2_pos (by omega)) h2l
  have hr1u : r1 ≤ 2386 / 1000 := le_trans h1u (g2_le_2386 (by omega))
  have hr2u : r2 ≤ 2386 / 1000 := le_trans h2u (g2_le_2386 (by omega))
  have hbase : ∀ m1 : Nat,
      max ((ang2 i j : ℝ) * uRad) (((h2 i + h2 j + m1 * A_OO : Nat) : ℝ) * uRad) ≤
        phiExact (m1 + 1) r1 r2 := by
    intro m1
    apply max_le_max (ang2_sound hi hj hr1p hr2p h1l h1u h2l h2u)
    have hh1 := h2_sound (by omega : i ≤ 35) h1l hr1u
    have hh2 := h2_sound (by omega : j ≤ 35) h2l hr2u
    push_cast; rw [add_mul, add_mul, mul_assoc, ← aOOR]; linarith
  cases m with
  | zero => exact ang2_sound hi hj hr1p hr2p h1l h1u h2l h2u
  | succ m1 =>
    have hphi4_at : ∀ a b, a < 35 → a ≤ b → b < 35 →
        let q := (phi4T.at a).at b
        chkMicroCellPhi a b 1 q.1 = true ∧ chkMicroCellPhi a b 2 q.2.1 = true ∧
        chkMicroCellPhi a b 3 q.2.2.1 = true ∧ chkMicroCellPhi a b 4 q.2.2.2 = true := by
      intro a b ha hab hb
      have h1 := chkLoop_true t_phi4 a ha
      have h2 := chkLoop_true h1 (b - a) (by simp; omega)
      simp only [nat_add_eq, show a + (b - a) = b by omega, Bool.and_eq_true] at h2
      exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    have hmicro : ∀ m' : Nat, 1 ≤ m' → m' ≤ 4 →
        (let p := match leN i j with | true => (phi4T.at i).at j | false => (phi4T.at j).at i
         let v := match m' with | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2.1 | _ => p.2.2.2
         (v : ℝ) * uRad ≤ phiExact m' r1 r2) := by
      intro m' hm1 hm4; dsimp only []
      cases hij : leN i j
      · have hlt : j < i := (leN_false_iff i j).mp hij
        have ⟨c1, c2, c3, c4⟩ := hphi4_at j i hj hlt.le hi
        rw [phiExact_symm]
        rcases (show m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 by omega) with rfl | rfl | rfl | rfl
        · exact chkMicroCellPhi_sound hj hi (by omega) h2l h2u h1l h1u c1
        · exact chkMicroCellPhi_sound hj hi (by omega) h2l h2u h1l h1u c2
        · exact chkMicroCellPhi_sound hj hi (by omega) h2l h2u h1l h1u c3
        · exact chkMicroCellPhi_sound hj hi (by omega) h2l h2u h1l h1u c4
      · have hle : i ≤ j := (leN_true_iff i j).mp hij
        have ⟨c1, c2, c3, c4⟩ := hphi4_at i j hi hle hj
        rcases (show m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 by omega) with rfl | rfl | rfl | rfl
        · exact chkMicroCellPhi_sound hi hj (by omega) h1l h1u h2l h2u c1
        · exact chkMicroCellPhi_sound hi hj (by omega) h1l h1u h2l h2u c2
        · exact chkMicroCellPhi_sound hi hj (by omega) h1l h1u h2l h2u c3
        · exact chkMicroCellPhi_sound hi hj (by omega) h1l h1u h2l h2u c4
    match m1 with
    | 0 =>
      simp only [phiVal, maxN_eq, nat_add_eq, nat_mul_eq, Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
      exact max_le (hbase 0) (hmicro 1 (by omega) (by omega))
    | 1 =>
      simp only [phiVal, maxN_eq, nat_add_eq, nat_mul_eq, Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
      exact max_le (hbase 1) (hmicro 2 (by omega) (by omega))
    | 2 =>
      simp only [phiVal, maxN_eq, nat_add_eq, nat_mul_eq, Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
      exact max_le (hbase 2) (hmicro 3 (by omega) (by omega))
    | 3 =>
      simp only [phiVal, maxN_eq, nat_add_eq, nat_mul_eq, Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
      exact max_le (hbase 3) (hmicro 4 (by omega) (by omega))
    | n + 4 =>
      simp only [phiVal, maxN_eq, nat_add_eq, nat_mul_eq, Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
      exact hbase (n + 4)
lemma ib2_symm (i j : Nat) : ib2 i j = ib2 j i := by
  unfold ib2
  cases hij : leN i j <;> cases hji : leN j i
  · have h1 := (leN_false_iff i j).mp hij; have h2 := (leN_false_iff j i).mp hji; omega
  · rfl
  · rfl
  · have h1 := (leN_true_iff i j).mp hij; have h2 := (leN_true_iff j i).mp hji
    have heq : i = j := by omega
    subst heq; rfl
lemma ib2_sound {i j : Nat} (hi : i < 35) (hj : j < 35) {r1 r2 : ℝ}
    (h1l : (g2 i : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g2 (i + 1) : ℝ) / 1000000)
    (h2l : (g2 j : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g2 (j + 1) : ℝ) / 1000000) :
    (ib2 i j : ℝ) * uRad ≤ 2 * ang r1 r2 + bFun r1 + bFun r2 := by
  have hchk_all : ∀ a b, a < 35 → a ≤ b → b < 35 → chkMicroCellIB a b (ib2 a b) = true := by
    intro a b ha hab hb
    have hrange : ∀ lo hi', lo ≤ a → a < hi' → chkIB2Range lo hi' = true →
        chkMicroCellIB a b (ib2 a b) = true := by
      intro lo hi' hlo hhi htb
      have h1 := chkLoop_true htb (a - lo) (by simp; omega)
      simp only [nat_add_eq, show lo + (a - lo) = a by omega] at h1
      have h2 := chkLoop_true h1 (b - a) (by simp; omega)
      simp only [show a + (b - a) = b by omega] at h2
      exact h2
    by_cases h7 : a < 7
    · exact hrange 0 7 (by omega) h7 t_ib2_0
    · by_cases h16 : a < 16
      · exact hrange 7 16 (by omega) h16 t_ib2_1
      · exact hrange 16 35 (by omega) ha t_ib2_2
  have hmicro : ∀ a b, a < 35 → b < 35 → ∀ x y : ℝ,
      (g2 a : ℝ) / 1000000 ≤ x → x ≤ (g2 (a + 1) : ℝ) / 1000000 →
      (g2 b : ℝ) / 1000000 ≤ y → y ≤ (g2 (b + 1) : ℝ) / 1000000 →
      chkMicroCellIB a b (ib2 a b) = true →
      (ib2 a b : ℝ) * uRad ≤ 2 * ang x y + bFun x + bFun y := by
    intro a b ha hb x y hxl hxu hyl hyu hchk
    have hxp : 0 < x := lt_of_lt_of_le (g2_pos (by omega)) hxl
    have hyp : 0 < y := lt_of_lt_of_le (g2_pos (by omega)) hyl
    have hxu' : x ≤ 2386 / 1000 := le_trans hxu (g2_le_2386 (by omega))
    have hyu' : y ≤ 2386 / 1000 := le_trans hyu (g2_le_2386 (by omega))
    unfold chkMicroCellIB at hchk
    cases hc1 : leN (ib2 a b) (Nat.add (Nat.add (Nat.mul 2 (ang2 a b)) (b2 a)) (b2 b))
    · simp only [hc1] at hchk
      obtain ⟨sa, hsa, hfx1, hfx2⟩ := micro_cell_assign ha hxl hxu
      obtain ⟨sb, hsb, hfy1, hfy2⟩ := micro_cell_assign hb hyl hyu
      have hm := chkLoop_true (chkLoop_true hchk sa hsa) sb hsb
      cases hc2 : leN (ib2 a b) (Nat.add (bf2 (Nat.add (Nat.mul 3 a) sa)) (bf2 (Nat.add (Nat.mul 3 b) sb)))
      · simp only [hc2] at hm
        have hgt : bf2 (3 * a + sa) + bf2 (3 * b + sb) < ib2 a b := by
          have := (leN_false_iff _ _).mp hc2; simp at this; exact this
        have hang := ang_ge_of_chkCell hxp hyp hfx1 hfx2 hfy1 hfy2 hm
        have hba := bf2_sound (by omega : 3 * a + sa < 106) hfx1 hxu'
        have hbb := bf2_sound (by omega : 3 * b + sb < 106) hfy1 hyu'
        have hreq : ib2 a b ≤ 2 * ((ib2 a b - (bf2 (3 * a + sa) + bf2 (3 * b + sb)) + 1) / 2)
            + bf2 (3 * a + sa) + bf2 (3 * b + sb) := by omega
        have hR : (ib2 a b : ℝ) * uRad ≤
            (2 * (((ib2 a b - (bf2 (3 * a + sa) + bf2 (3 * b + sb)) + 1) / 2 : Nat) : ℝ)
              + (bf2 (3 * a + sa) : ℝ) + (bf2 (3 * b + sb) : ℝ)) * uRad :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hreq) uRad_pos.le
        simp only [nat_div_eq, nat_sub_eq, nat_add_eq, nat_mul_eq] at hang
        linarith
      · have hle : ib2 a b ≤ bf2 (3 * a + sa) + bf2 (3 * b + sb) := by
          have := (leN_true_iff _ _).mp hc2; simp at this; exact this
        have hba := bf2_sound (by omega : 3 * a + sa < 106) hfx1 hxu'
        have hbb := bf2_sound (by omega : 3 * b + sb < 106) hfy1 hyu'
        have hR : (ib2 a b : ℝ) * uRad ≤ ((bf2 (3 * a + sa) : ℝ) + (bf2 (3 * b + sb) : ℝ)) * uRad :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le
        linarith [ang_nonneg x y]
    · have hle : ib2 a b ≤ 2 * ang2 a b + b2 a + b2 b := by
        have := (leN_true_iff _ _).mp hc1; simp at this; exact this
      have hang := ang2_sound ha hb hxp hyp hxl hxu hyl hyu
      have hba := b2_sound (by omega : a ≤ 35) hxl hxu'
      have hbb := b2_sound (by omega : b ≤ 35) hyl hyu'
      have hR : (ib2 a b : ℝ) * uRad ≤ (2 * (ang2 a b : ℝ) + (b2 a : ℝ) + (b2 b : ℝ)) * uRad :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le
      linarith
  rcases le_total i j with hij | hji
  · exact hmicro i j hi hj r1 r2 h1l h1u h2l h2u (hchk_all i j hi hij hj)
  · rw [ib2_symm, ang_symm, add_assoc, add_comm (bFun r1), ← add_assoc]
    exact hmicro j i hj hi r2 r1 h2l h2u h1l h1u (hchk_all j i hj hji hi)
lemma cellChkM0_sound {w shY yn ln sh a s : Nat}
    (hchk : cellChkM0 w shY yn ln sh a s = true) :
    ∀ m ≤ 10, ln + yn * m ≤ w * phiM0 m a s + shY * m + sh := by
  unfold cellChkM0 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨h0, hrest⟩
  have hm0_le : ln ≤ w * a + sh := by have := (leN_true_iff _ _).mp h0; simp at this; exact this
  intro m hm10
  cases m with
  | zero => simpa [phiM0] using hm0_le
  | succ m1 =>
    simp only [phiM0]
    cases hyn : leN yn shY
    · simp only [hyn] at hrest
      have hgt : shY < yn := (leN_false_iff _ _).mp hyn
      simp only [nat_sub_eq] at hrest
      set yp := yn - shY
      have hgoal_iff : ln + yp * (m1 + 1) ≤ w * max a (s + m1 * A_OO) + sh →
          ln + yn * (m1 + 1) ≤ w * max a (s + m1 * A_OO) + shY * (m1 + 1) + sh := by
        intro h; have hyn_eq : yn = shY + yp := by omega
        rw [hyn_eq, Nat.add_mul]; omega
      apply hgoal_iff
      cases hsl : leN (Nat.mul w A_OO) yp
      · simp only [hsl, Bool.and_eq_true] at hrest
        have hlt_sl : yp < w * A_OO := by have := (leN_false_iff _ _).mp hsl; simp at this; exact this
        rcases hrest with ⟨hcm0, hcm1⟩
        have hm0_ineq := (leN_true_iff _ _).mp hcm0
        have hm1_ineq := (leN_true_iff _ _).mp hcm1
        simp only [nat_add_eq, nat_mul_eq, nat_div_eq] at hm0_ineq hm1_ineq
        set m0 := match ltN s a with | true => minN 10 (Nat.succ ((a - s) / A_OO)) | false => 1
        set m1_idx := minN 10 (Nat.succ m0)
        by_cases hcmp : m1 + 1 ≤ m0
        · have hmax_m0 : maxN a (s + (m0 - 1) * A_OO) = a ∨ m0 = 1 := by
            cases hsa : ltN s a
            · right; simp [m0, hsa]
            · left
              have hlt_sa : s < a := (ltN_true_iff _ _).mp hsa
              have hm0_def : m0 = min 10 ((a - s) / A_OO + 1) := by simp [m0, hsa, minN_eq]
              have hle_div : m0 - 1 ≤ (a - s) / A_OO := by omega
              have hmul_le : (m0 - 1) * A_OO ≤ a - s :=
                Nat.le_trans (Nat.mul_le_mul_right A_OO hle_div) (Nat.div_mul_le_self (a - s) A_OO)
              rw [maxN_eq]; exact Nat.max_eq_left (by omega)
          rcases hmax_m0 with hma | hm01
          · rw [hma] at hm0_ineq
            have h1 : yp * (m1 + 1) ≤ m0 * yp := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right yp hcmp
            have h2 : w * a ≤ w * max a (s + m1 * A_OO) := Nat.mul_le_mul_left w (Nat.le_max_left _ _)
            omega
          · have h1_eq : m1 = 0 := by omega
            rw [hm01, maxN_eq] at hm0_ineq
            rw [h1_eq]
            simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hm0_ineq ⊢
            have : yp * 1 = 1 * yp := by omega
            omega
        · have hge_m1 : m1_idx ≤ m1 + 1 := by
            have : m1_idx = min 10 (m0 + 1) := by simp [m1_idx, minN_eq]
            omega
          by_cases hm1_10 : m1_idx = 10
          · have hm1_9 : m1 = 9 := by omega
            rw [hm1_10, maxN_eq] at hm1_ineq
            rw [hm1_9]
            simp only [Nat.reduceSub] at hm1_ineq ⊢
            have : yp * 10 = 10 * yp := by omega
            omega
          · have hm1_def : m1_idx = m0 + 1 := by
              have : m1_idx = min 10 (m0 + 1) := by simp [m1_idx, minN_eq]
              omega
            have hmax_m1 : maxN a (s + (m1_idx - 1) * A_OO) = s + (m1_idx - 1) * A_OO := by
              rw [maxN_eq]; apply Nat.max_eq_right
              cases hsa : ltN s a
              · have hge : a ≤ s := (ltN_false_iff _ _).mp hsa; omega
              · have hlt : s < a := (ltN_true_iff _ _).mp hsa
                have hm0_eq : m0 = 1 + (a - s) / A_OO := by
                  have : m0 = min 10 ((a - s) / A_OO + 1) := by simp [m0, hsa, minN_eq]
                  omega
                have hgt_div : a - s < m0 * A_OO := by
                  have hrem := Nat.div_add_mod (a - s) A_OO
                  have hmlt := Nat.mod_lt (a - s) (by decide : 0 < A_OO)
                  rw [hm0_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
                have : m1_idx - 1 = m0 := by omega
                rw [this]; omega
            rw [hmax_m1] at hm1_ineq
            set d := m1 + 1 - m1_idx
            have hd1 : m1 + 1 = m1_idx + d := by omega
            have hd2 : m1 = (m1_idx - 1) + d := by omega
            have hdy : d * yp ≤ d * (w * A_OO) := Nat.mul_le_mul_left d hlt_sl.le
            have hmul_max : w * (s + m1 * A_OO) ≤ w * max a (s + m1 * A_OO) :=
              Nat.mul_le_mul_left w (Nat.le_max_right _ _)
            have hexp : w * (s + m1 * A_OO) = w * (s + (m1_idx - 1) * A_OO) + d * (w * A_OO) := by
              rw [hd2, Nat.add_mul, ← Nat.add_assoc, Nat.mul_add]
              have : w * (d * A_OO) = d * (w * A_OO) := by rw [← Nat.mul_assoc, Nat.mul_comm w d, Nat.mul_assoc]
              omega
            have hlin : yp * (m1 + 1) = m1_idx * yp + d * yp := by
              rw [hd1, Nat.mul_add, Nat.mul_comm yp m1_idx, Nat.mul_comm yp d]
            omega
      · simp only [hsl] at hrest
        have hge_sl : w * A_OO ≤ yp := by have := (leN_true_iff _ _).mp hsl; simp at this; exact this
        have h10 := (leN_true_iff _ _).mp hrest
        simp only [nat_add_eq, nat_mul_eq, maxN_eq] at h10
        set d := 10 - (m1 + 1)
        have hd1 : 10 = (m1 + 1) + d := by omega
        have hd2 : 9 = m1 + d := by omega
        have hmax_step : max a (s + 9 * A_OO) ≤ max a (s + m1 * A_OO) + d * A_OO := by
          apply max_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
          have : s + 9 * A_OO = (s + m1 * A_OO) + d * A_OO := by rw [hd2, Nat.add_mul]; omega
          rw [this]; exact Nat.add_le_add_right (Nat.le_max_right _ _) _
        have hw_step : w * max a (s + 9 * A_OO) ≤ w * max a (s + m1 * A_OO) + d * (w * A_OO) := by
          calc w * max a (s + 9 * A_OO)
              ≤ w * (max a (s + m1 * A_OO) + d * A_OO) := Nat.mul_le_mul_left w hmax_step
            _ = w * max a (s + m1 * A_OO) + d * (w * A_OO) := by
                rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm w d, Nat.mul_assoc]
        have hdy : d * (w * A_OO) ≤ d * yp := Nat.mul_le_mul_left d hge_sl
        have h10y : 10 * yp = yp * (m1 + 1) + d * yp := by
          rw [hd1, Nat.add_mul, Nat.mul_comm (m1 + 1) yp]
        omega
    · have hle : yn ≤ shY := (leN_true_iff _ _).mp hyn
      have h1 : yn * (m1 + 1) ≤ shY * (m1 + 1) := Nat.mul_le_mul_right _ hle
      have h2 : w * a ≤ w * max a (s + m1 * A_OO) := Nat.mul_le_mul_left w (Nat.le_max_left _ _)
      omega
lemma cellChkAt_sound {w shY yn ln sh i j : Nat} (hi : i < 35) (hj : j < 35)
    (hchk : cellChkAt w shY yn ln sh i j (h2 i) = true) {r1 r2 : ℝ}
    (h1l : (g2 i : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g2 (i + 1) : ℝ) / 1000000)
    (h2l : (g2 j : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g2 (j + 1) : ℝ) / 1000000)
    {m : Nat} (hm : m ≤ 10) :
    ((ln + yn * m : Nat) : ℝ) * uRad ≤
      (w : ℝ) * phiExact m r1 r2 + ((shY * m + sh : Nat) : ℝ) * uRad := by
  have hr1p : 0 < r1 := lt_of_lt_of_le (g2_pos (by omega)) h1l
  have hr2p : 0 < r2 := lt_of_lt_of_le (g2_pos (by omega)) h2l
  have hr1u : r1 ≤ 2386 / 1000 := le_trans h1u (g2_le_2386 (by omega))
  have hr2u : r2 ≤ 2386 / 1000 := le_trans h2u (g2_le_2386 (by omega))
  unfold cellChkAt at hchk; dsimp only [] at hchk
  cases hc : cellChkM0 w shY yn ln sh (ang2 i j) (Nat.add (h2 i) (h2 j))
  · simp only [hc] at hchk
    have hloop := (leN_true_iff _ _).mp (chkLoop_true hchk m (by omega))
    simp only [nat_add_eq, nat_mul_eq] at hloop
    have hpv := phiVal_sound (m := m) hi hj h1l h1u h2l h2u
    dsimp only [] at hpv
    have hR : ((ln + yn * m : Nat) : ℝ) * uRad ≤
        ((w : ℝ) * (phiVal m (ang2 i j) (h2 i + h2 j)
          (match leN i j with | true => (phi4T.at i).at j | false => (phi4T.at j).at i) : ℝ)
          + ((shY * m + sh : Nat) : ℝ)) * uRad :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show ln + yn * m ≤ w * phiVal m (ang2 i j) (h2 i + h2 j)
        (match leN i j with | true => (phi4T.at i).at j | false => (phi4T.at j).at i) + (shY * m + sh) by omega)) uRad_pos.le
    rw [add_mul, mul_assoc] at hR
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    nlinarith
  · have hm0 := cellChkM0_sound hc m hm
    simp only [nat_add_eq] at hm0
    have hphi_ge : (phiM0 m (ang2 i j) (h2 i + h2 j) : ℝ) * uRad ≤ phiExact m r1 r2 := by
      cases m with
      | zero => exact ang2_sound hi hj hr1p hr2p h1l h1u h2l h2u
      | succ m1 =>
        simp only [phiM0, phiExact, Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
        apply max_le_max (ang2_sound hi hj hr1p hr2p h1l h1u h2l h2u)
        have hh1 := h2_sound (by omega : i ≤ 35) h1l hr1u
        have hh2 := h2_sound (by omega : j ≤ 35) h2l hr2u
        push_cast; rw [add_mul, add_mul, mul_assoc, ← aOOR]; linarith
    have hR : ((ln + yn * m : Nat) : ℝ) * uRad ≤
        ((w : ℝ) * (phiM0 m (ang2 i j) (h2 i + h2 j) : ℝ) + ((shY * m + sh : Nat) : ℝ)) * uRad :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show ln + yn * m ≤ w * phiM0 m (ang2 i j) (h2 i + h2 j) + (shY * m + sh) by omega))
        uRad_pos.le
    rw [add_mul, mul_assoc] at hR
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    nlinarith
lemma chkBoxArcGo_sound (fuel : Nat) :
    ∀ {w shY yn ln sh l1 u1 l2 u2 i j : Nat},
      l1 ≤ i → i < u1 → u1 ≤ 35 → l2 ≤ j → j < u2 → u2 ≤ 35 →
      chkBoxArcGo fuel w shY yn ln sh l1 u1 l2 u2 = true →
      ∀ {r1 r2 : ℝ}, (g2 i : ℝ) / 1000000 ≤ r1 → r1 ≤ (g2 (i + 1) : ℝ) / 1000000 →
      (g2 j : ℝ) / 1000000 ≤ r2 → r2 ≤ (g2 (j + 1) : ℝ) / 1000000 →
      ∀ {m : Nat}, m ≤ 10 →
      ((ln + yn * m : Nat) : ℝ) * uRad ≤
        (w : ℝ) * phiExact m r1 r2 + ((shY * m + sh : Nat) : ℝ) * uRad := by
  induction fuel with
  | zero =>
    intro w shY yn ln sh l1 u1 l2 u2 i j hli hiu hu1 hlj hju hu2 hchk r1 r2 h1l h1u h2l h2u m hm
    exact cellChkAt_sound (by omega) (by omega) (chkRange_true (chkRange_true hchk i hli hiu) j hlj hju)
      h1l h1u h2l h2u hm
  | succ k ih =>
    intro w shY yn ln sh l1 u1 l2 u2 i j hli hiu hu1 hlj hju hu2 hchk r1 r2 h1l h1u h2l h2u m hm
    unfold chkBoxArcGo at hchk; dsimp only [] at hchk
    cases hsm : leN (Nat.mul (Nat.sub u1 l1) (Nat.sub u2 l2)) 6
    · simp only [hsm] at hchk
      cases hbox : cellChkM0 w shY yn ln sh (boxAng2 l1 u1 l2 u2) (Nat.add (h2 l1) (h2 l2))
      · simp only [hbox] at hchk
        cases hdir : leN (Nat.sub u2 l2) (Nat.sub u1 l1)
        · simp only [hdir, Bool.and_eq_true, nat_div_eq, nat_add_eq] at hchk
          set mid := (l2 + u2) / 2
          by_cases hjm : j < mid
          · exact ih hli hiu hu1 hlj hjm (by omega) hchk.1 h1l h1u h2l h2u hm
          · exact ih hli hiu hu1 (by omega) hju hu2 hchk.2 h1l h1u h2l h2u hm
        · simp only [hdir, Bool.and_eq_true, nat_div_eq, nat_add_eq] at hchk
          set mid := (l1 + u1) / 2
          by_cases him : i < mid
          · exact ih hli him (by omega) hlj hju hu2 hchk.1 h1l h1u h2l h2u hm
          · exact ih (by omega) hiu hu1 hlj hju hu2 hchk.2 h1l h1u h2l h2u hm
      · have hm0 := cellChkM0_sound hbox m hm
        simp only [nat_add_eq] at hm0
        have h1lb : (g2 l1 : ℝ) / 1000000 ≤ r1 := le_trans (g2_div_le hli (by omega)) h1l
        have h1ub : r1 ≤ (g2 u1 : ℝ) / 1000000 := le_trans h1u (g2_div_le (by omega) hu1)
        have h2lb : (g2 l2 : ℝ) / 1000000 ≤ r2 := le_trans (g2_div_le hlj (by omega)) h2l
        have h2ub : r2 ≤ (g2 u2 : ℝ) / 1000000 := le_trans h2u (g2_div_le (by omega) hu2)
        have hphi_ge : (phiM0 m (boxAng2 l1 u1 l2 u2) (h2 l1 + h2 l2) : ℝ) * uRad ≤ phiExact m r1 r2 := by
          cases m with
          | zero => exact boxAng2_sound (by omega) hu1 (by omega) hu2 h1lb h1ub h2lb h2ub
          | succ m1 =>
            simp only [phiM0, phiExact, Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
            apply max_le_max (boxAng2_sound (by omega) hu1 (by omega) hu2 h1lb h1ub h2lb h2ub)
            have hh1 := h2_sound (by omega : l1 ≤ 35) h1lb (le_trans h1ub (g2_le_2386 hu1))
            have hh2 := h2_sound (by omega : l2 ≤ 35) h2lb (le_trans h2ub (g2_le_2386 hu2))
            push_cast; rw [add_mul, add_mul, mul_assoc, ← aOOR]; linarith
        have hR : ((ln + yn * m : Nat) : ℝ) * uRad ≤
            ((w : ℝ) * (phiM0 m (boxAng2 l1 u1 l2 u2) (h2 l1 + h2 l2) : ℝ) + ((shY * m + sh : Nat) : ℝ)) * uRad :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show ln + yn * m ≤ w * phiM0 m (boxAng2 l1 u1 l2 u2) (h2 l1 + h2 l2) + (shY * m + sh) by omega))
            uRad_pos.le
        rw [add_mul, mul_assoc] at hR
        have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
        nlinarith
    · simp only [hsm] at hchk
      exact cellChkAt_sound (by omega) (by omega) (chkRange_true (chkRange_true hchk i hli hiu) j hlj hju)
        h1l h1u h2l h2u hm
lemma chkBoxIB_sound {l1 u1 l2 u2 bound i j : Nat}
    (hli : l1 ≤ i) (hiu : i < u1) (hu1 : u1 ≤ 35)
    (hlj : l2 ≤ j) (hju : j < u2) (hu2 : u2 ≤ 35)
    (hchk : chkBoxIB l1 u1 l2 u2 bound = true) {r1 r2 : ℝ}
    (h1l : (g2 i : ℝ) / 1000000 ≤ r1) (h1u : r1 ≤ (g2 (i + 1) : ℝ) / 1000000)
    (h2l : (g2 j : ℝ) / 1000000 ≤ r2) (h2u : r2 ≤ (g2 (j + 1) : ℝ) / 1000000) :
    (bound : ℝ) * uRad ≤ 2 * ang r1 r2 + bFun r1 + bFun r2 := by
  have hib := ib2_sound (by omega : i < 35) (by omega : j < 35) h1l h1u h2l h2u
  unfold chkBoxIB at hchk; dsimp only [] at hchk
  cases hsm : leN (Nat.mul (Nat.sub u1 l1) (Nat.sub u2 l2)) 6
  · simp only [hsm] at hchk
    cases hfast : leN bound (Nat.add (Nat.add (Nat.mul 2 (boxAng2 l1 u1 l2 u2)) (b2 l1)) (b2 l2))
    · simp only [hfast] at hchk
      have hle := (leN_true_iff _ _).mp (chkRange_true (chkRange_true hchk i hli hiu) j hlj hju)
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le) hib
    · have hle : bound ≤ 2 * boxAng2 l1 u1 l2 u2 + b2 l1 + b2 l2 := by
        have := (leN_true_iff _ _).mp hfast; simp at this; exact this
      have h1lb : (g2 l1 : ℝ) / 1000000 ≤ r1 := le_trans (g2_div_le hli (by omega)) h1l
      have h1ub : r1 ≤ (g2 u1 : ℝ) / 1000000 := le_trans h1u (g2_div_le (by omega) hu1)
      have h2lb : (g2 l2 : ℝ) / 1000000 ≤ r2 := le_trans (g2_div_le hlj (by omega)) h2l
      have h2ub : r2 ≤ (g2 u2 : ℝ) / 1000000 := le_trans h2u (g2_div_le (by omega) hu2)
      have hang := boxAng2_sound (by omega) hu1 (by omega) hu2 h1lb h1ub h2lb h2ub
      have hb1 := b2_sound (by omega : l1 ≤ 35) h1lb (le_trans h1ub (g2_le_2386 hu1))
      have hb2 := b2_sound (by omega : l2 ≤ 35) h2lb (le_trans h2ub (g2_le_2386 hu2))
      have hR : (bound : ℝ) * uRad ≤ (2 * (boxAng2 l1 u1 l2 u2 : ℝ) + (b2 l1 : ℝ) + (b2 l2 : ℝ)) * uRad :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le
      linarith
  · simp only [hsm] at hchk
    have hle := (leN_true_iff _ _).mp (chkRange_true (chkRange_true hchk i hli hiu) j hlj hju)
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) uRad_pos.le) hib
def ValidPacking15 (ρ : ℝ) (p : Fin 15 → ℝ²) : Prop :=
  0 < ρ ∧ ρ < rho15 ∧ (∀ i, ‖p i‖ ≤ ρ) ∧ (∀ i j, i ≠ j → 2 ≤ ‖p i - p j‖)
noncomputable def innerSet (p : Fin 15 → ℝ²) : Finset (Fin 15) :=
  Finset.univ.filter (fun i => ‖p i‖ < 2386 / 1000)
noncomputable def outerSet (p : Fin 15 → ℝ²) : Finset (Fin 15) :=
  Finset.univ.filter (fun i => 2386 / 1000 ≤ ‖p i‖)
lemma inner_disjoint_outer (p : Fin 15 → ℝ²) : Disjoint (innerSet p) (outerSet p) := by
  rw [Finset.disjoint_left]; intro i hi ho
  simp only [innerSet, outerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ho; linarith
lemma inner_union_outer (p : Fin 15 → ℝ²) : innerSet p ∪ outerSet p = Finset.univ := by
  ext i; simp only [Finset.mem_union, innerSet, outerSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_or_ge _ _
lemma card_inner_add_outer (p : Fin 15 → ℝ²) : (innerSet p).card + (outerSet p).card = 15 := by
  rw [← Finset.card_union_of_disjoint (inner_disjoint_outer p), inner_union_outer,
    Finset.card_univ, Fintype.card_fin]
lemma norm_add_ge_two {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    {i j : Fin 15} (hij : i ≠ j) : 2 ≤ ‖p i‖ + ‖p j‖ := by
  linarith [hp.2.2.2 i j hij, norm_sub_le (p i) (p j)]
lemma at_most_one_lt_one {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    {i j : Fin 15} (hi : ‖p i‖ < 1) (hj : ‖p j‖ < 1) : i = j := by
  by_contra hne; linarith [norm_add_ge_two hp hne]
lemma ang_inner_ge_49557 {r1 r2 : ℝ} (h1l : 1 ≤ r1) (h1u : r1 ≤ 2386 / 1000)
    (h2l : 1 ≤ r2) (h2u : r2 ≤ 2386 / 1000) :
    (49557 : ℝ) * uRad ≤ ang r1 r2 :=
  ang_ge_of_chkCell (by linarith) (by linarith) (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) t_chkK9
lemma ang_le_pi_div_five_of_le {r ρ0 : ℝ} (hr0 : 0 < r) (hru : r ≤ 2386 / 1000)
    (hρl : (3521356 / 1000000 : ℝ) ≤ ρ0) :
    ang r ρ0 ≤ Real.pi / 5 := by
  have hρ0 : 0 < ρ0 := by linarith
  have h1 : ang r ρ0 ≤ ang (2386 / 1000) ρ0 :=
    ang_mono_left_hi hr0 (by norm_num) hρ0 hru (by nlinarith)
  have hcos5 : Real.cos (Real.pi / 5) < gCos (2386 / 1000) ρ0 := by
    rw [Real.cos_pi_div_five, gCos, lt_div_iff₀ (by positivity)]
    have ⟨_, hs2⟩ := s5_bounds; rw [s5] at hs2; nlinarith
  have h2 : ang (2386 / 1000) ρ0 ≤ Real.pi / 5 := by
    unfold ang
    have hle : Real.cos (Real.pi / 5) ≤ max (-1) (min 1 (gCos (2386 / 1000) ρ0)) :=
      le_trans (le_min (Real.cos_le_one _) hcos5.le) (le_max_right _ _)
    calc Real.arccos (max (-1) (min 1 (gCos (2386 / 1000) ρ0)))
        ≤ Real.arccos (Real.cos (Real.pi / 5)) := Real.arccos_le_arccos hle
      _ = Real.pi / 5 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  exact le_trans h1 h2
lemma subcycle_B_general {ρ ρ0 a0 : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hρ_le : ρ ≤ ρ0) (hρ0_lo : (3521356 / 1000000 : ℝ) ≤ ρ0)
    (ha0_lo : aOOR ≤ a0)
    (ha0_outer : ∀ r1 r2, 2386 / 1000 ≤ r1 → r1 ≤ ρ → 2386 / 1000 ≤ r2 → r2 ≤ ρ → a0 ≤ ang r1 r2) :
    let h0 : ℝ → ℝ := fun r => if r ≤ 152 / 100 then 0 else ang r ρ0
    ((outerSet p).card : ℝ) * a0 + ∑ i ∈ innerSet p, max 0 (2 * h0 ‖p i‖ - a0) ≤ 2 * Real.pi := by
  intro h0
  have ha0_pos : 0 < a0 := lt_of_lt_of_le (by rw [aOOR, A_OO]; positivity [uRad_pos]) ha0_lo
  have hh0_le_pi5 : ∀ r ≤ 2386 / 1000, h0 r ≤ Real.pi / 5 := by
    intro r hr; dsimp only [h0]; split_ifs with hle
    · positivity [Real.pi_pos]
    · push Not at hle; exact ang_le_pi_div_five_of_le (by linarith) hr hρ0_lo
  set T := (innerSet p).filter (fun i => a0 < 2 * h0 ‖p i‖)
  set S := outerSet p ∪ T
  have hdisj : Disjoint (outerSet p) T :=
    Disjoint.mono_right (Finset.filter_subset _ _) (inner_disjoint_outer p).symm
  have hsum_T : ∑ i ∈ innerSet p, max 0 (2 * h0 ‖p i‖ - a0) = ∑ i ∈ T, (2 * h0 ‖p i‖ - a0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (innerSet p) (fun i => a0 < 2 * h0 ‖p i‖)]
    have hzero : ∑ i ∈ (innerSet p).filter (fun i => ¬ a0 < 2 * h0 ‖p i‖), max 0 (2 * h0 ‖p i‖ - a0) = 0 :=
      Finset.sum_eq_zero fun i hi => max_eq_left (by simp only [Finset.mem_filter] at hi; linarith)
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun i hi => max_eq_right (by simp only [T, Finset.mem_filter] at hi; linarith)
  rw [hsum_T]
  by_cases hS2 : S.card < 2
  · have hcard_sum : (outerSet p).card + T.card < 2 := by rwa [← Finset.card_union_of_disjoint hdisj]
    by_cases hO0 : (outerSet p).card = 0
    · rw [hO0]; simp only [Nat.cast_zero, zero_mul, zero_add]
      have hTle : ∑ i ∈ T, (2 * h0 ‖p i‖ - a0) ≤ ∑ _i ∈ T, (2 * Real.pi) :=
        Finset.sum_le_sum fun i hi => by
          have hri : ‖p i‖ < 2386 / 1000 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          linarith [hh0_le_pi5 ‖p i‖ hri.le, ha0_pos, Real.pi_pos]
      have hT1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast (show T.card ≤ 1 by omega)
      calc ∑ i ∈ T, (2 * h0 ‖p i‖ - a0) ≤ (T.card : ℝ) * (2 * Real.pi) := by simpa using hTle
        _ ≤ 1 * (2 * Real.pi) := by nlinarith [Real.pi_pos]
        _ = 2 * Real.pi := by ring
    · have hO1 : (outerSet p).card = 1 := by omega
      have hT0 : T.card = 0 := by omega
      rw [hO1, Finset.card_eq_zero.mp hT0, Finset.sum_empty, add_zero, Nat.cast_one, one_mul]
      obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < (outerSet p).card)
      have hro : 2386 / 1000 ≤ ‖p o‖ := (Finset.mem_filter.mp ho).2
      exact le_trans (ha0_outer ‖p o‖ ‖p o‖ hro (hp.2.2.1 o) hro (hp.2.2.1 o))
        (le_trans (ang_le_pi _ _) (by linarith [Real.pi_pos]))
  · push Not at hS2
    set L := sortedList p S
    have hLlen : L.length = S.card := sortedList_length p S
    have hL2 : 2 ≤ L.length := by omega
    have hT_r : ∀ u ∈ T, 152 / 100 < ‖p u‖ ∧ ‖p u‖ < 2386 / 1000 := by
      intro u hu
      simp only [T, innerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨?_, hu.1⟩
      by_contra hle; push Not at hle
      have : h0 ‖p u‖ = 0 := by simp [h0, hle]
      linarith
    have hnz : ∀ u ∈ L, p u ≠ 0 := by
      intro u hu
      rcases Finset.mem_union.mp ((sortedList_mem p S).mp hu) with ho | ht
      · exact norm_pos_iff.mp (by linarith [(Finset.mem_filter.mp ho).2])
      · exact norm_pos_iff.mp (by linarith [(hT_r u ht).1])
    let pot : Fin 15 → ℝ := fun u => if u ∈ outerSet p then a0 / 2 else h0 ‖p u‖ - a0 / 2
    have hpot_edge : ∀ u ∈ S, ∀ v ∈ S, pot u + pot v ≤ ang ‖p u‖ ‖p v‖ := by
      intro u hu v hv
      rcases Finset.mem_union.mp hu with huO | huT <;> rcases Finset.mem_union.mp hv with hvO | hvT
      · simp only [pot, if_pos huO, if_pos hvO]
        linarith [ha0_outer ‖p u‖ ‖p v‖ (Finset.mem_filter.mp huO).2 (hp.2.2.1 u)
          (Finset.mem_filter.mp hvO).2 (hp.2.2.1 v)]
      · have hvNO : v ∉ outerSet p := Finset.disjoint_right.mp hdisj hvT
        simp only [pot, if_pos huO, if_neg hvNO]
        have ⟨hv1, hv2⟩ := hT_r v hvT
        have hh_eq : h0 ‖p v‖ = ang ‖p v‖ ρ0 := by simp [h0, not_le.mpr hv1]
        have hanti := ang_anti_right (by linarith) (by linarith [(Finset.mem_filter.mp huO).2])
          (by linarith) (le_trans (hp.2.2.1 u) hρ_le) (le_trans hv2.le (Finset.mem_filter.mp huO).2)
        rw [hh_eq, ang_symm ‖p u‖ ‖p v‖]; linarith
      · have huNO : u ∉ outerSet p := Finset.disjoint_right.mp hdisj huT
        simp only [pot, if_neg huNO, if_pos hvO]
        have ⟨hu1, hu2⟩ := hT_r u huT
        have hh_eq : h0 ‖p u‖ = ang ‖p u‖ ρ0 := by simp [h0, not_le.mpr hu1]
        have hanti := ang_anti_right (by linarith) (by linarith [(Finset.mem_filter.mp hvO).2])
          (by linarith) (le_trans (hp.2.2.1 v) hρ_le) (le_trans hu2.le (Finset.mem_filter.mp hvO).2)
        rw [hh_eq]; linarith
      · have huNO : u ∉ outerSet p := Finset.disjoint_right.mp hdisj huT
        have hvNO : v ∉ outerSet p := Finset.disjoint_right.mp hdisj hvT
        simp only [pot, if_neg huNO, if_neg hvNO]
        have ⟨hu1, hu2⟩ := hT_r u huT
        have ⟨hv1, hv2⟩ := hT_r v hvT
        have hang := ang_inner_ge_49557 (by linarith) hu2.le (by linarith) hv2.le
        have h1 := hh0_le_pi5 ‖p u‖ hu2.le
        have h2 := hh0_le_pi5 ‖p v‖ hv2.le
        have hpi5 : 2 * (Real.pi / 5) - aOOR ≤ (49557 : ℝ) * uRad := by
          rw [aOOR, A_OO, uRad]; nlinarith [Real.pi_pos]
        linarith
    have hsub := subcycle_le_two_pi p L (sortedList_pairwise p S) (sortedList_nodup p S) hL2 hnz hp.2.2.2
    have hsum_pot : ∑ i : Fin L.length, (pot (L[i.1]) + pot (cycNext L i)) ≤ 2 * Real.pi :=
      le_trans (Finset.sum_le_sum fun i _ =>
        hpot_edge _ ((sortedList_mem p S).mp (List.getElem_mem _))
          _ ((sortedList_mem p S).mp (List.getElem_mem _))) hsub
    have hlist_sum : ∑ i : Fin L.length, pot (L[i.1]) = ∑ u ∈ S, pot u := by
      rw [list_sum_fin, List.Perm.sum_eq ((sortedList_perm p S).map pot), finset_sum_map_toList]
    have hS_sum : 2 * ∑ u ∈ S, pot u = ((outerSet p).card : ℝ) * a0 + ∑ u ∈ T, (2 * h0 ‖p u‖ - a0) := by
      rw [Finset.sum_union hdisj, mul_add]
      have hO_eq : 2 * ∑ u ∈ outerSet p, pot u = ((outerSet p).card : ℝ) * a0 := by
        have : ∑ u ∈ outerSet p, pot u = ∑ _u ∈ outerSet p, (a0 / 2) :=
          Finset.sum_congr rfl fun u hu => by simp [pot, hu]
        rw [this, Finset.sum_const, nsmul_eq_mul]; ring
      have hT_eq : 2 * ∑ u ∈ T, pot u = ∑ u ∈ T, (2 * h0 ‖p u‖ - a0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu => by
          have huNO : u ∉ outerSet p := Finset.disjoint_right.mp hdisj hu
          simp only [pot, if_neg huNO]; ring
      rw [hO_eq, hT_eq]
    rw [Finset.sum_add_distrib, sum_cycNext L (by omega), hlist_sum] at hsum_pot
    linarith
theorem subcycle_B_le_two_pi {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p) :
    ((outerSet p).card : ℝ) * aOOR + ∑ i ∈ innerSet p, bFun ‖p i‖ ≤ 2 * Real.pi :=
  subcycle_B_general hp (le_trans hp.2.1.le rho15_lt_rhoHiR.le)
    (by rw [rhoHiR, RHO_HI]; norm_num) le_rfl
    (fun r1 r2 h1l h1u h2l h2u => aOOR_le_outer h1l (le_trans h1u (le_trans hp.2.1.le rho15_lt_rhoHiR.le))
      h2l (le_trans h2u (le_trans hp.2.1.le rho15_lt_rhoHiR.le)))
theorem subcycle_B_rho15_le_two_pi {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p) :
    let hR : ℝ → ℝ := fun r => if r ≤ 152 / 100 then 0 else ang r rho15
    ((outerSet p).card : ℝ) * ang rho15 rho15 +
      ∑ i ∈ innerSet p, max 0 (2 * hR ‖p i‖ - ang rho15 rho15) ≤ 2 * Real.pi := by
  have ⟨hρl, _⟩ := rho15_bounds
  exact subcycle_B_general hp hp.2.1.le (by linarith) aOOR_le_aOOR15
    (fun r1 r2 h1l h1u h2l h2u => ang_outer_ge_aOO_exact h1l (le_trans h1u hp.2.1.le)
      h2l (le_trans h2u hp.2.1.le))
noncomputable def shiftAngle (base α : ℝ) : ℝ :=
  if base ≤ α then α - base else α + 2 * Real.pi - base
lemma shiftAngle_cos (base α : ℝ) : Real.cos (shiftAngle base α) = Real.cos (α - base) := by
  unfold shiftAngle; split_ifs
  · rfl
  · rw [show α + 2 * Real.pi - base = (α - base) + 2 * Real.pi by ring, Real.cos_add_two_pi]
lemma shiftAngle_sub_cos (base α β : ℝ) :
    Real.cos (shiftAngle base β - shiftAngle base α) = Real.cos (β - α) := by
  unfold shiftAngle; split_ifs
  · congr 1; ring
  · rw [show β - base - (α + 2 * Real.pi - base) = (β - α) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  · rw [show β + 2 * Real.pi - base - (α - base) = (β - α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · congr 1; ring
def mod5 (n : Nat) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by omega)⟩
def cycPath5 : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => (a % 5) :: cycPath5 ((a + 1) % 5) k
lemma chkArcSteps_eq_cycPath5 (js : List Nat) (a b : Nat)
    (ha : a < 5) (hb : b < 5) (hab : a ≠ b) (hlen : js.length ≤ 4) (h : chkArcSteps a js b = true) :
    js = cycPath5 a ((b + 5 - a) % 5) := by
  rcases js with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩
  · simp [chkArcSteps] at h
  · simp only [chkArcSteps, Bool.and_eq_true, eqN_true_iff, nat_mod_eq] at h
    rcases h with ⟨rfl, h1⟩
    have hl : (b + 5 - x) % 5 = 1 := by omega
    rw [hl]; simp [cycPath5, Nat.mod_eq_of_lt ha]
  · simp only [chkArcSteps, Bool.and_eq_true, eqN_true_iff, nat_mod_eq] at h
    rcases h with ⟨rfl, rfl, h2⟩
    have hl : (b + 5 - x) % 5 = 2 := by omega
    rw [hl]; simp [cycPath5, Nat.mod_eq_of_lt ha]
  · simp only [chkArcSteps, Bool.and_eq_true, eqN_true_iff, nat_mod_eq] at h
    rcases h with ⟨rfl, rfl, rfl, h3⟩
    have hl : (b + 5 - x) % 5 = 3 := by omega
    rw [hl]; simp [cycPath5, Nat.mod_eq_of_lt ha]
  · simp only [chkArcSteps, Bool.and_eq_true, eqN_true_iff, nat_mod_eq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, h4⟩
    have hl : (b + 5 - x) % 5 = 4 := by omega
    rw [hl]; simp [cycPath5, Nat.mod_eq_of_lt ha]
  · simp at hlen; omega
lemma sum_cycPath5_span {gap : Fin 5 → ℝ} {θ : Fin 5 → ℝ}
    (hθs : ∀ i j : Fin 5, i.1 < j.1 → θ i < θ j)
    (hgap : ∀ j : Fin 5, gap j = if j.1 < 4 then θ (j + 1) - θ j else θ 0 + 2 * Real.pi - θ 4)
    {a b : Nat} (ha : a < 5) (hb : b < 5) (hab : a ≠ b) :
    ((cycPath5 a ((b + 5 - a) % 5)).map (fun j => gap (mod5 j))).sum
      = shiftAngle (θ ⟨a, ha⟩) (θ ⟨b, hb⟩) := by
  have hstep : ∀ k : Nat, ∀ c (hc : c < 5), k ≤ 4 →
      ((cycPath5 c k).map (fun j => gap (mod5 j))).sum =
        if hck : c + k < 5 then θ ⟨c + k, hck⟩ - θ ⟨c, hc⟩
        else θ ⟨(c + k) % 5, Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi - θ ⟨c, hc⟩ := by
    intro k
    induction k with
    | zero => intro c hc _; simp [cycPath5, hc]
    | succ k' ih =>
      intro c hc hk
      simp only [cycPath5, List.map_cons, List.sum_cons]
      rw [ih ((c + 1) % 5) (Nat.mod_lt _ (by omega)) (by omega)]
      have hmod : mod5 (c % 5) = ⟨c, hc⟩ := by ext; simp [mod5, Nat.mod_eq_of_lt hc]
      rw [hmod, hgap ⟨c, hc⟩]
      by_cases hc4 : c < 4
      · have hc1 : (c + 1) % 5 = c + 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨c, hc⟩ : Fin 5) + 1 = ⟨c + 1, by omega⟩ := by ext; simp [Fin.val_add, hc1]
        rw [if_pos hc4, hfin]; simp only [hc1]
        by_cases hck : c + (k' + 1) < 5
        · rw [dif_pos (by omega), dif_pos hck]
          have heq : (⟨c + 1 + k', by omega⟩ : Fin 5) = ⟨c + (k' + 1), hck⟩ := by ext; simp; omega
          rw [heq]; ring
        · rw [dif_neg (by omega), dif_neg hck]
          have heq : (⟨(c + 1 + k') % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
              ⟨(c + (k' + 1)) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp; congr 1; omega
          rw [heq]; ring
      · have hc_eq : c = 4 := by omega
        subst hc_eq
        simp only [show ¬ (4 < 4) by omega, ↓reduceIte, show (4 + 1) % 5 = 0 by omega, Nat.zero_add]
        rw [dif_pos (by omega : k' < 5), dif_neg (by omega : ¬ 4 + (k' + 1) < 5)]
        have heq : (⟨k', by omega⟩ : Fin 5) = ⟨(4 + (k' + 1)) % 5, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp; omega
        have h4 : (⟨4, hc⟩ : Fin 5) = 4 := rfl
        have h0 : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
        rw [heq, h4, h0]; ring
  rw [hstep ((b + 5 - a) % 5) a ha (by omega)]
  by_cases hlt : a < b
  · have hsum : a + (b + 5 - a) % 5 = b := by omega
    rw [dif_pos (by omega)]
    have heq : (⟨a + (b + 5 - a) % 5, by omega⟩ : Fin 5) = ⟨b, hb⟩ := by ext; simp [hsum]
    rw [heq]; unfold shiftAngle; rw [if_pos (hθs ⟨a, ha⟩ ⟨b, hb⟩ hlt).le]
  · have hgt : b < a := by omega
    have hsum : (a + (b + 5 - a) % 5) % 5 = b := by omega
    rw [dif_neg (by omega)]
    have heq : (⟨(a + (b + 5 - a) % 5) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨b, hb⟩ := by
      ext; simp [hsum]
    rw [heq]; unfold shiftAngle; rw [if_neg (not_le.mpr (hθs ⟨b, hb⟩ ⟨a, ha⟩ hgt))]
lemma polarAngle_ne_of_close_norm {u v : ℝ²} (hu1 : (95 / 100 : ℝ) ≤ ‖u‖) (hu2 : ‖u‖ < 2225 / 1000)
    (hv1 : (95 / 100 : ℝ) ≤ ‖v‖) (hv2 : ‖v‖ < 2225 / 1000) (hsep : 2 ≤ ‖u - v‖) :
    polarAngle u ≠ polarAngle v := by
  intro heq
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcos : u 0 * v 0 + u 1 * v 1 = ‖u‖ * ‖v‖ := by
    have h1 := cos_polarAngle u hu0; have h2 := sin_polarAngle u hu0
    have h3 := cos_polarAngle v hv0; have h4 := sin_polarAngle v hv0
    have hcs := Real.sin_sq_add_cos_sq (polarAngle u)
    rw [← heq] at h3 h4
    have hu_pos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
    have hv_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
    have h1' : u 0 = ‖u‖ * Real.cos (polarAngle u) := by field_simp [hu_pos.ne'] at h1; linarith
    have h2' : u 1 = ‖u‖ * Real.sin (polarAngle u) := by field_simp [hu_pos.ne'] at h2; linarith
    have h3' : v 0 = ‖v‖ * Real.cos (polarAngle u) := by field_simp [hv_pos.ne'] at h3; linarith
    have h4' : v 1 = ‖v‖ * Real.sin (polarAngle u) := by field_simp [hv_pos.ne'] at h4; linarith
    rw [h1', h2', h3', h4']
    calc ‖u‖ * Real.cos (polarAngle u) * (‖v‖ * Real.cos (polarAngle u))
        + ‖u‖ * Real.sin (polarAngle u) * (‖v‖ * Real.sin (polarAngle u))
        = ‖u‖ * ‖v‖ * (Real.sin (polarAngle u) ^ 2 + Real.cos (polarAngle u) ^ 2) := by ring
      _ = ‖u‖ * ‖v‖ := by rw [hcs, mul_one]
  have hdiff : ‖u - v‖ ^ 2 = (‖u‖ - ‖v‖) ^ 2 := by
    have h1 := norm_sq_r2 (u - v); have h2 := norm_sq_r2 u; have h3 := norm_sq_r2 v
    have hs0 : (u - v) 0 = u 0 - v 0 := rfl; have hs1 : (u - v) 1 = u 1 - v 1 := rfl
    rw [hs0, hs1] at h1; nlinarith
  nlinarith
lemma cycPath5_mem_iff {a b j : Nat} (ha : a < 5) (hb : b < 5) (hab : a ≠ b) (hj : j < 5) :
    j ∈ cycPath5 a ((b + 5 - a) % 5) ↔ (if a < b then a ≤ j ∧ j < b else a ≤ j ∨ j < b) := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
    simp [cycPath5] at hab ⊢
lemma cycPath5_nodup {a b : Nat} (ha : a < 5) (hb : b < 5) (hab : a ≠ b) :
    (cycPath5 a ((b + 5 - a) % 5)).Nodup := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    simp [cycPath5] at hab ⊢
lemma cycPath5_lt5 : ∀ (k c : Nat), c < 5 → ∀ y ∈ cycPath5 c k, y < 5 := by
  intro k; induction k with
  | zero => intro _ _ y hy; simp [cycPath5] at hy
  | succ k' ih =>
    intro c hc y hy; simp [cycPath5] at hy
    rcases hy with rfl | hy'
    · exact Nat.mod_lt _ (by omega)
    · exact ih _ (Nat.mod_lt _ (by omega)) y hy'
structure Sector5 (ρ : ℝ) (p : Fin 15 → ℝ²) where
  q : Fin 5 → Fin 15
  hq_in : ∀ j, q j ∈ innerSet p
  hq_inj : Function.Injective q
  gap : Fin 5 → ℝ
  ms : Fin 5 → Nat
  hgap_nn : ∀ j, 0 ≤ gap j
  hgap_sum : ∑ j : Fin 5, gap j = 2 * Real.pi
  hms_sum : ∑ j : Fin 5, ms j = 10
  harc_phi : ∀ (a b : Nat) (ha : a < 5) (hb : b < 5) (_hab : a ≠ b),
    let js := cycPath5 a ((b + 5 - a) % 5)
    phiExact ((js.map (fun j => ms (mod5 j))).sum) ‖p (q ⟨a, ha⟩)‖ ‖p (q ⟨b, hb⟩)‖
      ≤ (js.map (fun j => gap (mod5 j))).sum
  hedge_rho15 : ∀ j : Fin 5,
    ang ‖p (q j)‖ ‖p (q (j + 1))‖ ≤ gap j ∧
    (1 ≤ ms j → 1645 / 1000 ≤ ‖p (q j)‖ → 1645 / 1000 ≤ ‖p (q (j + 1))‖ →
      ang ‖p (q j)‖ rho15 + ang ‖p (q (j + 1))‖ rho15 + ((ms j - 1 : Nat) : ℝ) * ang rho15 rho15 < gap j)
lemma ang_strict_anti_outer {x y : ℝ} (hx1 : (1645 / 1000 : ℝ) ≤ x) (hx2 : x < 2225 / 1000)
    (hy1 : (2386 / 1000 : ℝ) ≤ y) (hy2 : y < rho15) : ang x rho15 < ang x y := by
  have ⟨_, hρu⟩ := rho15_bounds; have hρ0 := rho15_pos
  apply ang_strict_anti_right (by linarith) (by linarith) hρ0 hy2 (by linarith)
  · rw [gCos, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [gCos, div_lt_iff₀ (by positivity)]; nlinarith
lemma sector_arc_core {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hlo : ∀ i ∈ innerSet p, (95 / 100 : ℝ) ≤ ‖p i‖)
    {q : Fin 5 → Fin 15} (hq_in : ∀ j, q j ∈ innerSet p) (hq_inj : Function.Injective q)
    (hθ0 : ∀ j : Fin 5, 0 ≤ polarAngle (p (q j)) ∧ polarAngle (p (q j)) < 2 * Real.pi)
    (hθs : ∀ i j : Fin 5, i.1 < j.1 → polarAngle (p (q i)) < polarAngle (p (q j)))
    (hθm : ∀ i j : Fin 5, i.1 ≤ j.1 → polarAngle (p (q i)) ≤ polarAngle (p (q j)))
    {secO : Fin 5 → Finset (Fin 15)}
    (hsec_def : ∀ j : Fin 5, secO j = (outerSet p).filter (fun o =>
      if j.1 < 4 then polarAngle (p (q j)) ≤ polarAngle (p o) ∧ polarAngle (p o) < polarAngle (p (q (j + 1)))
      else polarAngle (p (q 4)) ≤ polarAngle (p o) ∨ polarAngle (p o) < polarAngle (p (q 0))))
    (hsec_disj : Pairwise (fun i j : Fin 5 => Disjoint (secO i) (secO j)))
    (a b : Nat) (ha : a < 5) (hb : b < 5) (hab : a ≠ b) :
    let θ : Fin 5 → ℝ := fun j => polarAngle (p (q j))
    let gap : Fin 5 → ℝ := fun j => if j.1 < 4 then θ (j + 1) - θ j else θ 0 + 2 * Real.pi - θ 4
    let ms : Fin 5 → Nat := fun j => (secO j).card
    let js := cycPath5 a ((b + 5 - a) % 5)
    let span := (js.map (fun j => gap (mod5 j))).sum
    let m := (js.map (fun j => ms (mod5 j))).sum
    ang ‖p (q ⟨a, ha⟩)‖ ‖p (q ⟨b, hb⟩)‖ ≤ span ∧
    (∀ (_hm1 : 1 ≤ m),
      ∃ (LO : List (Fin 15)) (hLO : LO.length = m), (∀ o ∈ LO, o ∈ outerSet p) ∧ LO.Nodup ∧
      ang ‖p (q ⟨a, ha⟩)‖ ‖p (LO[0]'(by omega))‖ +
      (∑ r : Fin (LO.length - 1), ang ‖p (LO[r.1]'(by omega))‖ ‖p (LO[r.1 + 1]'(by omega))‖) +
      ang ‖p (LO[LO.length - 1]'(by omega))‖ ‖p (q ⟨b, hb⟩)‖ ≤ span) := by
  dsimp only []
  let θ : Fin 5 → ℝ := fun j => polarAngle (p (q j))
  let gap : Fin 5 → ℝ := fun j => if j.1 < 4 then θ (j + 1) - θ j else θ 0 + 2 * Real.pi - θ 4
  let ms : Fin 5 → Nat := fun j => (secO j).card
  set js := cycPath5 a ((b + 5 - a) % 5)
  set span := (js.map (fun j => gap (mod5 j))).sum
  have hspan_eq : span = shiftAngle (θ ⟨a, ha⟩) (θ ⟨b, hb⟩) :=
    sum_cycPath5_span hθs (fun _ => rfl) ha hb hab
  have hspan_nn : 0 ≤ span := by
    rw [hspan_eq]; unfold shiftAngle; split_ifs with hle
    · linarith
    · linarith [(hθ0 ⟨b, hb⟩).1, (hθ0 ⟨a, ha⟩).2]
  have hqa_nz : p (q ⟨a, ha⟩) ≠ 0 := norm_pos_iff.mp (by linarith [hlo _ (hq_in ⟨a, ha⟩)])
  have hqb_nz : p (q ⟨b, hb⟩) ≠ 0 := norm_pos_iff.mp (by linarith [hlo _ (hq_in ⟨b, hb⟩)])
  have hne_ab : q ⟨a, ha⟩ ≠ q ⟨b, hb⟩ := fun h => hab (congrArg Fin.val (hq_inj h))
  have hang_le : ang ‖p (q ⟨a, ha⟩)‖ ‖p (q ⟨b, hb⟩)‖ ≤ span := by
    apply ang_le_gap hqa_nz hqb_nz (hp.2.2.2 _ _ hne_ab) hspan_nn
    rw [hspan_eq, shiftAngle_cos]
  refine ⟨hang_le, fun hm1 => ?_⟩
  set Jfin : Finset (Fin 5) := Finset.univ.filter (fun j => j.1 ∈ js)
  set Oarc : Finset (Fin 15) := Jfin.biUnion secO
  have hJsum : ∑ j ∈ Jfin, ms j = (js.map (fun j => ms (mod5 j))).sum := by
    have hnd := cycPath5_nodup ha hb hab
    have hperm : (js.map mod5).Perm Jfin.toList := by
      rw [List.perm_ext_iff_of_nodup]
      · intro x; simp only [List.mem_map, Finset.mem_toList, Jfin, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨n, hn, rfl⟩
          have hn5 := cycPath5_lt5 _ a ha n hn
          simpa [mod5, Nat.mod_eq_of_lt hn5] using hn
        · intro hx; exact ⟨x.1, hx, by ext; simp [mod5, Nat.mod_eq_of_lt x.2]⟩
      · exact hnd.map_on (fun x hx y hy hxy => by
          have hx5 := cycPath5_lt5 _ a ha x hx; have hy5 := cycPath5_lt5 _ a ha y hy
          have hv := congrArg Fin.val hxy
          simp [mod5, Nat.mod_eq_of_lt hx5, Nat.mod_eq_of_lt hy5] at hv; exact hv)
      · exact Jfin.nodup_toList
    calc ∑ j ∈ Jfin, ms j = (Jfin.toList.map ms).sum := (finset_sum_map_toList Jfin ms).symm
      _ = ((js.map mod5).map ms).sum := (hperm.map ms).sum_eq.symm
      _ = (js.map (fun j => ms (mod5 j))).sum := by rw [List.map_map]; rfl
  have hOcard : Oarc.card = (js.map (fun j => ms (mod5 j))).sum := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hsec_disj hij), ← hJsum]
  set sFun : Fin 15 → ℝ := fun o => shiftAngle (θ ⟨a, ha⟩) (polarAngle (p o))
  have hs_bounds : ∀ o ∈ Oarc, 0 ≤ sFun o ∧ sFun o ≤ span := by
    intro o ho
    rcases Finset.mem_biUnion.mp ho with ⟨j, hj, hoj⟩
    simp only [Jfin, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjmem := (cycPath5_mem_iff ha hb hab j.2).mp hj
    rw [hsec_def j, Finset.mem_filter] at hoj
    set α := polarAngle (p o)
    have hα0 : 0 ≤ α := polarAngle_nonneg (p o)
    have hα2 : α < 2 * Real.pi := polarAngle_lt_two_pi (p o)
    rw [hspan_eq]; dsimp only [sFun]; unfold shiftAngle
    by_cases hab_lt : a < b
    · rw [if_pos hab_lt] at hjmem
      have hj4 : j.1 < 4 := by omega
      rw [if_pos hj4] at hoj
      have hsucc : (j + 1).1 = j.1 + 1 := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (show j.1 + 1 < 5 by omega)]
      have h1 : θ ⟨a, ha⟩ ≤ θ j := hθm ⟨a, ha⟩ j hjmem.1
      have h2 : θ (j + 1) ≤ θ ⟨b, hb⟩ := hθm (j + 1) ⟨b, hb⟩ (by show (j + 1).1 ≤ b; omega)
      have h3 : θ ⟨a, ha⟩ ≤ θ ⟨b, hb⟩ := (hθs ⟨a, ha⟩ ⟨b, hb⟩ hab_lt).le
      rw [if_pos (le_trans h1 hoj.2.1), if_pos h3]
      exact ⟨by linarith [hoj.2.1], by linarith [hoj.2.2]⟩
    · have hba : b < a := by omega
      rw [if_neg hab_lt] at hjmem
      rw [if_neg (not_le.mpr (hθs ⟨b, hb⟩ ⟨a, ha⟩ hba))]
      rcases hjmem with haj | hjb
      · by_cases hj4 : j.1 < 4
        · rw [if_pos hj4] at hoj
          have h1 : θ ⟨a, ha⟩ ≤ θ j := hθm ⟨a, ha⟩ j haj
          rw [if_pos (le_trans h1 hoj.2.1)]
          exact ⟨by linarith [hoj.2.1], by linarith [(hθ0 ⟨b, hb⟩).1]⟩
        · rw [if_neg hj4] at hoj
          have h1 : θ ⟨a, ha⟩ ≤ θ 4 := hθm ⟨a, ha⟩ 4 (by omega)
          rcases hoj.2 with hge4 | hlt0
          · rw [if_pos (le_trans h1 hge4)]
            exact ⟨by linarith, by linarith [(hθ0 ⟨b, hb⟩).1]⟩
          · have h0b : θ 0 ≤ θ ⟨b, hb⟩ := hθm 0 ⟨b, hb⟩ (Nat.zero_le _)
            have hbaθ : θ ⟨b, hb⟩ < θ ⟨a, ha⟩ := hθs ⟨b, hb⟩ ⟨a, ha⟩ hba
            rw [if_neg (by linarith)]
            exact ⟨by linarith [(hθ0 ⟨a, ha⟩).2], by linarith⟩
      · have hj4 : j.1 < 4 := by omega
        rw [if_pos hj4] at hoj
        have hsucc : (j + 1).1 = j.1 + 1 := by
          rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (show j.1 + 1 < 5 by omega)]
        have h2 : θ (j + 1) ≤ θ ⟨b, hb⟩ := hθm (j + 1) ⟨b, hb⟩ (by show (j + 1).1 ≤ b; omega)
        have hbaθ : θ ⟨b, hb⟩ < θ ⟨a, ha⟩ := hθs ⟨b, hb⟩ ⟨a, ha⟩ hba
        rw [if_neg (by linarith [hoj.2.2])]
        exact ⟨by linarith [(hθ0 ⟨a, ha⟩).2], by linarith [hoj.2.2]⟩
  set LO := Oarc.toList.mergeSort (fun u v => decide (sFun u ≤ sFun v))
  have hLO_perm : LO.Perm Oarc.toList := List.mergeSort_perm _ _
  have hLO_len : LO.length = (js.map (fun j => ms (mod5 j))).sum := by
    rw [hLO_perm.length_eq, Finset.length_toList, hOcard]
  have hLO_nodup : LO.Nodup := hLO_perm.nodup_iff.mpr Oarc.nodup_toList
  have hLO_mem : ∀ o ∈ LO, o ∈ Oarc := fun o ho => Finset.mem_toList.mp (hLO_perm.mem_iff.mp ho)
  have hLO_out : ∀ o ∈ LO, o ∈ outerSet p := fun o ho => by
    rcases Finset.mem_biUnion.mp (hLO_mem o ho) with ⟨j, _, hoj⟩
    rw [hsec_def j, Finset.mem_filter] at hoj; exact hoj.1
  have hLO_nz : ∀ o ∈ LO, p o ≠ 0 := fun o ho =>
    norm_pos_iff.mp (by linarith [(Finset.mem_filter.mp (hLO_out o ho)).2])
  have hLO_pair : LO.Pairwise (fun u v => sFun u ≤ sFun v) :=
    (List.pairwise_mergeSort (le := fun u v => decide (sFun u ≤ sFun v))
      (by intro u v w h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
      (by intro u v; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      Oarc.toList).imp (fun h => of_decide_eq_true h)
  refine ⟨LO, hLO_len, hLO_out, hLO_nodup, ?_⟩
  set m := (js.map (fun j => ms (mod5 j))).sum
  have hfirst : ang ‖p (q ⟨a, ha⟩)‖ ‖p (LO[0]'(by omega))‖ ≤ sFun (LO[0]'(by omega)) := by
    have ho0 : LO[0]'(by omega) ∈ LO := List.getElem_mem _
    have hne : q ⟨a, ha⟩ ≠ LO[0]'(by omega) := fun heq =>
      Finset.disjoint_left.mp (inner_disjoint_outer p) (hq_in ⟨a, ha⟩) (heq ▸ hLO_out _ ho0)
    exact ang_le_gap hqa_nz (hLO_nz _ ho0) (hp.2.2.2 _ _ hne)
      (hs_bounds _ (hLO_mem _ ho0)).1 (shiftAngle_cos _ _)
  have hlast : ang ‖p (LO[LO.length - 1]'(by omega))‖ ‖p (q ⟨b, hb⟩)‖ ≤ span - sFun (LO[LO.length - 1]'(by omega)) := by
    have hol : LO[LO.length - 1]'(by omega) ∈ LO := List.getElem_mem _
    have hne : LO[LO.length - 1]'(by omega) ≠ q ⟨b, hb⟩ := fun heq =>
      Finset.disjoint_right.mp (inner_disjoint_outer p) (hLO_out _ hol) (heq ▸ hq_in ⟨b, hb⟩)
    apply ang_le_gap (hLO_nz _ hol) hqb_nz (hp.2.2.2 _ _ hne)
      (sub_nonneg.mpr (hs_bounds _ (hLO_mem _ hol)).2)
    rw [hspan_eq]; exact shiftAngle_sub_cos _ _ _
  have hmid : ∑ r : Fin (LO.length - 1), ang ‖p (LO[r.1]'(by omega))‖ ‖p (LO[r.1 + 1]'(by omega))‖
      ≤ sFun (LO[LO.length - 1]'(by omega)) - sFun (LO[0]'(by omega)) := by
    have hstep_le : ∀ r : Fin (LO.length - 1),
        ang ‖p (LO[r.1]'(by omega))‖ ‖p (LO[r.1 + 1]'(by omega))‖
        ≤ sFun (LO[r.1 + 1]'(by omega)) - sFun (LO[r.1]'(by omega)) := by
      intro r
      have h1 : LO[r.1]'(by omega) ∈ LO := List.getElem_mem _
      have h2 : LO[r.1 + 1]'(by omega) ∈ LO := List.getElem_mem _
      have hne : LO[r.1]'(by omega) ≠ LO[r.1 + 1]'(by omega) := fun heq => by
        have hf := (List.Nodup.getElem_inj_iff hLO_nodup).mp heq; omega
      have hle := (List.pairwise_iff_getElem.mp hLO_pair) r.1 (r.1 + 1) (by omega) (by omega) (by omega)
      exact ang_le_gap (hLO_nz _ h1) (hLO_nz _ h2) (hp.2.2.2 _ _ hne)
        (sub_nonneg.mpr hle) (shiftAngle_sub_cos _ _ _)
    calc ∑ r : Fin (LO.length - 1), ang ‖p (LO[r.1]'(by omega))‖ ‖p (LO[r.1 + 1]'(by omega))‖
        ≤ ∑ r : Fin (LO.length - 1), (sFun (LO[r.1 + 1]'(by omega)) - sFun (LO[r.1]'(by omega))) :=
          Finset.sum_le_sum fun r _ => hstep_le r
      _ = sFun (LO[LO.length - 1]'(by omega)) - sFun (LO[0]'(by omega)) := by
          let f : Nat → ℝ := fun k => if hk : k < LO.length then sFun (LO[k]'hk) else 0
          have hconv : ∀ r : Fin (LO.length - 1),
              sFun (LO[r.1 + 1]'(by omega)) - sFun (LO[r.1]'(by omega)) = f (r.1 + 1) - f r.1 := fun r => by
            simp [f, show r.1 + 1 < LO.length by omega, show r.1 < LO.length by omega]
          simp_rw [hconv]
          rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) (LO.length - 1), Finset.sum_range_sub f (LO.length - 1)]
          simp [f, show LO.length - 1 < LO.length by omega, show 0 < LO.length by omega]
  linarith
lemma sector_partition_5 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hk5 : (innerSet p).card = 5)
    (hlo : ∀ i ∈ innerSet p, (95 / 100 : ℝ) ≤ ‖p i‖)
    (hhi : ∀ i ∈ innerSet p, ‖p i‖ < 2225 / 1000) :
    Nonempty (Sector5 ρ p) := by
  have ho10 : (outerSet p).card = 10 := by have := card_inner_add_outer p; omega
  set L := sortedList p (innerSet p)
  have hLlen : L.length = 5 := by rw [sortedList_length, hk5]
  have hLnodup : L.Nodup := sortedList_nodup p (innerSet p)
  have hLsort : L.Pairwise (fun a b => polarAngle (p a) ≤ polarAngle (p b)) :=
    sortedList_pairwise p (innerSet p)
  let q : Fin 5 → Fin 15 := fun j => L[j.1]'(by omega)
  have hq_in : ∀ j, q j ∈ innerSet p := fun j => (sortedList_mem p (innerSet p)).mp (List.getElem_mem _)
  have hq_inj : Function.Injective q := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp hij)
  let θ : Fin 5 → ℝ := fun j => polarAngle (p (q j))
  have hθ0 : ∀ j : Fin 5, 0 ≤ θ j ∧ θ j < 2 * Real.pi :=
    fun j => ⟨polarAngle_nonneg _, polarAngle_lt_two_pi _⟩
  have hθs : ∀ i j : Fin 5, i.1 < j.1 → θ i < θ j := by
    intro i j hij
    have hle : θ i ≤ θ j := (List.pairwise_iff_getElem.mp hLsort) i.1 j.1 (by omega) (by omega) hij
    have hne_q : q i ≠ q j := fun heq => absurd (hq_inj heq) (Fin.ne_of_lt hij)
    exact lt_of_le_of_ne hle (polarAngle_ne_of_close_norm
      (hlo _ (hq_in i)) (hhi _ (hq_in i)) (hlo _ (hq_in j)) (hhi _ (hq_in j)) (hp.2.2.2 _ _ hne_q))
  have hθm : ∀ i j : Fin 5, i.1 ≤ j.1 → θ i ≤ θ j := fun i j hij => by
    rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · rw [Fin.ext heq]
    · exact (hθs i j hlt).le
  let gap : Fin 5 → ℝ := fun j => if j.1 < 4 then θ (j + 1) - θ j else θ 0 + 2 * Real.pi - θ 4
  have hgap_nn : ∀ j : Fin 5, 0 ≤ gap j := by
    intro j; dsimp only [gap]; split_ifs with hlt
    · have h1 : (j + 1).1 = j.1 + 1 := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (show j.1 + 1 < 5 by omega)]
      exact sub_nonneg.mpr (hθs j (j + 1) (by omega)).le
    · linarith [(hθ0 0).1, (hθ0 4).2]
  have hgap_sum : ∑ j : Fin 5, gap j = 2 * Real.pi := by simp [Fin.sum_univ_five, gap]
  let secO : Fin 5 → Finset (Fin 15) := fun j =>
    (outerSet p).filter (fun o =>
      if j.1 < 4 then θ j ≤ polarAngle (p o) ∧ polarAngle (p o) < θ (j + 1)
      else θ 4 ≤ polarAngle (p o) ∨ polarAngle (p o) < θ 0)
  have hsec_disj : Pairwise (fun i j : Fin 5 => Disjoint (secO i) (secO j)) := by
    have hlt_disj : ∀ i j : Fin 5, i.1 < j.1 → Disjoint (secO i) (secO j) := by
      intro i j hij
      rw [Finset.disjoint_left]; intro o hoi hoj
      simp only [secO, Finset.mem_filter] at hoi hoj
      have hi4 : i.1 < 4 := by omega
      rw [if_pos hi4] at hoi
      have hsucc : (i + 1).1 = i.1 + 1 := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (show i.1 + 1 < 5 by omega)]
      have hle_ij : θ (i + 1) ≤ θ j := hθm (i + 1) j (by omega)
      have hle_0i : θ 0 ≤ θ i := hθm 0 i (Nat.zero_le _)
      by_cases hj4 : j.1 < 4
      · rw [if_pos hj4] at hoj; linarith
      · rw [if_neg hj4] at hoj
        have hj_eq : j = 4 := Fin.ext (by omega)
        rw [hj_eq] at hle_ij; rcases hoj.2 with h1 | h2 <;> linarith
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_disj i j hlt
    · exact (hlt_disj j i hgt).symm
  have hsec_union : Finset.univ.biUnion secO = outerSet p := by
    ext o; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, secO, Finset.mem_filter]
    constructor
    · rintro ⟨_, ho, _⟩; exact ho
    · intro ho; set α := polarAngle (p o)
      by_cases h0 : α < θ 0; · exact ⟨4, ho, by simp [h0]⟩
      push Not at h0
      by_cases h1 : α < θ 1; · exact ⟨0, ho, by simp [h0, h1]⟩
      push Not at h1
      by_cases h2 : α < θ 2; · exact ⟨1, ho, by simp [h1, h2]⟩
      push Not at h2
      by_cases h3 : α < θ 3; · exact ⟨2, ho, by simp [h2, h3]⟩
      push Not at h3
      by_cases h4 : α < θ 4; · exact ⟨3, ho, by simp [h3, h4]⟩
      push Not at h4; exact ⟨4, ho, by simp [h4]⟩
  let ms : Fin 5 → Nat := fun j => (secO j).card
  have hms_sum : ∑ j : Fin 5, ms j = 10 := by
    have h1 := Finset.card_biUnion (s := Finset.univ) (t := secO) (fun i _ j _ hij => hsec_disj hij)
    rw [hsec_union, ho10] at h1; exact h1.symm
  have h_arc_core := sector_arc_core hp hlo hq_in hq_inj hθ0 hθs hθm (fun _ => rfl) hsec_disj
  refine ⟨⟨q, hq_in, hq_inj, gap, ms, hgap_nn, hgap_sum, hms_sum, ?_, ?_⟩⟩
  · intro a b ha hb hab; dsimp only []
    have ⟨hang, hout⟩ := h_arc_core a b ha hb hab
    set m := ((cycPath5 a ((b + 5 - a) % 5)).map (fun j => ms (mod5 j))).sum
    cases hm : m with
    | zero => exact hang
    | succ m1 =>
      simp only [phiExact]; apply max_le hang
      have hm_ge : 1 ≤ ((cycPath5 a ((b + 5 - a) % 5)).map (fun j => ms (mod5 j))).sum := by omega
      obtain ⟨LO, hLOlen, hLOout, _, hsum⟩ := hout hm_ge
      change LO.length = m at hLOlen
      have h_o_lo : ∀ (k : Nat) (hk : k < LO.length), 2386 / 1000 ≤ ‖p (LO[k]'hk)‖ :=
        fun k hk => (Finset.mem_filter.mp (hLOout _ (List.getElem_mem hk))).2
      have h_o_hi : ∀ (k : Nat) (hk : k < LO.length), ‖p (LO[k]'hk)‖ ≤ rhoHiR :=
        fun k hk => le_trans (hp.2.2.1 _) (le_trans hp.2.1.le rho15_lt_rhoHiR.le)
      have hρHi_pos : 0 < rhoHiR := by rw [rhoHiR, RHO_HI]; norm_num
      have h1 : hFun ‖p (q ⟨a, ha⟩)‖ ≤ ang ‖p (q ⟨a, ha⟩)‖ ‖p (LO[0]'(by omega))‖ := by
        rw [hFun_eq_ang_of_pos (by linarith [hlo _ (hq_in ⟨a, ha⟩)])]
        exact ang_anti_right (by linarith [hlo _ (hq_in ⟨a, ha⟩)])
          (by linarith [h_o_lo 0 (by omega)]) hρHi_pos (h_o_hi 0 (by omega))
          (le_trans (hhi _ (hq_in ⟨a, ha⟩)).le (by linarith [h_o_lo 0 (by omega)]))
      have h2 : hFun ‖p (q ⟨b, hb⟩)‖ ≤ ang ‖p (LO[LO.length - 1]'(by omega))‖ ‖p (q ⟨b, hb⟩)‖ := by
        rw [ang_symm, hFun_eq_ang_of_pos (by linarith [hlo _ (hq_in ⟨b, hb⟩)])]
        exact ang_anti_right (by linarith [hlo _ (hq_in ⟨b, hb⟩)])
          (by linarith [h_o_lo (LO.length - 1) (by omega)]) hρHi_pos (h_o_hi (LO.length - 1) (by omega))
          (le_trans (hhi _ (hq_in ⟨b, hb⟩)).le (by linarith [h_o_lo (LO.length - 1) (by omega)]))
      have h3 : (m1 : ℝ) * aOOR ≤
          ∑ r : Fin (LO.length - 1), ang ‖p (LO[r.1]'(by omega))‖ ‖p (LO[r.1 + 1]'(by omega))‖ := by
        calc (m1 : ℝ) * aOOR = ∑ _r : Fin (LO.length - 1), aOOR := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show LO.length - 1 = m1 by omega]
          _ ≤ _ := Finset.sum_le_sum fun r _ => aOOR_le_outer (h_o_lo r.1 (by omega)) (h_o_hi r.1 (by omega))
              (h_o_lo (r.1 + 1) (by omega)) (h_o_hi (r.1 + 1) (by omega))
      linarith
  · intro j
    have hne : j.1 ≠ (j + 1).1 := by fin_cases j <;> decide
    have ⟨hang, hout⟩ := h_arc_core j.1 (j + 1).1 j.2 (j + 1).2 hne
    have hjs1 : cycPath5 j.1 (((j + 1).1 + 5 - j.1) % 5) = [j.1] := by fin_cases j <;> decide
    have hmod_j : mod5 j.1 = j := by ext; simp [mod5, Nat.mod_eq_of_lt j.2]
    simp only [hjs1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmod_j, Fin.eta] at hang hout
    refine ⟨hang, fun hm1 h1645a h1645b => ?_⟩
    obtain ⟨LO, hLOlen, hLOout, _, hsum⟩ := hout hm1
    change LO.length = ms j at hLOlen
    have h0lt : 0 < LO.length := by omega
    have hmlt : LO.length - 1 < LO.length := by omega
    have h_o_lo : ∀ (k : Nat) (hk : k < LO.length), 2386 / 1000 ≤ ‖p (LO[k]'hk)‖ :=
      fun k hk => (Finset.mem_filter.mp (hLOout _ (List.getElem_mem hk))).2
    have h_o_hi : ∀ (k : Nat) (hk : k < LO.length), ‖p (LO[k]'hk)‖ < rho15 :=
      fun k hk => lt_of_le_of_lt (hp.2.2.1 _) hp.2.1
    have hstrict1 : ang ‖p (q j)‖ rho15 < ang ‖p (q j)‖ ‖p (LO[0]'h0lt)‖ :=
      ang_strict_anti_outer h1645a (hhi _ (hq_in j)) (h_o_lo 0 h0lt) (h_o_hi 0 h0lt)
    have hstrict2 : ang ‖p (q (j + 1))‖ rho15 < ang ‖p (LO[LO.length - 1]'hmlt)‖ ‖p (q (j + 1))‖ := by
      rw [ang_symm ‖p (LO[LO.length - 1]'hmlt)‖]
      exact ang_strict_anti_outer h1645b (hhi _ (hq_in (j + 1))) (h_o_lo (LO.length - 1) hmlt) (h_o_hi (LO.length - 1) hmlt)
    have hmid : ((ms j - 1 : Nat) : ℝ) * ang rho15 rho15 ≤
        ∑ r : Fin (LO.length - 1), ang ‖p (LO[r.1]'(by omega))‖ ‖p (LO[r.1 + 1]'(by omega))‖ := by
      calc ((ms j - 1 : Nat) : ℝ) * ang rho15 rho15 = ∑ _r : Fin (LO.length - 1), ang rho15 rho15 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hLOlen]
        _ ≤ _ := Finset.sum_le_sum fun r _ => ang_outer_ge_aOO_exact (h_o_lo r.1 (by omega))
            (h_o_hi r.1 (by omega)).le (h_o_lo (r.1 + 1) (by omega)) (h_o_hi (r.1 + 1) (by omega)).le
    have hsum' : ang ‖p (q j)‖ ‖p (LO[0]'h0lt)‖ +
        (∑ r : Fin (LO.length - 1), ang ‖p (LO[r.1]'(by omega))‖ ‖p (LO[r.1 + 1]'(by omega))‖) +
        ang ‖p (LO[LO.length - 1]'hmlt)‖ ‖p (q (j + 1))‖ ≤ gap j := hsum
    linarith
def sector5_shift {ρ : ℝ} {p : Fin 15 → ℝ²} (S : Sector5 ρ p) (s : Fin 5) : Sector5 ρ p where
  q := fun j => S.q (j + s)
  hq_in := fun j => S.hq_in (j + s)
  hq_inj := fun _ _ h => add_right_cancel (S.hq_inj h)
  gap := fun j => S.gap (j + s)
  ms := fun j => S.ms (j + s)
  hgap_nn := fun j => S.hgap_nn (j + s)
  hgap_sum := (Fintype.sum_equiv (Equiv.addRight s) (fun j => S.gap (j + s)) S.gap (fun _ => rfl)).trans S.hgap_sum
  hms_sum := (Fintype.sum_equiv (Equiv.addRight s) (fun j => S.ms (j + s)) S.ms (fun _ => rfl)).trans S.hms_sum
  harc_phi := by
    intro a b ha hb hab; dsimp only []
    have hne' : (a + s.1) % 5 ≠ (b + s.1) % 5 := by omega
    have h1 := S.harc_phi ((a + s.1) % 5) ((b + s.1) % 5) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hne'
    dsimp only [] at h1
    have hqa : (⟨a, ha⟩ : Fin 5) + s = ⟨(a + s.1) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp [Fin.val_add]
    have hqb : (⟨b, hb⟩ : Fin 5) + s = ⟨(b + s.1) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; simp [Fin.val_add]
    rw [hqa, hqb]
    have hlen : ((b + s.1) % 5 + 5 - (a + s.1) % 5) % 5 = (b + 5 - a) % 5 := by omega
    rw [hlen] at h1
    have hmap : ∀ {α : Type} (f : Fin 5 → α) (k c : Nat),
        ((cycPath5 c k).map (fun j => f (mod5 j + s))) =
        ((cycPath5 ((c + s.1) % 5) k).map (fun j => f (mod5 j))) := by
      intro α f k; induction k with
      | zero => intro c; simp [cycPath5]
      | succ k' ih =>
        intro c; simp only [cycPath5, List.map_cons]; congr 1
        · congr 1; ext; simp [mod5, Fin.val_add, Nat.add_mod]
        · rw [ih ((c + 1) % 5), show ((c + 1) % 5 + s.1) % 5 = ((c + s.1) % 5 + 1) % 5 by omega]
    rw [hmap S.ms, hmap S.gap]; exact h1
  hedge_rho15 := fun j => by have h := S.hedge_rho15 (j + s); rwa [add_right_comm] at h
def sector5_rev {ρ : ℝ} {p : Fin 15 → ℝ²} (S : Sector5 ρ p) : Sector5 ρ p where
  q := fun j => S.q (-j)
  hq_in := fun j => S.hq_in (-j)
  hq_inj := fun _ _ h => neg_inj.mp (S.hq_inj h)
  gap := fun j => S.gap (-(j + 1))
  ms := fun j => S.ms (-(j + 1))
  hgap_nn := fun j => S.hgap_nn (-(j + 1))
  hgap_sum := (Fintype.sum_equiv ((Equiv.addRight (1 : Fin 5)).trans (Equiv.neg (Fin 5)))
    (fun j => S.gap (-(j + 1))) S.gap (fun _ => rfl)).trans S.hgap_sum
  hms_sum := (Fintype.sum_equiv ((Equiv.addRight (1 : Fin 5)).trans (Equiv.neg (Fin 5)))
    (fun j => S.ms (-(j + 1))) S.ms (fun _ => rfl)).trans S.hms_sum
  harc_phi := by
    intro a b ha hb hab; dsimp only []
    set a' := (5 - b) % 5; set b' := (5 - a) % 5
    have ha' : a' < 5 := Nat.mod_lt _ (by omega); have hb' : b' < 5 := Nat.mod_lt _ (by omega)
    have hne' : a' ≠ b' := by omega
    have h1 := S.harc_phi a' b' ha' hb' hne'; dsimp only [] at h1
    have hqa : -(⟨a, ha⟩ : Fin 5) = ⟨b', hb'⟩ := by ext; simp [b', Fin.val_neg]; split_ifs <;> omega
    have hqb : -(⟨b, hb⟩ : Fin 5) = ⟨a', ha'⟩ := by ext; simp [a', Fin.val_neg]; split_ifs <;> omega
    rw [hqa, hqb, phiExact_symm]
    have hperm : ∀ {α : Type} [AddCommMonoid α] (f : Fin 5 → α),
        ((cycPath5 a ((b + 5 - a) % 5)).map (fun j => f (-(mod5 j + 1)))).sum =
        ((cycPath5 a' ((b' + 5 - a') % 5)).map (fun j => f (mod5 j))).sum := by
      intro α _ f
      have hn1 : -(1 : Fin 5) = 4 := by decide
      have hn2 : -(2 : Fin 5) = 3 := by decide
      have hn3 : -(3 : Fin 5) = 2 := by decide
      have hn4 : -(4 : Fin 5) = 1 := by decide
      have ha5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      have hb5 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases ha5 with rfl | rfl | rfl | rfl | rfl <;>
        rcases hb5 with rfl | rfl | rfl | rfl | rfl <;>
        simp [a', b', cycPath5, mod5, hn1, hn2, hn3, hn4] at hab ⊢ <;> abel
    rw [hperm S.ms, hperm S.gap]; exact h1
  hedge_rho15 := fun j => by
    have h := S.hedge_rho15 (-(j + 1))
    rw [show -(j + 1) + 1 = -j by abel, ang_symm, add_comm (ang ‖p (S.q (-(j + 1)))‖ rho15)] at h
    exact ⟨h.1, fun hm ha hb => h.2 hm hb ha⟩
lemma sector5_normalized {ρ : ℝ} {p : Fin 15 → ℝ²} (S : Sector5 ρ p) :
    ∃ S' : Sector5 ρ p,
      (∀ j : Fin 5, ‖p (S'.q 0)‖ ≤ ‖p (S'.q j)‖) ∧ ‖p (S'.q 1)‖ ≤ ‖p (S'.q 4)‖ := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ (fun j : Fin 5 => ‖p (S.q j)‖) ⟨0, Finset.mem_univ 0⟩
  set S1 := sector5_shift S s
  have hmin1 : ∀ j : Fin 5, ‖p (S1.q 0)‖ ≤ ‖p (S1.q j)‖ := fun j => by
    simp only [S1, sector5_shift, zero_add]; exact hs (j + s) (Finset.mem_univ _)
  by_cases h14 : ‖p (S1.q 1)‖ ≤ ‖p (S1.q 4)‖
  · exact ⟨S1, hmin1, h14⟩
  · push Not at h14
    refine ⟨sector5_rev S1, fun j => by simp only [sector5_rev, neg_zero]; exact hmin1 (-j), ?_⟩
    simp only [sector5_rev]
    rw [show -(1 : Fin 5) = 4 by decide, show -(4 : Fin 5) = 1 by decide]; exact h14.le
lemma no_packing_k_le_4 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hk : (innerSet p).card ≤ 4) : False := by
  have ho : 11 ≤ (outerSet p).card := by have := card_inner_add_outer p; omega
  have hsub := subcycle_B_le_two_pi hp
  have hsum_nn : 0 ≤ ∑ i ∈ innerSet p, bFun ‖p i‖ := Finset.sum_nonneg fun i _ => bFun_nonneg _
  have hoR : (11 : ℝ) ≤ ((outerSet p).card : ℝ) := by exact_mod_cast ho
  rw [two_pi_eq_uRad, aOOR, A_OO] at hsub; push_cast at hsub; nlinarith [uRad_pos]
lemma no_packing_k_ge_9 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hk : 9 ≤ (innerSet p).card) : False := by
  set S := (innerSet p).filter (fun i => 1 ≤ ‖p i‖)
  set Slt := (innerSet p).filter (fun i => ¬ 1 ≤ ‖p i‖)
  have hSlt_le : Slt.card ≤ 1 := by
    rw [Finset.card_le_one]; intro a ha b hb
    simp only [Slt, Finset.mem_filter, not_le] at ha hb; exact at_most_one_lt_one hp ha.2 hb.2
  have hScard : 8 ≤ S.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := innerSet p) (fun i => 1 ≤ ‖p i‖)
    change S.card + Slt.card = (innerSet p).card at hcard; omega
  set L := sortedList p S
  have hLlen : L.length = S.card := sortedList_length p S
  have hnz : ∀ a ∈ L, p a ≠ 0 := fun a ha =>
    norm_pos_iff.mp (by linarith [(Finset.mem_filter.mp ((sortedList_mem p S).mp ha)).2])
  have hsub := subcycle_le_two_pi p L (sortedList_pairwise p S) (sortedList_nodup p S) (by omega) hnz hp.2.2.2
  have hlo : (L.length : ℝ) * ((49557 : ℝ) * uRad) ≤ ∑ i : Fin L.length, ang ‖p (L[i.1])‖ ‖p (cycNext L i)‖ := by
    calc (L.length : ℝ) * ((49557 : ℝ) * uRad) = ∑ _i : Fin L.length, ((49557 : ℝ) * uRad) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have ha := Finset.mem_filter.mp ((sortedList_mem p S).mp (List.getElem_mem i.2))
          have hb := Finset.mem_filter.mp ((sortedList_mem p S).mp (show cycNext L i ∈ L from List.getElem_mem _))
          exact ang_inner_ge_49557 ha.2 (Finset.mem_filter.mp ha.1).2.le
            hb.2 (Finset.mem_filter.mp hb.1).2.le
  have hlen8 : (8 : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast (show 8 ≤ L.length by omega)
  rw [two_pi_eq_uRad] at hsub; nlinarith [uRad_pos]
lemma no_packing_r0_le_020 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hklo : 5 ≤ (innerSet p).card) (hkhi : (innerSet p).card ≤ 8)
    {i0 : Fin 15} (hi0 : i0 ∈ innerSet p) (hr0 : ‖p i0‖ ≤ 20 / 100) : False := by
  set S := (innerSet p).erase i0
  have hScard : S.card = (innerSet p).card - 1 := Finset.card_erase_of_mem hi0
  have hS_r : ∀ j ∈ S, (1795 / 1000 : ℝ) ≤ ‖p j‖ ∧ ‖p j‖ < 2386 / 1000 := fun j hj => by
    have ⟨hne, hjI⟩ := Finset.mem_erase.mp hj
    exact ⟨by linarith [norm_add_ge_two hp hne], (Finset.mem_filter.mp hjI).2⟩
  have hge := grid_ends
  have hg35 : g1 35 = 1795000 := hge.2.2.2.1
  have hg54 : g1 54 = 2386000 := hge.2.2.2.2.2.1
  have hb35 : b1 35 = 13345 := hge.2.2.2.2.2.2.1
  have hB_S : ((outerSet p).card : ℝ) * aOOR + ∑ j ∈ S, bFun ‖p j‖ ≤ 2 * Real.pi := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => bFun ‖p j‖)
      (Finset.erase_subset i0 (innerSet p)) (fun _ _ _ => bFun_nonneg _)
    linarith [subcycle_B_le_two_pi hp]
  have ho_eq : (outerSet p).card = 15 - (innerSet p).card := by have := card_inner_add_outer p; omega
  by_cases hk6 : (innerSet p).card ≤ 6
  · have hsumS : (S.card : ℝ) * ((13345 : ℝ) * uRad) ≤ ∑ j ∈ S, bFun ‖p j‖ := by
      calc (S.card : ℝ) * ((13345 : ℝ) * uRad) = ∑ _j ∈ S, ((13345 : ℝ) * uRad) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => by
            have h1 := b1_sound (by omega : 35 < 54) (by rw [hg35]; norm_num; linarith [(hS_r j hj).1]) (hS_r j hj).2.le
            rwa [hb35] at h1
    rw [two_pi_eq_uRad, aOOR, A_OO] at hB_S; push_cast at hB_S
    rcases (show (innerSet p).card = 5 ∨ (innerSet p).card = 6 by omega) with hk5 | hk6'
    · have ho10 : ((outerSet p).card : ℝ) = 10 := by exact_mod_cast (show (outerSet p).card = 10 by omega)
      have hS4 : (S.card : ℝ) = 4 := by exact_mod_cast (show S.card = 4 by omega)
      rw [ho10] at hB_S; rw [hS4] at hsumS; nlinarith [uRad_pos]
    · have ho9 : ((outerSet p).card : ℝ) = 9 := by exact_mod_cast (show (outerSet p).card = 9 by omega)
      have hS5 : (S.card : ℝ) = 5 := by exact_mod_cast (show S.card = 5 by omega)
      rw [ho9] at hB_S; rw [hS5] at hsumS; nlinarith [uRad_pos]
  · set L := sortedList p S
    have hLlen : L.length = S.card := sortedList_length p S
    have hnz : ∀ a ∈ L, p a ≠ 0 := fun a ha =>
      norm_pos_iff.mp (by linarith [(hS_r a ((sortedList_mem p S).mp ha)).1])
    have hsubI := subcycle_le_two_pi p L (sortedList_pairwise p S) (sortedList_nodup p S) (by omega) hnz hp.2.2.2
    have hcyc_B : ∑ r : Fin L.length, (bFun ‖p (L[r.1])‖ + bFun ‖p (cycNext L r)‖) = 2 * ∑ j ∈ S, bFun ‖p j‖ := by
      have hlist : ∑ r : Fin L.length, bFun ‖p (L[r.1])‖ = ∑ j ∈ S, bFun ‖p j‖ := by
        rw [list_sum_fin L (fun j => bFun ‖p j‖),
          List.Perm.sum_eq ((sortedList_perm p S).map (fun j => bFun ‖p j‖)), finset_sum_map_toList]
      rw [Finset.sum_add_distrib, sum_cycNext L (by omega) (fun j => bFun ‖p j‖), hlist]; ring
    have hedge_ib : ∀ r : Fin L.length,
        (155104 : ℝ) * uRad ≤ 2 * ang ‖p (L[r.1])‖ ‖p (cycNext L r)‖ + bFun ‖p (L[r.1])‖ + bFun ‖p (cycNext L r)‖ := by
      intro r
      have haS : L[r.1] ∈ S := (sortedList_mem p S).mp (List.getElem_mem r.2)
      have hbS : cycNext L r ∈ S := (sortedList_mem p S).mp (show cycNext L r ∈ L from List.getElem_mem _)
      obtain ⟨ca, hca54, hcal, hcau⟩ := cell_assign_grid (n := 54) (g := g1) (r := ‖p (L[r.1])‖)
        (fun k hk => (p1_tbl_row hk).1)
        (by rw [hge.1]; linarith [(hS_r _ haS).1]) (by rw [hg54]; linarith [(hS_r _ haS).2])
      obtain ⟨cb, hcb54, hcbl, hcbu⟩ := cell_assign_grid (n := 54) (g := g1) (r := ‖p (cycNext L r)‖)
        (fun k hk => (p1_tbl_row hk).1)
        (by rw [hge.1]; linarith [(hS_r _ hbS).1]) (by rw [hg54]; linarith [(hS_r _ hbS).2])
      have hca35 : 35 ≤ ca := cell_le_of_le (n := 54) (g := g1) (fun k hk => (p1_tbl_row hk).1)
        (by omega) hca54 (hS_r _ haS).1 (by rw [hg35]; norm_num) hcau
      have hcb35 : 35 ≤ cb := cell_le_of_le (n := 54) (g := g1) (fun k hk => (p1_tbl_row hk).1)
        (by omega) hcb54 (hS_r _ hbS).1 (by rw [hg35]; norm_num) hcbu
      have hchk : 155104 ≤ 2 * ang1 ca cb + b1 ca + b1 cb := by
        rcases le_total ca cb with hle | hle
        · have h := (leN_true_iff _ _).mp (chkRange_true (chkRange_true t_chkIB180 ca hca35 hca54) cb hle hcb54)
          simp at h; exact h
        · have h := (leN_true_iff _ _).mp (chkRange_true (chkRange_true t_chkIB180 cb hcb35 hcb54) ca hle hca54)
          simp only [nat_add_eq, nat_mul_eq, ang1_symm] at h; omega
      have hang := ang1_sound hca54 hcb54 (by linarith [(hS_r _ haS).1]) (by linarith [(hS_r _ hbS).1])
        hcal hcau.le hcbl hcbu.le
      have hba := b1_sound hca54 hcal (hS_r _ haS).2.le
      have hbb := b1_sound hcb54 hcbl (hS_r _ hbS).2.le
      have hR : (155104 : ℝ) * uRad ≤ (2 * (ang1 ca cb : ℝ) + (b1 ca : ℝ) + (b1 cb : ℝ)) * uRad :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hchk) uRad_pos.le
      linarith
    have hsum_ib : (L.length : ℝ) * ((155104 : ℝ) * uRad) ≤
        2 * (∑ r : Fin L.length, ang ‖p (L[r.1])‖ ‖p (cycNext L r)‖) + 2 * ∑ j ∈ S, bFun ‖p j‖ := by
      calc (L.length : ℝ) * ((155104 : ℝ) * uRad) = ∑ _r : Fin L.length, ((155104 : ℝ) * uRad) := by simp
        _ ≤ ∑ r : Fin L.length, (2 * ang ‖p (L[r.1])‖ ‖p (cycNext L r)‖ + bFun ‖p (L[r.1])‖ + bFun ‖p (cycNext L r)‖) :=
          Finset.sum_le_sum fun r _ => hedge_ib r
        _ = 2 * (∑ r : Fin L.length, ang ‖p (L[r.1])‖ ‖p (cycNext L r)‖) + 2 * ∑ j ∈ S, bFun ‖p j‖ := by
          simp_rw [add_assoc]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcyc_B]
    have hcomb : 2 * ((outerSet p).card : ℝ) * aOOR + (L.length : ℝ) * ((155104 : ℝ) * uRad) ≤ 8 * Real.pi := by linarith
    rw [show 8 * Real.pi = (1440000 : ℝ) * uRad by rw [uRad]; ring, aOOR, A_OO] at hcomb; push_cast at hcomb
    rcases (show (innerSet p).card = 7 ∨ (innerSet p).card = 8 by omega) with hk7 | hk8
    · have ho8 : ((outerSet p).card : ℝ) = 8 := by exact_mod_cast (show (outerSet p).card = 8 by omega)
      have hL6 : (L.length : ℝ) = 6 := by exact_mod_cast (show L.length = 6 by omega)
      rw [ho8, hL6] at hcomb; nlinarith [uRad_pos]
    · have ho7 : ((outerSet p).card : ℝ) = 7 := by exact_mod_cast (show (outerSet p).card = 7 by omega)
      have hL7 : (L.length : ℝ) = 7 := by exact_mod_cast (show L.length = 7 by omega)
      rw [ho7, hL7] at hcomb; nlinarith [uRad_pos]
lemma inner_lt_2225_of_k5 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hk5 : (innerSet p).card = 5) :
    ∀ i ∈ innerSet p, ‖p i‖ < 2225 / 1000 := by
  intro i hi; by_contra hge; push Not at hge
  have hge_ends := grid_ends
  have hbi : (30149 : ℝ) * uRad ≤ bFun ‖p i‖ := by
    have h1 := b1_sound (by omega : 51 < 54) (by rw [hge_ends.2.2.2.2.1]; linarith) (Finset.mem_filter.mp hi).2.le
    rwa [hge_ends.2.2.2.2.2.2.2.1] at h1
  have hsubB := subcycle_B_le_two_pi hp
  have hle_sum : bFun ‖p i‖ ≤ ∑ j ∈ innerSet p, bFun ‖p j‖ :=
    Finset.single_le_sum (fun j _ => bFun_nonneg ‖p j‖) hi
  have ho10 : ((outerSet p).card : ℝ) = 10 := by
    have := card_inner_add_outer p; exact_mod_cast (show (outerSet p).card = 10 by omega)
  rw [ho10, two_pi_eq_uRad, aOOR, A_OO] at hsubB; push_cast at hsubB; nlinarith [uRad_pos]
lemma firstValid1Go_le (fuel cur i0 c : Nat) (hcur : cur ≤ c)
    (hsum : 2000000 < g1 (c + 1) + g1 (i0 + 1)) :
    firstValid1Go fuel cur i0 ≤ c := by
  induction fuel generalizing cur with
  | zero => exact hcur
  | succ n ih =>
    unfold firstValid1Go
    cases h : ltN 2000000 (Nat.add (g1 (Nat.succ cur)) (g1 (Nat.succ i0)))
    · have hle : g1 (cur + 1) + g1 (i0 + 1) ≤ 2000000 := by have := (ltN_false_iff _ _).mp h; simp at this; exact this
      have hlt : cur < c := by
        by_contra hge; push Not at hge
        have heq : cur = c := by omega
        subst heq; omega
      exact ih (cur + 1) (by omega)
    · exact hcur
lemma chkThresh1_sound {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    {p0 : Fin 15} {i0 v0 m hi m0 m1 : Nat} (hi0 : i0 < 54) (_hhi54 : hi ≤ 54) (hm2 : 2 ≤ m)
    {S : Finset (Fin 15)} (hp0_notin : p0 ∉ S)
    {cell : Fin 15 → Nat}
    (hp0_cell : (g1 i0 : ℝ) / 1000000 ≤ ‖p p0‖ ∧ ‖p p0‖ ≤ (g1 (i0 + 1) : ℝ) / 1000000)
    (hS_cell : ∀ j ∈ S, v0 ≤ cell j ∧ cell j < 54 ∧
      (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ ≤ (g1 (cell j + 1) : ℝ) / 1000000)
    (hchk : chkThresh1 i0 v0 m (hi, m0, m1) = true) :
    (S.filter (fun j => cell j < hi)).card ≤ m - 1 := by
  unfold chkThresh1 at hchk; dsimp only [] at hchk
  cases hle : leN hi v0
  · simp only [hle, Bool.and_eq_true] at hchk
    have hgt360 : 360000 < 2 * m0 + (m - 1) * m1 := by have := (ltN_true_iff _ _).mp hchk.1; simp at this; exact this
    by_contra hbig; push Not at hbig
    obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq (show m ≤ (S.filter (fun j => cell j < hi)).card by omega)
    set U := insert p0 F'
    have hp0_notF' : p0 ∉ F' := fun h => hp0_notin (Finset.mem_filter.mp (hF'sub h)).1
    have hUcard : U.card = m + 1 := by rw [Finset.card_insert_of_notMem hp0_notF', hF'card]
    set L := sortedList p U
    have hLlen : L.length = m + 1 := by rw [sortedList_length, hUcard]
    have hpos_g1 : ∀ c < 54, (0 : ℝ) < (g1 c : ℝ) / 1000000 := fun c hc => by
      have : 200000 ≤ g1 c := by rw [← grid_ends.1]; exact g1_mono (Nat.zero_le c) (by omega)
      have hR : (200000 : ℝ) ≤ (g1 c : ℝ) := by exact_mod_cast this
      linarith
    have hnz : ∀ a ∈ L, p a ≠ 0 := fun a ha => by
      rcases Finset.mem_insert.mp ((sortedList_mem p U).mp ha) with rfl | haF'
      · exact norm_pos_iff.mp (lt_of_lt_of_le (hpos_g1 i0 hi0) hp0_cell.1)
      · have h1 := hS_cell a (Finset.mem_filter.mp (hF'sub haF')).1
        exact norm_pos_iff.mp (lt_of_lt_of_le (hpos_g1 (cell a) h1.2.1) h1.2.2.1)
    have hsub := subcycle_le_two_pi p L (sortedList_pairwise p U) (sortedList_nodup p U) (by omega) hnz hp.2.2.2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ((sortedList_mem p U).mpr (Finset.mem_insert_self _ _))
    change idx < L.length at hidx_lt
    change L[idx]'hidx_lt = p0 at hidx_eq
    let iPrev : Fin L.length := ⟨(idx + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
    let iCur : Fin L.length := ⟨idx, hidx_lt⟩
    have hne_idx : iPrev ≠ iCur := fun heq => by
      have hv := congrArg Fin.val heq; dsimp only [iPrev, iCur] at hv
      by_cases h0 : idx = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show L.length - 1 < L.length by omega)] at hv; omega
      · rw [show idx + L.length - 1 = (idx - 1) + L.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show idx - 1 < L.length by omega)] at hv; omega
    have hnext_prev : cycNext L iPrev = p0 := by
      simp only [cycNext, iPrev]
      have hmod : ((idx + L.length - 1) % L.length + 1) % L.length = idx := by
        by_cases h0 : idx = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show L.length - 1 < L.length by omega),
            show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
        · rw [show idx + L.length - 1 = (idx - 1) + L.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show idx - 1 < L.length by omega),
            show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx_lt]
      simp only [hmod, hidx_eq]
    have hmem_F' : ∀ r : Fin L.length, r ≠ iCur → L[r.1] ∈ F' := fun r hr => by
      rcases Finset.mem_insert.mp ((sortedList_mem p U).mp (List.getElem_mem r.2)) with heq | hF'
      · exact absurd ((List.nodup_iff_injective_getElem.mp (sortedList_nodup p U)) (heq.trans hidx_eq.symm)) hr
      · exact hF'
    have hmem_F'_next : ∀ r : Fin L.length, r ≠ iPrev → cycNext L r ∈ F' := fun r hr =>
      hmem_F' ⟨(r.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩ (fun heq => hr (by
        ext; dsimp only [iPrev]
        have hv := congrArg Fin.val heq; dsimp only [iCur] at hv
        by_cases hlt : r.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hlt] at hv
          rw [← hv, show r.1 + 1 + L.length - 1 = r.1 + L.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
        · have h1 : r.1 + 1 = L.length := by omega
          rw [h1, Nat.mod_self] at hv; rw [← hv, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega))
    have hang_p0 : ∀ x ∈ F', (m0 : ℝ) * uRad ≤ ang ‖p p0‖ ‖p x‖ := fun x hx => by
      have ⟨hxS, hxhi⟩ := Finset.mem_filter.mp (hF'sub hx)
      have ⟨hxv0, hx54, hxl, hxu⟩ := hS_cell x hxS
      have hca := chkRange_true hchk.2 (cell x) hxv0 hxhi
      simp only [Bool.and_eq_true, leN_true_iff] at hca
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hca.1) uRad_pos.le)
        (ang1_sound hi0 hx54 (lt_of_lt_of_le (hpos_g1 i0 hi0) hp0_cell.1)
          (lt_of_lt_of_le (hpos_g1 (cell x) hx54) hxl) hp0_cell.1 hp0_cell.2 hxl hxu)
    have hang_ff : ∀ x ∈ F', ∀ y ∈ F', (m1 : ℝ) * uRad ≤ ang ‖p x‖ ‖p y‖ := fun x hx y hy => by
      have ⟨hxS, hxhi⟩ := Finset.mem_filter.mp (hF'sub hx)
      have ⟨hyS, hyhi⟩ := Finset.mem_filter.mp (hF'sub hy)
      have ⟨hxv0, hx54, hxl, hxu⟩ := hS_cell x hxS
      have ⟨hyv0, hy54, hyl, hyu⟩ := hS_cell y hyS
      have hm1_le : m1 ≤ ang1 (cell x) (cell y) := by
        rcases le_total (cell x) (cell y) with hxy | hyx
        · have hca := chkRange_true hchk.2 (cell x) hxv0 hxhi; simp only [Bool.and_eq_true] at hca
          exact (leN_true_iff _ _).mp (chkRange_true hca.2 (cell y) hxy hyhi)
        · have hcb := chkRange_true hchk.2 (cell y) hyv0 hyhi; simp only [Bool.and_eq_true] at hcb
          rw [ang1_symm]; exact (leN_true_iff _ _).mp (chkRange_true hcb.2 (cell x) hyx hxhi)
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm1_le) uRad_pos.le)
        (ang1_sound hx54 hy54 (lt_of_lt_of_le (hpos_g1 (cell x) hx54) hxl)
          (lt_of_lt_of_le (hpos_g1 (cell y) hy54) hyl) hxl hxu hyl hyu)
    have hsum_lb : (2 * (m0 : ℝ) + ((m - 1 : Nat) : ℝ) * (m1 : ℝ)) * uRad
        ≤ ∑ r : Fin L.length, ang ‖p (L[r.1])‖ ‖p (cycNext L r)‖ := by
      have h1 : ∑ r : Fin L.length, (if r = iCur ∨ r = iPrev then (m0 : ℝ) * uRad else (m1 : ℝ) * uRad)
          = (2 * (m0 : ℝ) + ((m - 1 : Nat) : ℝ) * (m1 : ℝ)) * uRad := by
        rw [Finset.sum_ite]
        have hpair : (Finset.univ.filter (fun r : Fin L.length => r = iCur ∨ r = iPrev)) = {iCur, iPrev} := by ext r; simp
        have hcomp : (Finset.univ.filter (fun r : Fin L.length => ¬ (r = iCur ∨ r = iPrev))).card = m - 1 := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L.length)))
            (fun r => r = iCur ∨ r = iPrev)
          rw [hpair, Finset.card_pair hne_idx.symm, Finset.card_univ, Fintype.card_fin] at htot; omega
        rw [hpair, Finset.sum_const, Finset.card_pair hne_idx.symm, Finset.sum_const, hcomp, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring
      rw [← h1]
      exact Finset.sum_le_sum fun r _ => by
        split_ifs with h
        · rcases h with rfl | rfl
          · rw [show L[iCur.1] = p0 from hidx_eq]; exact hang_p0 _ (hmem_F'_next iCur hne_idx.symm)
          · rw [hnext_prev, ang_symm]; exact hang_p0 _ (hmem_F' iPrev hne_idx)
        · push Not at h; exact hang_ff _ (hmem_F' r h.1) _ (hmem_F'_next r h.2)
    rw [two_pi_eq_uRad] at hsub
    have hgtR : (360000 : ℝ) < 2 * (m0 : ℝ) + ((m - 1 : Nat) : ℝ) * (m1 : ℝ) := by exact_mod_cast hgt360
    nlinarith [uRad_pos]
  · have hle' : hi ≤ v0 := (leN_true_iff _ _).mp hle
    have hempty : S.filter (fun j => cell j < hi) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j hj; have := (hS_cell j hj).1; omega
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
lemma chkThreshList_sound {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    {p0 : Fin 15} {i0 v0 : Nat} (hi0 : i0 < 54) (hv0 : v0 < 54)
    {S : Finset (Fin 15)} (hp0_notin : p0 ∉ S)
    {cell : Fin 15 → Nat}
    (hp0_cell : (g1 i0 : ℝ) / 1000000 ≤ ‖p p0‖ ∧ ‖p p0‖ ≤ (g1 (i0 + 1) : ℝ) / 1000000)
    (hS_cell : ∀ j ∈ S, v0 ≤ cell j ∧ cell j < 54 ∧
      (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ ≤ (g1 (cell j + 1) : ℝ) / 1000000) :
    ∀ (m : Nat) (ts : List (Nat × Nat × Nat)), 2 ≤ m →
      chkThreshList i0 v0 m ts = true →
      ∀ (idx : Nat) (hidx : idx < ts.length),
        (S.filter (fun j => cell j < ts[idx].1)).card ≤ m + idx - 1 := by
  intro m ts
  induction ts generalizing m with
  | nil => intro _ _ idx hidx; simp at hidx
  | cons t rest ih =>
    intro hm hchk idx hidx
    simp only [chkThreshList, Bool.and_eq_true] at hchk
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      by_cases ht54 : t.1 ≤ 54
      · exact chkThresh1_sound hp hi0 ht54 hm hp0_notin hp0_cell hS_cell hchk.1
      · have hch54 : chkThresh1 i0 v0 m (54, t.2.1, t.2.2) = true := by
          have ht_gt : v0 < t.1 := by omega
          unfold chkThresh1 at hchk ⊢; dsimp only [] at hchk ⊢
          rw [(leN_false_iff _ _).mpr ht_gt] at hchk; rw [(leN_false_iff _ _).mpr hv0]
          simp only [Bool.and_eq_true] at hchk ⊢
          refine ⟨hchk.1.1, ?_⟩
          have hloop : ∀ (f : Nat → Bool) (n : Nat), (∀ d < n, f d = true) → chkLoop n f = true := by
            intro f n; induction n with
            | zero => intro _; rfl
            | succ n' ihn => intro hall; simp [chkLoop, hall n' (by omega), ihn (fun d hd => hall d (by omega))]
          apply hloop; intro d hd
          have hd' : d < 54 - v0 := by simpa using hd
          have hca := chkRange_true hchk.1.2 (v0 + d) (by omega) (by omega)
          simp only [Bool.and_eq_true] at hca ⊢
          refine ⟨hca.1, hloop _ _ (fun d2 hd2 => by
            have hd2' : d2 < 54 - (v0 + d) := by simpa using hd2
            exact chkRange_true hca.2 (v0 + d + d2) (by omega) (by omega))⟩
        have h1 := chkThresh1_sound hp hi0 le_rfl hm hp0_notin hp0_cell hS_cell hch54
        have heq_flt : S.filter (fun j => cell j < t.1) = S.filter (fun j => cell j < 54) := by
          ext j; simp only [Finset.mem_filter]; constructor
          · intro ⟨hj, _⟩; exact ⟨hj, (hS_cell j hj).2.1⟩
          · intro ⟨hj, h54⟩; exact ⟨hj, by omega⟩
        rwa [heq_flt]
    | succ r =>
      simp only [List.getElem_cons_succ]
      have h1 := ih (m + 1) (by omega) hchk.2 r (by simp at hidx; omega)
      rwa [show m + 1 + r - 1 = m + (r + 1) - 1 by omega] at h1
lemma sum_penAt_le_weighted {S : Finset (Fin 15)} {cell : Fin 15 → Nat} :
    ∀ (m1 : Nat) (ts : List (Nat × Nat × Nat)) (ps : List Nat),
      ts.length = ps.length →
      (∀ (idx : Nat) (hidx : idx < ts.length), (S.filter (fun j => cell j < ts[idx].1)).card ≤ m1 + idx) →
      ∑ j ∈ S, penAt (cell j) ts ps ≤ sumWeightedP m1 ps := by
  intro m1 ts
  induction ts generalizing m1 with
  | nil => intro ps hlen _; cases ps <;> simp_all [penAt, sumWeightedP]
  | cons t rest ih =>
    intro ps hlen hcnt
    cases ps with
    | nil => simp at hlen
    | cons pv prest =>
      simp only [penAt, sumWeightedP, nat_add_eq, nat_mul_eq]
      rw [Finset.sum_add_distrib]
      have hhead : (∑ j ∈ S, match ltN (cell j) t.1 with | true => pv | false => 0) ≤ m1 * pv := by
        have h1 : ∀ j, (match ltN (cell j) t.1 with | true => pv | false => 0) = if cell j < t.1 then pv else 0 := by
          intro j; cases h : ltN (cell j) t.1
          · simp [not_lt.mpr ((ltN_false_iff _ _).mp h)]
          · simp [(ltN_true_iff _ _).mp h]
        simp_rw [h1]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have h0 := hcnt 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        exact Nat.mul_le_mul_right pv h0
      have htail := ih (m1 + 1) prest (by simp at hlen; exact hlen) (fun idx hidx => by
        have hi := hcnt (idx + 1) (by simp; exact hidx)
        simp only [List.getElem_cons_succ] at hi
        rwa [show m1 + (idx + 1) = m1 + 1 + idx by omega] at hi)
      exact Nat.add_le_add hhead htail
lemma inner_path_gap_le_two_pi {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    {p0 : Fin 15} (hp0 : p0 ∈ innerSet p) (hk5 : 5 ≤ (innerSet p).card)
    (hnz : ∀ i ∈ innerSet p, p i ≠ 0) :
    ∃ (q : Fin ((innerSet p).card - 1) → Fin 15),
      Function.Injective q ∧
      (∀ r, q r ∈ (innerSet p).erase p0) ∧
      (∀ f : Fin 15 → ℝ, ∑ r, f (q r) = ∑ j ∈ (innerSet p).erase p0, f j) ∧
      max (ang ‖p (q ⟨(innerSet p).card - 2, by omega⟩)‖ ‖p (q ⟨0, by omega⟩)‖)
          (ang ‖p p0‖ ‖p (q ⟨(innerSet p).card - 2, by omega⟩)‖ + ang ‖p p0‖ ‖p (q ⟨0, by omega⟩)‖)
      + ∑ r : Fin ((innerSet p).card - 2),
          ang ‖p (q ⟨r.1, by omega⟩)‖ ‖p (q ⟨r.1 + 1, by omega⟩)‖ ≤ 2 * Real.pi := by
  set k := (innerSet p).card
  set L := sortedList p (innerSet p)
  have hLlen : L.length = k := sortedList_length p (innerSet p)
  have hLnd : L.Nodup := sortedList_nodup p (innerSet p)
  have hLsort : L.Pairwise (fun a b => polarAngle (p a) ≤ polarAngle (p b)) := sortedList_pairwise p (innerSet p)
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ((sortedList_mem p (innerSet p)).mpr hp0)
  change idx < L.length at hidx_lt
  change L[idx]'hidx_lt = p0 at hidx_eq
  have hidx_k : idx < k := by rw [← hLlen]; exact hidx_lt
  let q : Fin (k - 1) → Fin 15 := fun r => L[(idx + 1 + r.1) % k]'(by rw [hLlen]; exact Nat.mod_lt _ (by omega))
  have hq_inj : Function.Injective q := fun r1 r2 heq => by
    have hfin := (List.Nodup.getElem_inj_iff hLnd).mp heq
    have hmod1 : (idx + 1 + r1.1) % k = (idx + 1 + r2.1) % k := hfin
    ext
    have hlt1 : idx + 1 + r1.1 < k ∨ k ≤ idx + 1 + r1.1 := lt_or_ge _ _
    have hlt2 : idx + 1 + r2.1 < k ∨ k ≤ idx + 1 + r2.1 := lt_or_ge _ _
    rcases hlt1 with h1 | h1 <;> rcases hlt2 with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod1; omega
    · rw [Nat.mod_eq_of_lt h1, show idx + 1 + r2.1 = (idx + 1 + r2.1 - k) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show idx + 1 + r2.1 - k < k by omega)] at hmod1; omega
    · rw [show idx + 1 + r1.1 = (idx + 1 + r1.1 - k) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show idx + 1 + r1.1 - k < k by omega), Nat.mod_eq_of_lt h2] at hmod1; omega
    · rw [show idx + 1 + r1.1 = (idx + 1 + r1.1 - k) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show idx + 1 + r1.1 - k < k by omega), show idx + 1 + r2.1 = (idx + 1 + r2.1 - k) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show idx + 1 + r2.1 - k < k by omega)] at hmod1; omega
  have hq_mem : ∀ r : Fin (k - 1), q r ∈ (innerSet p).erase p0 := fun r =>
    Finset.mem_erase.mpr ⟨fun heq => by
      have hfin : (idx + 1 + r.1) % k = idx := (List.Nodup.getElem_inj_iff hLnd).mp (heq.trans hidx_eq.symm)
      by_cases h1 : idx + 1 + r.1 < k
      · rw [Nat.mod_eq_of_lt h1] at hfin; omega
      · rw [show idx + 1 + r.1 = (idx + 1 + r.1 - k) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show idx + 1 + r.1 - k < k by omega)] at hfin; omega,
      (sortedList_mem p (innerSet p)).mp (List.getElem_mem _)⟩
  have hq_sum : ∀ f : Fin 15 → ℝ, ∑ r : Fin (k - 1), f (q r) = ∑ j ∈ (innerSet p).erase p0, f j := fun f => by
    have himg : Finset.univ.image q = (innerSet p).erase p0 :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hq_mem r)
        (by rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hp0])
    rw [← himg, Finset.sum_image (fun a _ b _ h => hq_inj h)]
  have hgap_at : ∀ r : Fin L.length,
      ang ‖p (L[r.1])‖ ‖p (cycNext L r)‖ ≤ cycGap p L r :=
    fun r => ang_le_cycGap p L hLsort hLnd (by omega)
      (fun a ha => hnz a ((sortedList_mem p (innerSet p)).mp ha)) hp.2.2.2 r
  have hsum_gap : ∑ t : Fin k, cycGap p L ⟨(idx + t.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ = 2 * Real.pi := by
    let σ : Fin k ≃ Fin L.length :=
      { toFun := fun t => ⟨(idx + t.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩
        invFun := fun t => ⟨(t.1 + k - idx) % k, Nat.mod_lt _ (by omega)⟩
        left_inv := fun t => by
          ext; dsimp only []
          by_cases hlt : idx + t.1 < k
          · rw [Nat.mod_eq_of_lt hlt, show idx + t.1 + k - idx = t.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
          · rw [show idx + t.1 = (idx + t.1 - k) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show idx + t.1 - k < k by omega),
              show idx + t.1 - k + k - idx = t.1 by omega, Nat.mod_eq_of_lt t.2]
        right_inv := fun t => by
          ext; dsimp only []
          have ht_k : t.1 < k := hLlen ▸ t.2
          by_cases hlt : idx ≤ t.1
          · rw [show t.1 + k - idx = (t.1 - idx) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show t.1 - idx < k by omega),
              show idx + (t.1 - idx) = t.1 by omega, Nat.mod_eq_of_lt ht_k]
          · rw [Nat.mod_eq_of_lt (show t.1 + k - idx < k by omega),
              show idx + (t.1 + k - idx) = t.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ht_k] }
    exact (Fintype.sum_equiv σ _ (fun t => cycGap p L t) (fun _ => rfl)).trans (sum_cycGap_eq_two_pi p L (by omega))
  have hsplit : ∑ t : Fin k, cycGap p L ⟨(idx + t.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩
      = cycGap p L ⟨idx, hidx_lt⟩
        + cycGap p L ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩
        + ∑ r : Fin (k - 2), cycGap p L ⟨(idx + 1 + r.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ := by
    let g : Nat → ℝ := fun t => cycGap p L ⟨(idx + t) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩
    have h1 : (∑ t : Fin k, cycGap p L ⟨(idx + t.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩)
        = ∑ t ∈ Finset.range k, g t := Fin.sum_univ_eq_sum_range g k
    have hrange : ∑ t ∈ Finset.range k, g t = g 0 + g ((k - 2) + 1) + ∑ x ∈ Finset.range (k - 2), g (x + 1) := by
      have hsub : ∑ t ∈ Finset.range ((k - 2) + 1 + 1), g t = g 0 + g ((k - 2) + 1) + ∑ x ∈ Finset.range (k - 2), g (x + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring
      have hk_eq : (k - 2) + 1 + 1 = k := by omega
      rwa [hk_eq] at hsub
    rw [h1, hrange]
    have hidx0 : (idx + 0) % k = idx := by rw [Nat.add_zero, Nat.mod_eq_of_lt hidx_k]
    have hshift : ∑ x ∈ Finset.range (k - 2), g (x + 1) =
        ∑ r : Fin (k - 2), cycGap p L ⟨(idx + 1 + r.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ := by
      rw [Fin.sum_univ_eq_sum_range (fun x => cycGap p L ⟨(idx + 1 + x) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩)]
      exact Finset.sum_congr rfl fun x _ => by simp only [g, show idx + (x + 1) = idx + 1 + x by omega]
    have hg0 : g 0 = cycGap p L ⟨idx, hidx_lt⟩ := by simp only [g, hidx0]
    have hgl : g ((k - 2) + 1) = cycGap p L ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ := by
      simp only [g, show (k - 2) + 1 = k - 1 by omega]
    rw [hg0, hgl, hshift]
  have hmod_step : ∀ a : Nat, ((idx + a) % k + 1) % k = (idx + a + 1) % k := fun a => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hnx_idx : cycNext L ⟨idx, hidx_lt⟩ = q ⟨0, by omega⟩ := by
    simp only [cycNext, q, hLlen, Nat.add_zero]
  have hnx_last : cycNext L ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ = p0 := by
    have hm : ((idx + (k - 1)) % k + 1) % k = idx := by
      rw [hmod_step, show idx + (k - 1) + 1 = idx + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hidx_k]
    simp only [cycNext, hLlen, hm, hidx_eq]
  have hql_eq : L[(idx + (k - 1)) % k]'(by rw [hLlen]; exact Nat.mod_lt _ (by omega)) = q ⟨k - 2, by omega⟩ := by
    simp only [q, show idx + 1 + (k - 2) = idx + (k - 1) by omega]
  have hg_p0_q0 : ang ‖p p0‖ ‖p (q ⟨0, by omega⟩)‖ ≤ cycGap p L ⟨idx, hidx_lt⟩ := by
    have h := hgap_at ⟨idx, hidx_lt⟩; rw [hidx_eq, hnx_idx] at h; exact h
  have hg_ql_p0 : ang ‖p (q ⟨k - 2, by omega⟩)‖ ‖p p0‖
      ≤ cycGap p L ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ := by
    have h := hgap_at ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩
    rw [hql_eq, hnx_last] at h; exact h
  have hg_chord : ang ‖p (q ⟨k - 2, by omega⟩)‖ ‖p (q ⟨0, by omega⟩)‖
      ≤ cycGap p L ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ + cycGap p L ⟨idx, hidx_lt⟩ := by
    have hnn : 0 ≤ cycGap p L ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ + cycGap p L ⟨idx, hidx_lt⟩ := by
      linarith [ang_nonneg ‖p (q ⟨k - 2, by omega⟩)‖ ‖p p0‖, ang_nonneg ‖p p0‖ ‖p (q ⟨0, by omega⟩)‖]
    have hne : q ⟨k - 2, by omega⟩ ≠ q ⟨0, by omega⟩ := fun h => by
      have hv := congrArg Fin.val (hq_inj h); simp at hv; omega
    apply ang_le_gap (hnz _ (Finset.mem_of_mem_erase (hq_mem _)))
      (hnz _ (Finset.mem_of_mem_erase (hq_mem _))) (hp.2.2.2 _ _ hne) hnn
    have hcyc_mod : ∀ i : Fin L.length, ∃ c : ℤ,
        cycGap p L i = polarAngle (p (cycNext L i)) - polarAngle (p (L[i.1])) + c * (2 * Real.pi) := fun i => by
      unfold cycGap cycNext; split_ifs with hlt
      · simp only [Nat.mod_eq_of_lt hlt]; exact ⟨0, by ring⟩
      · have hmod : (i.1 + 1) % L.length = 0 := by rw [show i.1 + 1 = L.length by omega, Nat.mod_self]
        simp only [hmod]; exact ⟨1, by push_cast; ring⟩
    obtain ⟨c1, hc1⟩ := hcyc_mod ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩
    obtain ⟨c2, hc2⟩ := hcyc_mod ⟨idx, hidx_lt⟩
    rw [hnx_last, hql_eq] at hc1; rw [hnx_idx, hidx_eq] at hc2
    rw [show cycGap p L ⟨(idx + (k - 1)) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ + cycGap p L ⟨idx, hidx_lt⟩
      = (polarAngle (p (q ⟨0, by omega⟩)) - polarAngle (p (q ⟨k - 2, by omega⟩))) + ((c1 + c2 : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; linarith, Real.cos_add_int_mul_two_pi]
  have hmid_le : ∑ r : Fin (k - 2), ang ‖p (q ⟨r.1, by omega⟩)‖ ‖p (q ⟨r.1 + 1, by omega⟩)‖
      ≤ ∑ r : Fin (k - 2), cycGap p L ⟨(idx + 1 + r.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ :=
    Finset.sum_le_sum fun r _ => by
      have hm : ((idx + 1 + r.1) % k + 1) % k = (idx + 1 + (r.1 + 1)) % k := by
        rw [show idx + 1 + r.1 = idx + (1 + r.1) by omega, hmod_step]; congr 1; omega
      have hnx : cycNext L ⟨(idx + 1 + r.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩ = q ⟨r.1 + 1, by omega⟩ := by
        simp only [cycNext, q, hLlen, hm]
      have h := hgap_at ⟨(idx + 1 + r.1) % k, by rw [hLlen]; exact Nat.mod_lt _ (by omega)⟩
      rw [hnx] at h; exact h
  refine ⟨q, hq_inj, hq_mem, hq_sum, ?_⟩
  rw [ang_symm ‖p p0‖ ‖p (q ⟨k - 2, by omega⟩)‖]
  have := max_le hg_chord (show ang ‖p (q ⟨k - 2, by omega⟩)‖ ‖p p0‖ + ang ‖p p0‖ ‖p (q ⟨0, by omega⟩)‖ ≤ _ by linarith)
  linarith
lemma chkC1_pot_core {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    {k iMax i0 v0 num cE cIs cGs penUB : Nat}
    (hk5 : 5 ≤ k) (hk_eq : (innerSet p).card = k) (hi0_54 : i0 < 54)
    (hnum1 : 1 ≤ num) (hnum19 : num ≤ 19)
    {p0 : Fin 15} (hp0 : p0 ∈ innerSet p)
    {cell : Fin 15 → Nat}
    (hp0_cell : (g1 i0 : ℝ) / 1000000 ≤ ‖p p0‖ ∧ ‖p p0‖ ≤ (g1 (i0 + 1) : ℝ) / 1000000)
    (hS_cell : ∀ j ∈ (innerSet p).erase p0, v0 ≤ cell j ∧ cell j < iMax ∧ cell j < 54 ∧
      (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ ≤ (g1 (cell j + 1) : ℝ) / 1000000)
    (hB_g1 : ((15 - k : Nat) : ℝ) * (A_OO : ℝ) + (b1 i0 : ℝ) + ∑ j ∈ (innerSet p).erase p0, (b1 (cell j) : ℝ) ≤ 360000)
    {vF aF : Nat → ℝ}
    (hvF_sum : ∑ j ∈ (innerSet p).erase p0, vF (cell j) ≤ ((20 - num : Nat) : ℝ) * (∑ j ∈ (innerSet p).erase p0, (b1 (cell j) : ℝ)) + (penUB : ℝ))
    (hint_at : ∀ c, v0 ≤ c → c < iMax → (cIs : ℝ) + 2 * aF c ≤ vF c + (SH1 : ℝ))
    (hpair_ord : ∀ x y, v0 ≤ x → x ≤ y → y < iMax →
      (cE : ℝ) ≤ (num : ℝ) * (ang1 x y : ℝ) + aF x + aF y ∧
      (cGs : ℝ) + aF x + aF y ≤ (num : ℝ) * ((max (ang1 x y) (ang1 i0 x + ang1 i0 y) : Nat) : ℝ) + vF x + vF y + 2 * (SH1 : ℝ))
    (hgt : 7200000 + penUB + (k - 1) * SH1 <
      (20 - num) * ((15 - k) * A_OO + b1 i0) + (k - 2) * cE + (k - 3) * cIs + cGs) : False := by
  set S := (innerSet p).erase p0
  set w := 20 - num
  have hpos_g1 : ∀ c < 54, (0 : ℝ) < (g1 c : ℝ) / 1000000 := fun c hc => by
    have : 200000 ≤ g1 c := by rw [← grid_ends.1]; exact g1_mono (Nat.zero_le c) (by omega)
    have hR : (200000 : ℝ) ≤ (g1 c : ℝ) := by exact_mod_cast this
    linarith
  have hnz : ∀ j ∈ innerSet p, p j ≠ 0 := fun j hj => by
    by_cases heq : j = p0
    · subst heq; exact norm_pos_iff.mp (lt_of_lt_of_le (hpos_g1 i0 hi0_54) hp0_cell.1)
    · have h1 := hS_cell j (Finset.mem_erase.mpr ⟨heq, hj⟩)
      exact norm_pos_iff.mp (lt_of_lt_of_le (hpos_g1 (cell j) h1.2.2.1) h1.2.2.2.1)
  obtain ⟨q, _, hq_mem, hq_sum, hpath⟩ := inner_path_gap_le_two_pi hp hp0 (by omega) hnz
  have h_path_u :
      ((max (ang1 (cell (q ⟨(innerSet p).card - 2, by omega⟩)) (cell (q ⟨0, by omega⟩)))
        (ang1 i0 (cell (q ⟨(innerSet p).card - 2, by omega⟩)) + ang1 i0 (cell (q ⟨0, by omega⟩))) : Nat) : ℝ)
      + ∑ r : Fin ((innerSet p).card - 2),
          (ang1 (cell (q ⟨r.1, by omega⟩)) (cell (q ⟨r.1 + 1, by omega⟩)) : ℝ) ≤ 360000 := by
    have h1 : ∀ a ∈ S, ∀ b ∈ S, (ang1 (cell a) (cell b) : ℝ) * uRad ≤ ang ‖p a‖ ‖p b‖ := fun a ha b hb =>
      ang1_sound (hS_cell a ha).2.2.1 (hS_cell b hb).2.2.1
        (lt_of_lt_of_le (hpos_g1 _ (hS_cell a ha).2.2.1) (hS_cell a ha).2.2.2.1)
        (lt_of_lt_of_le (hpos_g1 _ (hS_cell b hb).2.2.1) (hS_cell b hb).2.2.2.1)
        (hS_cell a ha).2.2.2.1 (hS_cell a ha).2.2.2.2 (hS_cell b hb).2.2.2.1 (hS_cell b hb).2.2.2.2
    have h2 : ∀ a ∈ S, (ang1 i0 (cell a) : ℝ) * uRad ≤ ang ‖p p0‖ ‖p a‖ := fun a ha =>
      ang1_sound hi0_54 (hS_cell a ha).2.2.1
        (lt_of_lt_of_le (hpos_g1 _ hi0_54) hp0_cell.1)
        (lt_of_lt_of_le (hpos_g1 _ (hS_cell a ha).2.2.1) (hS_cell a ha).2.2.2.1)
        hp0_cell.1 hp0_cell.2 (hS_cell a ha).2.2.2.1 (hS_cell a ha).2.2.2.2
    have hmax_le : ((max (ang1 (cell (q ⟨(innerSet p).card - 2, by omega⟩)) (cell (q ⟨0, by omega⟩)))
          (ang1 i0 (cell (q ⟨(innerSet p).card - 2, by omega⟩)) + ang1 i0 (cell (q ⟨0, by omega⟩))) : Nat) : ℝ) * uRad
        ≤ max (ang ‖p (q ⟨(innerSet p).card - 2, by omega⟩)‖ ‖p (q ⟨0, by omega⟩)‖)
            (ang ‖p p0‖ ‖p (q ⟨(innerSet p).card - 2, by omega⟩)‖ + ang ‖p p0‖ ‖p (q ⟨0, by omega⟩)‖) := by
      rw [Nat.cast_max, max_mul_of_nonneg _ _ uRad_pos.le]
      apply max_le_max (h1 _ (hq_mem _) _ (hq_mem _))
      rw [Nat.cast_add, add_mul]; linarith [h2 _ (hq_mem ⟨(innerSet p).card - 2, by omega⟩), h2 _ (hq_mem ⟨0, by omega⟩)]
    have hsum_le : (∑ r : Fin ((innerSet p).card - 2),
          (ang1 (cell (q ⟨r.1, by omega⟩)) (cell (q ⟨r.1 + 1, by omega⟩)) : ℝ)) * uRad
        ≤ ∑ r : Fin ((innerSet p).card - 2), ang ‖p (q ⟨r.1, by omega⟩)‖ ‖p (q ⟨r.1 + 1, by omega⟩)‖ := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun r _ => h1 _ (hq_mem _) _ (hq_mem _)
    rw [two_pi_eq_uRad] at hpath; nlinarith [uRad_pos]
  have hpair_at : ∀ a b, v0 ≤ a → a < iMax → v0 ≤ b → b < iMax →
      (cE : ℝ) ≤ (num : ℝ) * (ang1 a b : ℝ) + aF a + aF b ∧
      (cGs : ℝ) + aF a + aF b ≤ (num : ℝ) * ((max (ang1 a b) (ang1 i0 a + ang1 i0 b) : Nat) : ℝ) + vF a + vF b + 2 * (SH1 : ℝ) := by
    intro a b ha1 ha2 hb1 hb2
    rcases le_total a b with hab | hba
    · exact hpair_ord a b ha1 hab hb2
    · have ⟨h1, h2⟩ := hpair_ord b a hb1 hba ha2
      rw [ang1_symm b a] at h1 h2; rw [add_comm (ang1 i0 b)] at h2; exact ⟨by linarith, by linarith⟩
  have htele : ∑ r : Fin ((innerSet p).card - 1), vF (cell (q r))
      = (vF (cell (q ⟨(innerSet p).card - 2, by omega⟩)) - aF (cell (q ⟨(innerSet p).card - 2, by omega⟩)))
        + (vF (cell (q ⟨0, by omega⟩)) - aF (cell (q ⟨0, by omega⟩)))
        + ∑ r : Fin ((innerSet p).card - 2), (aF (cell (q ⟨r.1, by omega⟩)) + aF (cell (q ⟨r.1 + 1, by omega⟩)))
        + ∑ r : Fin ((innerSet p).card - 3), (vF (cell (q ⟨r.1 + 1, by omega⟩)) - 2 * aF (cell (q ⟨r.1 + 1, by omega⟩))) := by
    let m := (innerSet p).card - 1
    let fv : Nat → ℝ := fun r => if hr : r < m then vF (cell (q ⟨r, hr⟩)) else 0
    let fa : Nat → ℝ := fun r => if hr : r < m then aF (cell (q ⟨r, hr⟩)) else 0
    have h1 : ∑ r : Fin m, vF (cell (q r)) = fv 0 + fv (m - 1) + ∑ r ∈ Finset.range (m - 2), fv (r + 1) := by
      have hconv : ∑ r : Fin m, vF (cell (q r)) = ∑ r ∈ Finset.range m, fv r := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ => by simp [fv, r.2]
      have hr : ∑ r ∈ Finset.range m, fv r = fv 0 + fv ((m - 2) + 1) + ∑ r ∈ Finset.range (m - 2), fv (r + 1) := by
        have hsub : ∑ r ∈ Finset.range ((m - 2) + 1 + 1), fv r = fv 0 + fv ((m - 2) + 1) + ∑ r ∈ Finset.range (m - 2), fv (r + 1) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring
        have hm2 : (m - 2) + 1 + 1 = m := by omega
        rwa [hm2] at hsub
      rw [hconv, hr, show (m - 2) + 1 = m - 1 by omega]
    have h2 : ∑ r : Fin ((innerSet p).card - 2), (aF (cell (q ⟨r.1, by omega⟩)) + aF (cell (q ⟨r.1 + 1, by omega⟩)))
        = fa 0 + fa (m - 1) + 2 * ∑ r ∈ Finset.range (m - 2), fa (r + 1) := by
      have hconv : ∑ r : Fin ((innerSet p).card - 2), (aF (cell (q ⟨r.1, by omega⟩)) + aF (cell (q ⟨r.1 + 1, by omega⟩)))
          = ∑ r ∈ Finset.range ((innerSet p).card - 2), (fa r + fa (r + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ => by
          have hr1 : r.1 < m := by omega
          have hr2 : r.1 + 1 < m := by omega
          simp [fa, hr1, hr2]
      rw [hconv, show (innerSet p).card - 2 = m - 1 by omega, Finset.sum_add_distrib]
      have hs1 : ∑ r ∈ Finset.range (m - 1), fa r = fa 0 + ∑ r ∈ Finset.range (m - 2), fa (r + 1) := by
        rw [show m - 1 = (m - 2) + 1 by omega, Finset.sum_range_succ']; ring
      have hs2 : ∑ r ∈ Finset.range (m - 1), fa (r + 1) = (∑ r ∈ Finset.range (m - 2), fa (r + 1)) + fa (m - 1) := by
        rw [show m - 1 = (m - 2) + 1 by omega, Finset.sum_range_succ, show m - 2 + 1 = m - 1 by omega]
      rw [hs1, hs2]; ring
    have h3 : ∑ r : Fin ((innerSet p).card - 3), (vF (cell (q ⟨r.1 + 1, by omega⟩)) - 2 * aF (cell (q ⟨r.1 + 1, by omega⟩)))
        = (∑ r ∈ Finset.range (m - 2), fv (r + 1)) - 2 * (∑ r ∈ Finset.range (m - 2), fa (r + 1)) := by
      have hconv : ∑ r : Fin ((innerSet p).card - 3), (vF (cell (q ⟨r.1 + 1, by omega⟩)) - 2 * aF (cell (q ⟨r.1 + 1, by omega⟩)))
          = ∑ r ∈ Finset.range ((innerSet p).card - 3), (fv (r + 1) - 2 * fa (r + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ => by
          have hr1 : r.1 + 1 < m := by omega
          simp [fv, fa, hr1]
      rw [hconv, show (innerSet p).card - 3 = m - 2 by omega, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfv0 : fv 0 = vF (cell (q ⟨0, by omega⟩)) := by simp [fv, show 0 < m by omega]
    have hfa0 : fa 0 = aF (cell (q ⟨0, by omega⟩)) := by simp [fa, show 0 < m by omega]
    have hm_eq : (⟨m - 1, by omega⟩ : Fin m) = ⟨(innerSet p).card - 2, by omega⟩ := by ext; simp [m]; omega
    have hfvl : fv (m - 1) = vF (cell (q ⟨(innerSet p).card - 2, by omega⟩)) := by
      simp [fv, show m - 1 < m by omega, hm_eq]
    have hfal : fa (m - 1) = aF (cell (q ⟨(innerSet p).card - 2, by omega⟩)) := by
      simp [fa, show m - 1 < m by omega, hm_eq]
    rw [h1, h2, h3, hfv0, hfa0, hfvl, hfal]; ring
  have hsum_vF : ∑ r : Fin ((innerSet p).card - 1), vF (cell (q r))
      ≤ (w : ℝ) * (∑ j ∈ S, (b1 (cell j) : ℝ)) + (penUB : ℝ) := by
    rw [hq_sum (fun j => vF (cell j))]; exact hvF_sum
  have hgap_b := (hpair_at (cell (q ⟨(innerSet p).card - 2, by omega⟩)) (cell (q ⟨0, by omega⟩))
    (hS_cell _ (hq_mem _)).1 (hS_cell _ (hq_mem _)).2.1 (hS_cell _ (hq_mem _)).1 (hS_cell _ (hq_mem _)).2.1).2
  have hedge_b : ((k - 2 : Nat) : ℝ) * (cE : ℝ) ≤
      (num : ℝ) * (∑ r : Fin ((innerSet p).card - 2), (ang1 (cell (q ⟨r.1, by omega⟩)) (cell (q ⟨r.1 + 1, by omega⟩)) : ℝ))
      + ∑ r : Fin ((innerSet p).card - 2), (aF (cell (q ⟨r.1, by omega⟩)) + aF (cell (q ⟨r.1 + 1, by omega⟩))) := by
    calc ((k - 2 : Nat) : ℝ) * (cE : ℝ) = ∑ _r : Fin ((innerSet p).card - 2), (cE : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk_eq, nsmul_eq_mul]
      _ ≤ ∑ r : Fin ((innerSet p).card - 2),
          ((num : ℝ) * (ang1 (cell (q ⟨r.1, by omega⟩)) (cell (q ⟨r.1 + 1, by omega⟩)) : ℝ)
            + (aF (cell (q ⟨r.1, by omega⟩)) + aF (cell (q ⟨r.1 + 1, by omega⟩)))) :=
        Finset.sum_le_sum fun r _ => by
          have ha := hS_cell _ (hq_mem ⟨r.1, by omega⟩)
          have hb := hS_cell _ (hq_mem ⟨r.1 + 1, by omega⟩)
          linarith [(hpair_at _ _ ha.1 ha.2.1 hb.1 hb.2.1).1]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hint_b : ((k - 3 : Nat) : ℝ) * ((cIs : ℝ) - (SH1 : ℝ)) ≤
      ∑ r : Fin ((innerSet p).card - 3), (vF (cell (q ⟨r.1 + 1, by omega⟩)) - 2 * aF (cell (q ⟨r.1 + 1, by omega⟩))) := by
    calc ((k - 3 : Nat) : ℝ) * ((cIs : ℝ) - (SH1 : ℝ))
        = ∑ _r : Fin ((innerSet p).card - 3), ((cIs : ℝ) - (SH1 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk_eq, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ => by
          linarith [hint_at (cell (q ⟨r.1 + 1, by omega⟩)) (hS_cell _ (hq_mem _)).1 (hS_cell _ (hq_mem _)).2.1]
  have hcomb_ub : (num : ℝ) * 360000 + (w : ℝ) * 360000 = 7200000 := by
    have : (num : ℝ) + (w : ℝ) = 20 := by exact_mod_cast (show num + w = 20 by omega)
    linarith
  have hcomb_sh : ((k - 3 : Nat) : ℝ) * (SH1 : ℝ) + 2 * (SH1 : ℝ) = ((k - 1 : Nat) : ℝ) * (SH1 : ℝ) := by
    have : ((k - 3 : Nat) : ℝ) + 2 = ((k - 1 : Nat) : ℝ) := by exact_mod_cast (show k - 3 + 2 = k - 1 by omega)
    nlinarith
  have hnum_nn : (0 : ℝ) ≤ (num : ℝ) := Nat.cast_nonneg _
  have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
  have hgtR : (7200000 : ℝ) + (penUB : ℝ) + ((k - 1 : Nat) : ℝ) * (SH1 : ℝ)
      < (w : ℝ) * (((15 - k : Nat) : ℝ) * (A_OO : ℝ) + (b1 i0 : ℝ))
        + ((k - 2 : Nat) : ℝ) * (cE : ℝ) + ((k - 3 : Nat) : ℝ) * (cIs : ℝ) + (cGs : ℝ) := by exact_mod_cast hgt
  nlinarith
lemma chkC1_sound {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    {k iMax i0 : Nat} (hk5 : 5 ≤ k) (hk_eq : (innerSet p).card = k) (hiMax : iMax ≤ 54)
    {p0 : Fin 15} (hp0 : p0 ∈ innerSet p) (hp0_min : ∀ j ∈ innerSet p, ‖p p0‖ ≤ ‖p j‖)
    {cell : Fin 15 → Nat}
    (hcell_all : ∀ j ∈ innerSet p, cell j < iMax ∧
      (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ < (g1 (cell j + 1) : ℝ) / 1000000)
    (hi0_eq : cell p0 = i0) {c : C1} (hchk : chkC1 k iMax i0 c = true) : False := by
  have hi0_lt : i0 < iMax := hi0_eq ▸ (hcell_all p0 hp0).1
  have hi0_54 : i0 < 54 := by omega
  have ho_eq : (outerSet p).card = 15 - k := by have := card_inner_add_outer p; omega
  set S := (innerSet p).erase p0
  have hScard : S.card = k - 1 := by rw [Finset.card_erase_of_mem hp0, hk_eq]
  set v0 := firstValid1 i0 iMax
  have hS_v0 : ∀ j ∈ S, v0 ≤ cell j := fun j hj => by
    have ⟨hne, hjI⟩ := Finset.mem_erase.mp hj
    have hci_le : i0 ≤ cell j := hi0_eq ▸ cell_le_of_le (n := 54) (g := g1)
      (fun t ht => (p1_tbl_row ht).1) (by have := (hcell_all p0 hp0).1; omega)
      (by have := (hcell_all j hjI).1; omega) (hp0_min j hjI)
      (hcell_all p0 hp0).2.1 (hcell_all j hjI).2.2
    have hsum2 : 2000000 < g1 (cell j + 1) + g1 (i0 + 1) := by
      have hR : (2000000 : ℝ) < (g1 (cell j + 1) : ℝ) + (g1 (i0 + 1) : ℝ) := by
        linarith [norm_add_ge_two hp hne, (hcell_all j hjI).2.2, hi0_eq ▸ (hcell_all p0 hp0).2.2]
      exact_mod_cast hR
    exact firstValid1Go_le (iMax - i0) i0 i0 (cell j) hci_le hsum2
  have hS_cell : ∀ j ∈ S, v0 ≤ cell j ∧ cell j < 54 ∧
      (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ ≤ (g1 (cell j + 1) : ℝ) / 1000000 :=
    fun j hj => ⟨hS_v0 j hj, by have := (hcell_all j (Finset.mem_of_mem_erase hj)).1; omega,
      (hcell_all j (Finset.mem_of_mem_erase hj)).2.1, (hcell_all j (Finset.mem_of_mem_erase hj)).2.2.le⟩
  have hS_cell' : ∀ j ∈ S, v0 ≤ cell j ∧ cell j < iMax ∧ cell j < 54 ∧
      (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ ≤ (g1 (cell j + 1) : ℝ) / 1000000 :=
    fun j hj => ⟨hS_v0 j hj, (hcell_all j (Finset.mem_of_mem_erase hj)).1, (hS_cell j hj).2⟩
  have hp0_cell : (g1 i0 : ℝ) / 1000000 ≤ ‖p p0‖ ∧ ‖p p0‖ ≤ (g1 (i0 + 1) : ℝ) / 1000000 :=
    hi0_eq ▸ ⟨(hcell_all p0 hp0).2.1, (hcell_all p0 hp0).2.2.le⟩
  have hB_g1 : ((15 - k : Nat) : ℝ) * (A_OO : ℝ) + (b1 i0 : ℝ) + ∑ j ∈ S, (b1 (cell j) : ℝ) ≤ 360000 := by
    have hsubB := subcycle_B_le_two_pi hp
    have hsum_split := Finset.add_sum_erase (innerSet p) (fun j => bFun ‖p j‖) hp0
    have hbp0 : (b1 i0 : ℝ) * uRad ≤ bFun ‖p p0‖ := b1_sound hi0_54 hp0_cell.1 (Finset.mem_filter.mp hp0).2.le
    have hbS : (∑ j ∈ S, (b1 (cell j) : ℝ)) * uRad ≤ ∑ j ∈ S, bFun ‖p j‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj =>
        b1_sound (hS_cell j hj).2.1 (hS_cell j hj).2.2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.le
    rw [ho_eq, ← hsum_split, two_pi_eq_uRad, aOOR] at hsubB; nlinarith [uRad_pos]
  cases c with
  | em =>
    simp only [chkC1, leN_true_iff] at hchk
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h1 := hS_v0 j hj; have h2 := (hcell_all j (Finset.mem_of_mem_erase hj)).1; omega
  | imp m m0 m1 =>
    simp only [chkC1, Bool.and_eq_true, leN_true_iff, nat_sub_eq] at hchk
    rcases hchk with ⟨⟨⟨hm2, hmk⟩, _⟩, hth⟩
    have hcnt := chkThresh1_sound hp hi0_54 hiMax hm2 (Finset.notMem_erase _ _) hp0_cell hS_cell hth
    have hall : S.filter (fun j => cell j < iMax) = S :=
      Finset.filter_true_of_mem (fun j hj => (hcell_all j (Finset.mem_of_mem_erase hj)).1)
    rw [hall, hScard] at hcnt; omega
  | osb ts =>
    simp only [chkC1, Bool.and_eq_true, ltN_true_iff, eqN_true_iff, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hv0lt, htslen⟩, hthl⟩, hall_lt⟩, hgt360⟩
    have hcnt := chkThreshList_sound hp hi0_54 (by omega) (Finset.notMem_erase _ _) hp0_cell hS_cell 2 ts le_rfl hthl
    set LS := S.toList.mergeSort (fun a b => decide (cell a ≤ cell b))
    have hLS_perm : LS.Perm S.toList := List.mergeSort_perm _ _
    have hLS_len : LS.length = k - 1 := by rw [hLS_perm.length_eq, Finset.length_toList, hScard]
    have hLS_nd : LS.Nodup := hLS_perm.nodup_iff.mpr S.nodup_toList
    have hLS_pair : LS.Pairwise (fun a b => cell a ≤ cell b) :=
      (List.pairwise_mergeSort (le := fun a b => decide (cell a ≤ cell b))
        (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) S.toList).imp (fun h => of_decide_eq_true h)
    have hLS_mem : ∀ x ∈ LS, x ∈ S := fun x hx => Finset.mem_toList.mp (hLS_perm.mem_iff.mp hx)
    have hLS_sum : ∑ j ∈ S, b1 (cell j) = (LS.map (fun j => b1 (cell j))).sum := by
      rw [← finset_sum_map_toList]; exact (hLS_perm.map (fun j => b1 (cell j))).sum_eq.symm
    have hidx_lb : ∀ (idx : Nat) (hidx : idx < ts.length), max v0 ts[idx].1 ≤ cell (LS[idx + 1]'(by omega)) := by
      intro idx hidx; apply max_le (hS_v0 _ (hLS_mem _ (List.getElem_mem _)))
      by_contra hlt; push Not at hlt
      let f : Fin (idx + 2) → Fin 15 := fun r => LS[r.1]'(by omega)
      have hfinj : Function.Injective f := fun a b hab =>
        Fin.ext ((List.Nodup.getElem_inj_iff hLS_nd).mp hab)
      have hfsub : Finset.univ.image f ⊆ S.filter (fun j => cell j < ts[idx].1) := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨hLS_mem _ (List.getElem_mem _), ?_⟩
        rcases Nat.eq_or_lt_of_le (show r.1 ≤ idx + 1 by omega) with heq | hrl
        · simp [f, heq, hlt]
        · exact lt_of_le_of_lt ((List.pairwise_iff_getElem.mp hLS_pair) r.1 (idx + 1) (by omega) (by omega) hrl) hlt
      have hcard_ge : idx + 2 ≤ (S.filter (fun j => cell j < ts[idx].1)).card := by
        calc idx + 2 = (Finset.univ.image f).card := by
              rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ _ := Finset.card_le_card hfsub
      have hci : (S.filter (fun j => cell j < ts[idx].1)).card ≤ 2 + idx - 1 := hcnt idx hidx
      omega
    have htail_ge : ∀ (off : Nat) (us : List (Nat × Nat × Nat)) (hlen : off + us.length = LS.length),
        (∀ (idx : Nat) (hidx : idx < us.length), max v0 us[idx].1 ≤ cell (LS[off + idx]'(by omega))) →
        sumOsbB1 v0 us ≤ ((LS.drop off).map (fun j => b1 (cell j))).sum := by
      intro off us; induction us generalizing off with
      | nil => intro _ _; simp [sumOsbB1]
      | cons u urest ih =>
        intro hlen hlb
        have hoff_lt : off < LS.length := by simp at hlen; omega
        rw [List.drop_eq_getElem_cons hoff_lt, List.map_cons, List.sum_cons, sumOsbB1, nat_add_eq, maxN_eq]
        have h0 := hlb 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        have hlen' : off + 1 + urest.length = LS.length := by simp at hlen; omega
        exact Nat.add_le_add
          (b1_mono h0 (hS_cell _ (hLS_mem _ (List.getElem_mem _))).2.1)
          (ih (off + 1) hlen' (fun idx hidx => by
            have hi := hlb (idx + 1) (by simp; exact hidx)
            simp only [List.getElem_cons_succ] at hi
            have heq_el : LS[off + (idx + 1)]'(by omega) = LS[off + 1 + idx]'(by omega) := by congr 1; omega
            rwa [heq_el] at hi))
    have hLS0 : 0 < LS.length := by omega
    have hsum_osb : b1 v0 + sumOsbB1 v0 ts ≤ ∑ j ∈ S, b1 (cell j) := by
      rw [hLS_sum, ← List.drop_zero (l := LS), List.drop_eq_getElem_cons hLS0, List.map_cons, List.sum_cons]
      exact Nat.add_le_add
        (b1_mono (hS_v0 _ (hLS_mem _ (List.getElem_mem _))) (hS_cell _ (hLS_mem _ (List.getElem_mem _))).2.1)
        (htail_ge 1 ts (by omega) (fun idx hidx => by simpa [Nat.add_comm] using hidx_lb idx hidx))
    have hcast : ((b1 v0 + sumOsbB1 v0 ts : Nat) : ℝ) ≤ ∑ j ∈ S, (b1 (cell j) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum_osb
    have hgtR : (360000 : ℝ) < ((15 - k : Nat) : ℝ) * (A_OO : ℝ) + (b1 i0 : ℝ) + (b1 v0 : ℝ) + (sumOsbB1 v0 ts : ℝ) := by
      exact_mod_cast hgt360
    rw [Nat.cast_add] at hcast; linarith
  | sim num cE cIs cGs =>
    simp only [chkC1, Bool.and_eq_true, leN_true_iff, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨hnum1, hnum19⟩, _⟩, ⟨hgt, hrng⟩⟩
    exact chkC1_pot_core hp hk5 hk_eq hi0_54 hnum1 hnum19 hp0 hp0_cell hS_cell' hB_g1
      (vF := fun c => ((20 - num : Nat) : ℝ) * (b1 c : ℝ))
      (aF := fun c => ((((20 - num) * b1 c) / 2 : Nat) : ℝ)) (penUB := 0)
      (by rw [← Finset.mul_sum, Nat.cast_zero, add_zero])
      (fun c h1 h2 => by
        have hc := chkRange_true hrng c h1 h2; simp only [Bool.and_eq_true, leN_true_iff, nat_div_eq] at hc
        have : ((cIs + 2 * ((20 - num) * b1 c / 2) : Nat) : ℝ) ≤ (((20 - num) * b1 c + SH1 : Nat) : ℝ) := by exact_mod_cast hc.1
        push_cast at this; linarith)
      (fun x y hx1 hxy hy2 => by
        have hc := chkRange_true hrng x hx1 (by omega); simp only [Bool.and_eq_true] at hc
        have hxyc := chkRange_true hc.2 y hxy hy2
        simp only [Bool.and_eq_true, leN_true_iff, maxN_eq, nat_div_eq] at hxyc
        constructor
        · have : (cE : ℝ) ≤ ((num * ang1 x y + (20 - num) * b1 x / 2 + (20 - num) * b1 y / 2 : Nat) : ℝ) := by exact_mod_cast hxyc.1
          push_cast at this; linarith
        · have : ((cGs + (20 - num) * b1 x / 2 + (20 - num) * b1 y / 2 : Nat) : ℝ)
            ≤ ((num * max (ang1 x y) (ang1 i0 x + ang1 i0 y) + (20 - num) * b1 x + (20 - num) * b1 y + 2 * SH1 : Nat) : ℝ) := by
            exact_mod_cast hxyc.2
          push_cast at this ⊢; linarith)
      (by exact Nat.lt_of_succ_le (by simpa using hgt))
  | pot num cE cIs cGs ts ps asList =>
    simp only [chkC1, Bool.and_eq_true, leN_true_iff, eqN_true_iff, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hnum1, hnum19⟩, hv0lt⟩, htslen⟩, hpslen⟩, hthl⟩, ⟨hgt, hrng⟩⟩
    have hv0_lt : v0 < iMax := Nat.lt_of_succ_le hv0lt
    have hgt' : 7200000 + sumWeightedP 1 ps + (k - 1) * SH1 <
        (20 - num) * ((15 - k) * A_OO + b1 i0) + (k - 2) * cE + (k - 3) * cIs + cGs := Nat.lt_of_succ_le hgt
    have hcnt := chkThreshList_sound hp hi0_54 (by omega) (Finset.notMem_erase _ _) hp0_cell hS_cell 2 ts le_rfl hthl
    have hpen_sum := sum_penAt_le_weighted (S := S) (cell := cell) 1 ts ps (by omega)
      (fun idx hidx => by have hci : (S.filter (fun j => cell j < ts[idx].1)).card ≤ 2 + idx - 1 := hcnt idx hidx; omega)
    exact chkC1_pot_core hp hk5 hk_eq hi0_54 hnum1 hnum19 hp0 hp0_cell hS_cell' hB_g1
      (vF := fun c => ((20 - num : Nat) : ℝ) * (b1 c : ℝ) + (penAt c ts ps : ℝ))
      (aF := fun c => (getNatL asList (c - v0) : ℝ)) (penUB := sumWeightedP 1 ps)
      (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hpenR : ∑ j ∈ S, (penAt (cell j) ts ps : ℝ) ≤ (sumWeightedP 1 ps : ℝ) := by
          rw [← Nat.cast_sum]; exact_mod_cast hpen_sum
        linarith)
      (fun c h1 h2 => by
        have hc := chkRange_true hrng c h1 h2
        simp only [Bool.and_eq_true, leN_true_iff] at hc
        have : ((cIs + 2 * getNatL asList (c - v0) : Nat) : ℝ) ≤ (((20 - num) * b1 c + penAt c ts ps + SH1 : Nat) : ℝ) := by
          exact_mod_cast hc.1
        push_cast at this; linarith)
      (fun x y hx1 hxy hy2 => by
        have hc := chkRange_true hrng x hx1 (by omega); simp only [Bool.and_eq_true] at hc
        have hxyc := chkRange_true hc.2 y hxy hy2
        simp only [Bool.and_eq_true, leN_true_iff, maxN_eq] at hxyc
        constructor
        · have : (cE : ℝ) ≤ ((num * ang1 x y + getNatL asList (x - v0) + getNatL asList (y - v0) : Nat) : ℝ) := by
            exact_mod_cast hxyc.1
          push_cast at this; linarith
        · have : ((cGs + getNatL asList (x - v0) + getNatL asList (y - v0) : Nat) : ℝ)
            ≤ ((num * max (ang1 x y) (ang1 i0 x + ang1 i0 y) + ((20 - num) * b1 x + penAt x ts ps)
                + ((20 - num) * b1 y + penAt y ts ps) + 2 * SH1 : Nat) : ℝ) := by exact_mod_cast hxyc.2
          push_cast at this ⊢; linarith)
      hgt'
lemma chkP1List_get {k iMax : Nat} : ∀ (off : Nat) (cs : List C1),
    chkP1List k iMax off cs = true →
    ∀ (idx : Nat) (hidx : idx < cs.length), chkC1 k iMax (off + idx) cs[idx] = true := by
  intro off cs; induction cs generalizing off with
  | nil => intro _ idx hidx; simp at hidx
  | cons c rest ih =>
    intro hchk idx hidx; simp only [chkP1List, Bool.and_eq_true] at hchk
    cases idx with
    | zero => simpa using hchk.1
    | succ r => simpa [Nat.add_assoc, Nat.add_comm 1 r] using ih (off + 1) hchk.2 r (by simp at hidx; exact hidx)
lemma no_packing_part1 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hklo : 5 ≤ (innerSet p).card) (hkhi : (innerSet p).card ≤ 8)
    (hpart1 : (innerSet p).card ≥ 6 ∨ ∃ i ∈ innerSet p, ‖p i‖ < 95 / 100) : False := by
  obtain ⟨p0, hp0, hp0_min⟩ := Finset.exists_min_image (innerSet p) (fun j => ‖p j‖) (Finset.card_pos.mp (by omega))
  by_cases hr020 : ‖p p0‖ ≤ 20 / 100
  · exact no_packing_r0_le_020 hp hklo hkhi hp0 hr020
  push Not at hr020
  have hge := grid_ends
  have hcell_ex : ∀ j ∈ innerSet p, ∃ c < 54,
      (g1 c : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ < (g1 (c + 1) : ℝ) / 1000000 := fun j hj =>
    cell_assign_grid (n := 54) (g := g1) (r := ‖p j‖) (fun t ht => (p1_tbl_row ht).1)
      (by rw [hge.1]; linarith [hp0_min j hj])
      (by rw [hge.2.2.2.2.2.1]; linarith [(Finset.mem_filter.mp hj).2])
  classical
  let cell : Fin 15 → Nat := fun j => if hj : j ∈ innerSet p then (hcell_ex j hj).choose else 0
  have hcell54 : ∀ j ∈ innerSet p, cell j < 54 ∧
      (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ < (g1 (cell j + 1) : ℝ) / 1000000 := fun j hj => by
    simp only [cell, dif_pos hj]; exact (hcell_ex j hj).choose_spec
  set i0 := cell p0
  rcases (show (innerSet p).card = 8 ∨ (innerSet p).card = 7 ∨ (innerSet p).card = 6 ∨ (innerSet p).card = 5 by omega)
    with hk8 | hk7 | hk6 | hk5
  · have hchk := chkP1List_get 0 p1Certs8 t_p1_k8 i0 (by rw [hge.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hcell54 p0 hp0).1)
    rw [Nat.zero_add] at hchk; exact chkC1_sound hp (by omega) hk8 le_rfl hp0 hp0_min hcell54 rfl hchk
  · have h7a := hge.2.2.2.2.2.2.2.2.2.2.2.2.1; have h7b := hge.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h15 : i0 < 15
    · have hchk := chkP1List_get 0 p1Certs7a t_p1_k7a i0 (by omega)
      rw [Nat.zero_add] at hchk; exact chkC1_sound hp (by omega) hk7 le_rfl hp0 hp0_min hcell54 rfl hchk
    · have hchk := chkP1List_get 15 p1Certs7b t_p1_k7b (i0 - 15) (by have := (hcell54 p0 hp0).1; omega)
      rw [show 15 + (i0 - 15) = i0 by omega] at hchk; exact chkC1_sound hp (by omega) hk7 le_rfl hp0 hp0_min hcell54 rfl hchk
  · have h6a := hge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have h6b := hge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h15 : i0 < 15
    · have hchk := chkP1List_get 0 p1Certs6a t_p1_k6a i0 (by omega)
      rw [Nat.zero_add] at hchk; exact chkC1_sound hp (by omega) hk6 le_rfl hp0 hp0_min hcell54 rfl hchk
    · have hchk := chkP1List_get 15 p1Certs6b t_p1_k6b (i0 - 15) (by have := (hcell54 p0 hp0).1; omega)
      rw [show 15 + (i0 - 15) = i0 by omega] at hchk; exact chkC1_sound hp (by omega) hk6 le_rfl hp0 hp0_min hcell54 rfl hchk
  · have hr0_lt95 : ‖p p0‖ < 95 / 100 := by
      rcases hpart1 with h6 | ⟨j, hj, hj95⟩; · omega
      exact lt_of_le_of_lt (hp0_min j hj) hj95
    have hcell51 : ∀ j ∈ innerSet p, cell j < 51 ∧
        (g1 (cell j) : ℝ) / 1000000 ≤ ‖p j‖ ∧ ‖p j‖ < (g1 (cell j + 1) : ℝ) / 1000000 := fun j hj => by
      have ⟨hc54, hcl, hcu⟩ := hcell54 j hj; refine ⟨?_, hcl, hcu⟩
      by_contra hge51; push Not at hge51
      have h1 : 2225000 ≤ g1 (cell j) := by rw [← hge.2.2.2.2.1]; exact g1_mono hge51 (by omega)
      have h2 : (2225000 : ℝ) ≤ (g1 (cell j) : ℝ) := by exact_mod_cast h1
      linarith [inner_lt_2225_of_k5 hp hk5 j hj]
    have hi0_21 : i0 < 21 := by
      by_contra hge21; push Not at hge21
      have h1 : 950000 ≤ g1 i0 := by rw [← hge.2.1]; exact g1_mono hge21 (by have := (hcell54 p0 hp0).1; omega)
      have h2 : (950000 : ℝ) ≤ (g1 i0 : ℝ) := by exact_mod_cast h1
      linarith [(hcell54 p0 hp0).2.1]
    have hchk := chkP1List_get 0 p1Certs5 t_p1_k5 i0 (by rw [hge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hi0_21)
    rw [Nat.zero_add] at hchk; exact chkC1_sound hp (by omega) hk5 (by omega) hp0 hp0_min hcell51 rfl hchk
lemma chkTArcs_props {ti : Nat} (hti : ti < 26) :
    let arcs := tArcsT.at ti
    0 < arcs.length ∧
    (∀ arc ∈ arcs, arc.1 < 5 ∧ arc.2.1 < 5 ∧ arc.1 ≠ arc.2.1 ∧
      arc.2.2 = cycPath5 arc.1 ((arc.2.1 + 5 - arc.1) % 5)) ∧
    (∀ j < 5, getArcOf ti j < arcs.length ∧
      ∀ ai < arcs.length, (memNat j (getArcL arcs ai).2.2 = true) ↔ ai = getArcOf ti j) := by
  have h1 := chkLoop_true t_chkTArcs ti hti; simp only [Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨hlen, hall⟩, h5⟩
  refine ⟨(ltN_true_iff _ _).mp hlen, fun arc harc => ?_, fun j hj => ?_⟩
  · have ha := List.all_eq_true.mp hall arc harc
    simp only [Bool.and_eq_true, ltN_true_iff, leN_true_iff, Bool.not_eq_true', eqN_false_iff] at ha
    rcases ha with ⟨⟨⟨⟨ha1, hb1⟩, hne⟩, hlen4⟩, hsteps⟩
    exact ⟨ha1, hb1, hne, chkArcSteps_eq_cycPath5 arc.2.2 arc.1 arc.2.1 ha1 hb1 hne hlen4 hsteps⟩
  · have hj1 := chkLoop_true h5 j hj; simp only [Bool.and_eq_true, ltN_true_iff] at hj1
    refine ⟨hj1.1, fun ai hai => ?_⟩
    rw [beq_iff_eq.mp (chkLoop_true hj1.2 ai hai), eqN_true_iff]
lemma memNat_iff (j : Nat) (l : List Nat) : memNat j l = true ↔ j ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons x xs ih => simp [memNat, ih]
lemma getArcL_eq (arcs : List (Nat × Nat × List Nat)) (i : Nat) (hi : i < arcs.length) :
    getArcL arcs i = arcs[i] := by
  induction arcs generalizing i with
  | nil => simp at hi
  | cons a rest ih => cases i with | zero => rfl | succ r => exact ih r (by simp at hi; exact hi)
lemma sumArcM_eq {ms : Fin 5 → Nat} (js : List Nat) (hsub : ∀ j ∈ js, j < 5) :
    sumArcM (ms 0) (ms 1) (ms 2) (ms 3) (ms 4) js = (js.map (fun j => ms (mod5 j))).sum := by
  have hhead : ∀ k < 5, (match k with | 0 => ms 0 | 1 => ms 1 | 2 => ms 2 | 3 => ms 3 | _ => ms 4) = ms (mod5 k) := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  induction js with
  | nil => rfl
  | cons j rest ih =>
    unfold sumArcM
    simp only [List.map_cons, List.sum_cons, nat_add_eq]
    rw [hhead j (hsub j (by simp)), ih (fun x hx => hsub x (by simp [hx]))]
lemma tArcs_partition_sum {α : Type} [AddCommMonoid α] {ti : Nat} (hti : ti < 26)
    (f : Fin 5 → α) (ai : Fin (tArcsT.at ti).length) :
    ((tArcsT.at ti)[ai.1].2.2.map (fun j => f (mod5 j))).sum =
    ∑ j : Fin 5, if getArcOf ti j.1 = ai.1 then f j else 0 := by
  have ⟨_, hall, hpart⟩ := chkTArcs_props hti
  have ⟨ha, hb, hne, hpath⟩ := hall (tArcsT.at ti)[ai.1] (List.getElem_mem ai.2)
  have hnd : (tArcsT.at ti)[ai.1].2.2.Nodup := by rw [hpath]; exact cycPath5_nodup ha hb hne
  have hsub5 : ∀ j ∈ (tArcsT.at ti)[ai.1].2.2, j < 5 := fun j hj => by rw [hpath] at hj; exact cycPath5_lt5 _ _ ha j hj
  have hiff : ∀ j : Fin 5, j.1 ∈ (tArcsT.at ti)[ai.1].2.2 ↔ getArcOf ti j.1 = ai.1 := fun j => by
    have h3 := (hpart j.1 j.2).2 ai.1 ai.2
    rw [getArcL_eq (tArcsT.at ti) ai.1 ai.2, memNat_iff] at h3; exact h3.trans eq_comm
  let J : Finset (Fin 5) := Finset.univ.filter (fun j => getArcOf ti j.1 = ai.1)
  have hperm : ((tArcsT.at ti)[ai.1].2.2.map mod5).Perm J.toList := by
    rw [List.perm_ext_iff_of_nodup]
    · intro x; simp only [List.mem_map, Finset.mem_toList, J, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨n, hn, rfl⟩
        have hn5 := hsub5 n hn
        have hm : mod5 n = ⟨n, hn5⟩ := by ext; simp [mod5, Nat.mod_eq_of_lt hn5]
        rw [hm]; exact (hiff ⟨n, hn5⟩).mp hn
      · intro hx; exact ⟨x.1, (hiff x).mpr hx, by ext; simp [mod5, Nat.mod_eq_of_lt x.2]⟩
    · exact hnd.map_on (fun x hx y hy hxy => by
        have hx5 := hsub5 x hx; have hy5 := hsub5 y hy
        have hv := congrArg Fin.val hxy
        simp [mod5, Nat.mod_eq_of_lt hx5, Nat.mod_eq_of_lt hy5] at hv; exact hv)
    · exact J.nodup_toList
  calc ((tArcsT.at ti)[ai.1].2.2.map (fun j => f (mod5 j))).sum
      = (((tArcsT.at ti)[ai.1].2.2.map mod5).map f).sum := by rw [List.map_map]; rfl
    _ = (J.toList.map f).sum := (hperm.map f).sum_eq
    _ = ∑ j ∈ J, f j := finset_sum_map_toList J f
    _ = ∑ j : Fin 5, if getArcOf ti j.1 = ai.1 then f j else 0 := by rw [Finset.sum_filter]
lemma tArcs_sum_span {ρ : ℝ} {p : Fin 15 → ℝ²} (S : Sector5 ρ p) {ti : Nat} (hti : ti < 26) :
    ((tArcsT.at ti).map (fun arc =>
      phiExact ((arc.2.2.map (fun j => S.ms (mod5 j))).sum) ‖p (S.q (mod5 arc.1))‖ ‖p (S.q (mod5 arc.2.1))‖)).sum
      ≤ 2 * Real.pi := by
  have ⟨_, hall, hpart⟩ := chkTArcs_props hti
  set arcs := tArcsT.at ti
  have hle_gap : (arcs.map (fun arc =>
      phiExact ((arc.2.2.map (fun j => S.ms (mod5 j))).sum) ‖p (S.q (mod5 arc.1))‖ ‖p (S.q (mod5 arc.2.1))‖)).sum
      ≤ (arcs.map (fun arc => (arc.2.2.map (fun j => S.gap (mod5 j))).sum)).sum := by
    have haux : ∀ (l : List (Nat × Nat × List Nat)),
        (∀ arc ∈ l, arc.1 < 5 ∧ arc.2.1 < 5 ∧ arc.1 ≠ arc.2.1 ∧ arc.2.2 = cycPath5 arc.1 ((arc.2.1 + 5 - arc.1) % 5)) →
        (l.map (fun arc => phiExact ((arc.2.2.map (fun j => S.ms (mod5 j))).sum) ‖p (S.q (mod5 arc.1))‖ ‖p (S.q (mod5 arc.2.1))‖)).sum
        ≤ (l.map (fun arc => (arc.2.2.map (fun j => S.gap (mod5 j))).sum)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons arc rest ih =>
        intro hl; simp only [List.map_cons, List.sum_cons]
        have ⟨ha, hb, hne, hpath⟩ := hl arc (by simp)
        have h1 := S.harc_phi arc.1 arc.2.1 ha hb hne; dsimp only [] at h1
        rw [hpath, show mod5 arc.1 = ⟨arc.1, ha⟩ by ext; simp [mod5, Nat.mod_eq_of_lt ha],
          show mod5 arc.2.1 = ⟨arc.2.1, hb⟩ by ext; simp [mod5, Nat.mod_eq_of_lt hb]]
        exact add_le_add h1 (ih fun x hx => hl x (by simp [hx]))
    exact haux arcs hall
  have hsum_part : (arcs.map (fun arc => (arc.2.2.map (fun j => S.gap (mod5 j))).sum)).sum = ∑ j : Fin 5, S.gap j := by
    rw [← list_sum_fin arcs (fun arc => (arc.2.2.map (fun j => S.gap (mod5 j))).sum)]
    rw [Finset.sum_congr rfl (fun ai _ => tArcs_partition_sum hti S.gap ai), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    have hlt := (hpart j.1 j.2).1
    have hconv : ∀ ai : Fin arcs.length,
        (if getArcOf ti j.1 = ai.1 then S.gap j else 0) = if ai = ⟨getArcOf ti j.1, hlt⟩ then S.gap j else 0 := by
      intro ai; split_ifs with ha1 ha2 ha3
      · rfl
      · exact absurd (Fin.ext ha1.symm) ha2
      · exact absurd (congrArg Fin.val ha3.symm) ha1
      · rfl
    simp_rw [hconv]; simp
  linarith [S.hgap_sum]
lemma tArcs_dual_sum {ms : Fin 5 → Nat} {ti : Nat} (hti : ti < 26) (yns : List Nat) :
    ∑ ai : Fin (tArcsT.at ti).length,
      (getNatL yns ai.1) * (((tArcsT.at ti)[ai.1].2.2.map (fun j => ms (mod5 j))).sum)
    = ∑ j : Fin 5, ms j * getNatL yns (getArcOf ti j.1) := by
  have ⟨_, _, hpart⟩ := chkTArcs_props hti
  simp_rw [tArcs_partition_sum hti ms, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  have hlt := (hpart j.1 j.2).1
  have hconv : ∀ ai : Fin (tArcsT.at ti).length,
      getNatL yns ai.1 * (if getArcOf ti j.1 = ai.1 then ms j else 0) =
      if ai = ⟨getArcOf ti j.1, hlt⟩ then ms j * getNatL yns (getArcOf ti j.1) else 0 := by
    intro ai; split_ifs with ha1 ha2 ha3
    · rw [← ha1, mul_comm]
    · exact absurd (Fin.ext ha1.symm) ha2
    · exact absurd (congrArg Fin.val ha3.symm) ha1
    · simp
  simp_rw [hconv]; simp
def inBox2 (b : Box2) (c : Fin 5 → Nat) : Prop :=
  b.1 ≤ c 0 ∧ c 0 < b.2.1 ∧ b.2.1 ≤ 35 ∧
  b.2.2.1 ≤ c 1 ∧ c 1 < b.2.2.2.1 ∧ b.2.2.2.1 ≤ 35 ∧
  b.2.2.2.2.1 ≤ c 2 ∧ c 2 < b.2.2.2.2.2.1 ∧ b.2.2.2.2.2.1 ≤ 35 ∧
  b.2.2.2.2.2.2.1 ≤ c 3 ∧ c 3 < b.2.2.2.2.2.2.2.1 ∧ b.2.2.2.2.2.2.2.1 ≤ 35 ∧
  b.2.2.2.2.2.2.2.2.1 ≤ c 4 ∧ c 4 < b.2.2.2.2.2.2.2.2.2 ∧ b.2.2.2.2.2.2.2.2.2 ≤ 35
lemma inBox2_getB {b : Box2} {c : Fin 5 → Nat} (hb : inBox2 b c) (k : Nat) (hk : k < 5) :
    (getB b k).1 ≤ c ⟨k, hk⟩ ∧ c ⟨k, hk⟩ < (getB b k).2 ∧ (getB b k).2 ≤ 35 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  · exact ⟨hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
  · exact ⟨hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
lemma inBox2_not_empty {b : Box2} {c : Fin 5 → Nat} (hb : inBox2 b c) : isEmptyBox b = false := by
  rcases hb with ⟨h0l, h0u, _, h1l, h1u, _, h2l, h2u, _, h3l, h3u, _, h4l, h4u, _⟩
  unfold isEmptyBox
  simp [(leN_false_iff _ _).mpr (by omega : b.1 < b.2.1),
    (leN_false_iff _ _).mpr (by omega : b.2.2.1 < b.2.2.2.1),
    (leN_false_iff _ _).mpr (by omega : b.2.2.2.2.1 < b.2.2.2.2.2.1),
    (leN_false_iff _ _).mpr (by omega : b.2.2.2.2.2.2.1 < b.2.2.2.2.2.2.2.1),
    (leN_false_iff _ _).mpr (by omega : b.2.2.2.2.2.2.2.2.1 < b.2.2.2.2.2.2.2.2.2)]
lemma tightenLoGo_le (fuel lo minR cj : Nat) (hlo : lo ≤ cj) (hmin : minR < g2 (cj + 1)) :
    tightenLoGo fuel lo minR ≤ cj := by
  induction fuel generalizing lo with
  | zero => exact hlo
  | succ k ih =>
    unfold tightenLoGo
    cases hc : leN (g2 (Nat.succ lo)) minR
    · exact hlo
    · have hle : g2 (lo + 1) ≤ minR := (leN_true_iff _ _).mp hc
      have hlt : lo < cj := by
        by_contra hge; push Not at hge
        have heq : lo = cj := by omega
        subst heq; omega
      exact ih (lo + 1) (by omega)
lemma tightenBox_inBox2 {b : Box2} {c : Fin 5 → Nat} {r : Fin 5 → ℝ}
    (hb : inBox2 b c)
    (hcell : ∀ j : Fin 5, (g2 (c j) : ℝ) / 1000000 ≤ r j ∧ r j < (g2 (c j + 1) : ℝ) / 1000000)
    (hmin0 : ∀ j : Fin 5, r 0 ≤ r j) (h14 : r 1 ≤ r 4)
    (hsum2 : ∀ j : Fin 5, j ≠ 0 → 2 ≤ r 0 + r j) :
    inBox2 (tightenBox b) c := by
  rcases hb with ⟨h0l, h0u, h0m, h1l, h1u, h1m, h2l, h2u, h2m, h3l, h3u, h3m, h4l, h4u, h4m⟩
  have hcj35 : ∀ j : Fin 5, c j < 35 := fun j => by
    match j with
    | ⟨0, _⟩ => exact lt_of_lt_of_le h0u h0m
    | ⟨1, _⟩ => exact lt_of_lt_of_le h1u h1m
    | ⟨2, _⟩ => exact lt_of_lt_of_le h2u h2m
    | ⟨3, _⟩ => exact lt_of_lt_of_le h3u h3m
    | ⟨4, _⟩ => exact lt_of_lt_of_le h4u h4m
  have hc0_le : ∀ j : Fin 5, c 0 ≤ c j := fun j =>
    cell_le_of_le (n := 35) (g := g2) (fun k hk => g2_strictMono_step hk)
      (by omega) (hcj35 j) (hmin0 j) (hcell 0).1 (hcell j).2
  have hc14 : c 1 ≤ c 4 :=
    cell_le_of_le (n := 35) (g := g2) (fun k hk => g2_strictMono_step hk)
      (by omega) (by omega) h14 (hcell 1).1 (hcell 4).2
  set minR := maxN (g2 b.1) (Nat.sub 2000000 (g2 b.2.1))
  have hminR_lt : ∀ j : Fin 5, j ≠ 0 → minR < g2 (c j + 1) := by
    intro j hj
    rw [show minR = max (g2 b.1) (2000000 - g2 b.2.1) by simp [minR, maxN_eq]]
    have hcj := hcj35 j; have hc0j := hc0_le j
    apply max_lt
    · exact g2_strictMono (by omega) (by omega)
    · have h2 := hsum2 j hj
      have hr0u : r 0 < (g2 b.2.1 : ℝ) / 1000000 := lt_of_lt_of_le (hcell 0).2 (g2_div_le (by omega) h0m)
      have hgt : (2000000 : ℝ) - (g2 b.2.1 : ℝ) < (g2 (c j + 1) : ℝ) := by linarith [(hcell j).2]
      by_cases h20 : 2000000 ≤ g2 b.2.1
      · rw [show 2000000 - g2 b.2.1 = 0 by omega]
        have hpos : (0 : ℝ) < (g2 (c j + 1) : ℝ) := by
          have := g2_pos (show c j + 1 ≤ 35 by omega); linarith
        exact_mod_cast hpos
      · have hcast : ((2000000 - g2 b.2.1 : Nat) : ℝ) < (g2 (c j + 1) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; exact_mod_cast hgt
        exact_mod_cast hcast
  have ht1 := tightenLoGo_le (b.2.2.2.1 - b.2.2.1) b.2.2.1 minR (c 1) h1l (hminR_lt 1 (by decide))
  have ht2 := tightenLoGo_le (b.2.2.2.2.2.1 - b.2.2.2.2.1) b.2.2.2.2.1 minR (c 2) h2l (hminR_lt 2 (by decide))
  have ht3 := tightenLoGo_le (b.2.2.2.2.2.2.2.1 - b.2.2.2.2.2.2.1) b.2.2.2.2.2.2.1 minR (c 3) h3l (hminR_lt 3 (by decide))
  have ht4 := tightenLoGo_le (b.2.2.2.2.2.2.2.2.2 - b.2.2.2.2.2.2.2.2.1) b.2.2.2.2.2.2.2.2.1 minR (c 4) h4l (hminR_lt 4 (by decide))
  unfold tightenBox inBox2; dsimp only []
  simp only [maxN_eq, minN_eq, tightenLo, nat_sub_eq]
  simp only [minR, maxN_eq, nat_sub_eq] at ht1 ht2 ht3 ht4
  have hc01 := hc0_le 1; have hc02 := hc0_le 2; have hc03 := hc0_le 3; have hc04 := hc0_le 4
  refine ⟨h0l, h0u, h0m,
    max_le (by omega) ht1, lt_min h1u (by omega), le_trans (min_le_left _ _) h1m,
    max_le (by omega) ht2, h2u, h2m,
    max_le (by omega) ht3, h3u, h3m,
    max_le (max_le (by omega) ht4) (max_le (by omega) (le_trans ht1 hc14)),
    h4u, h4m⟩
lemma chkArcsDual_sound {ρ : ℝ} {p : Fin 15 → ℝ²} (S : Sector5 ρ p)
    {b : Box2} {c : Fin 5 → Nat} (hb : inBox2 b c)
    (hcell : ∀ j : Fin 5, (g2 (c j) : ℝ) / 1000000 ≤ ‖p (S.q j)‖ ∧ ‖p (S.q j)‖ < (g2 (c j + 1) : ℝ) / 1000000)
    {w shY sh : Nat} :
    ∀ (arcs : List (Nat × Nat × List Nat)) (yns lns : List Nat),
      (∀ arc ∈ arcs, arc.1 < 5 ∧ arc.2.1 < 5 ∧ (arc.2.2.map (fun j => S.ms (mod5 j))).sum ≤ 10) →
      chkArcsDual b w shY sh arcs yns lns = true →
      yns.length = arcs.length ∧ lns.length = arcs.length ∧
      ((sumNat lns : ℝ) + (∑ ai : Fin arcs.length,
        (getNatL yns ai.1 : ℝ) * (((arcs[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : Nat) : ℝ))) * uRad
      ≤ (w : ℝ) * (arcs.map (fun arc =>
          phiExact ((arc.2.2.map (fun j => S.ms (mod5 j))).sum) ‖p (S.q (mod5 arc.1))‖ ‖p (S.q (mod5 arc.2.1))‖)).sum
        + ((shY : ℝ) * (∑ ai : Fin arcs.length, (((arcs[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : Nat) : ℝ))
          + (arcs.length : ℝ) * (sh : ℝ)) * uRad := by
  intro arcs; induction arcs with
  | nil => intro yns lns _ hchk; cases yns <;> cases lns <;> simp [chkArcsDual, sumNat] at hchk ⊢
  | cons arc rest ih =>
    intro yns lns hall hchk
    cases yns with
    | nil => simp [chkArcsDual] at hchk
    | cons yn yrest =>
      cases lns with
      | nil => simp [chkArcsDual] at hchk
      | cons ln lrest =>
        simp only [chkArcsDual, Bool.and_eq_true] at hchk
        have ⟨ha, hbb, hm10⟩ := hall arc (by simp)
        have ⟨hy_len, hl_len, hrest⟩ := ih yrest lrest (fun x hx => hall x (by simp [hx])) hchk.2
        refine ⟨by simp [hy_len], by simp [hl_len], ?_⟩
        have hp1 := inBox2_getB hb arc.1 ha; have hp2 := inBox2_getB hb arc.2.1 hbb
        have hbox := chkBoxArcGo_sound 8 hp1.1 hp1.2.1 hp1.2.2 hp2.1 hp2.2.1 hp2.2.2 hchk.1
          (hcell ⟨arc.1, ha⟩).1 (hcell ⟨arc.1, ha⟩).2.le (hcell ⟨arc.2.1, hbb⟩).1 (hcell ⟨arc.2.1, hbb⟩).2.le hm10
        rw [← show mod5 arc.1 = ⟨arc.1, ha⟩ by ext; simp [mod5, Nat.mod_eq_of_lt ha],
          ← show mod5 arc.2.1 = ⟨arc.2.1, hbb⟩ by ext; simp [mod5, Nat.mod_eq_of_lt hbb]] at hbox
        simp only [sumNat, nat_add_eq, List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
          Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, getNatL, Nat.cast_add, Nat.cast_one]
        set m0 : ℝ := (((arc.2.2.map (fun j => S.ms (mod5 j))).sum : Nat) : ℝ)
        set sM : ℝ := ∑ x : Fin rest.length, (((rest[x.1].2.2.map (fun j => S.ms (mod5 j))).sum : Nat) : ℝ)
        set sY : ℝ := ∑ x : Fin rest.length, (getNatL yrest x.1 : ℝ) * (((rest[x.1].2.2.map (fun j => S.ms (mod5 j))).sum : Nat) : ℝ)
        set p0 : ℝ := phiExact ((arc.2.2.map (fun j => S.ms (mod5 j))).sum) ‖p (S.q (mod5 arc.1))‖ ‖p (S.q (mod5 arc.2.1))‖
        set pR : ℝ := (rest.map (fun arc => phiExact ((arc.2.2.map (fun j => S.ms (mod5 j))).sum) ‖p (S.q (mod5 arc.1))‖ ‖p (S.q (mod5 arc.2.1))‖)).sum
        have hlhs : ((ln : ℝ) + (sumNat lrest : ℝ) + ((yn : ℝ) * m0 + sY)) * uRad
            = ((ln : ℝ) + (yn : ℝ) * m0) * uRad + ((sumNat lrest : ℝ) + sY) * uRad := by ring
        have hrhs : (w : ℝ) * (p0 + pR) + ((shY : ℝ) * (m0 + sM) + ((rest.length : ℝ) + 1) * (sh : ℝ)) * uRad
            = ((w : ℝ) * p0 + ((shY : ℝ) * m0 + (sh : ℝ)) * uRad)
              + ((w : ℝ) * pR + ((shY : ℝ) * sM + (rest.length : ℝ) * (sh : ℝ)) * uRad) := by ring
        simp only [Nat.cast_add, Nat.cast_mul] at hbox
        rw [hlhs, hrhs]; exact add_le_add hbox hrest
lemma chkTree2_sound {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hk5 : (innerSet p).card = 5) (S : Sector5 ρ p)
    (hmin0 : ∀ j : Fin 5, ‖p (S.q 0)‖ ≤ ‖p (S.q j)‖) (h14 : ‖p (S.q 1)‖ ≤ ‖p (S.q 4)‖)
    {c : Fin 5 → Nat}
    (hcell : ∀ j : Fin 5, (g2 (c j) : ℝ) / 1000000 ≤ ‖p (S.q j)‖ ∧ ‖p (S.q j)‖ < (g2 (c j + 1) : ℝ) / 1000000) :
    ∀ (t : T2) (b : Box2), inBox2 b c → chkTree2 b t = true → False := by
  have hsum2 : ∀ j : Fin 5, j ≠ 0 → 2 ≤ ‖p (S.q 0)‖ + ‖p (S.q j)‖ := fun j hj =>
    norm_add_ge_two hp (fun h => hj (S.hq_inj h).symm)
  have hsubB : 10 * aOOR + ∑ j : Fin 5, bFun ‖p (S.q j)‖ ≤ 2 * Real.pi := by
    have h1 := subcycle_B_le_two_pi hp
    have ho10 : ((outerSet p).card : ℝ) = 10 := by
      have := card_inner_add_outer p; exact_mod_cast (show (outerSet p).card = 10 by omega)
    have himg : Finset.univ.image S.q = innerSet p :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact S.hq_in j)
        (by rw [Finset.card_image_of_injective _ S.hq_inj, Finset.card_univ, Fintype.card_fin, hk5])
    rw [ho10, ← himg, Finset.sum_image (fun a _ b _ h => S.hq_inj h)] at h1; exact h1
  have hsubI : ∑ j : Fin 5, ang ‖p (S.q j)‖ ‖p (S.q (j + 1))‖ ≤ 2 * Real.pi :=
    le_trans (Finset.sum_le_sum fun j _ => (S.hedge_rho15 j).1) S.hgap_sum.le
  have hr_u : ∀ j : Fin 5, ‖p (S.q j)‖ ≤ 2386 / 1000 := fun j => (Finset.mem_filter.mp (S.hq_in j)).2.le
  have hms_arc_le10 : ∀ (ti : Nat), ti < 26 → ∀ arc ∈ tArcsT.at ti,
      arc.1 < 5 ∧ arc.2.1 < 5 ∧ (arc.2.2.map (fun j => S.ms (mod5 j))).sum ≤ 10 := by
    intro ti hti arc harc
    have ⟨_, hall, _⟩ := chkTArcs_props hti
    have ⟨ha, hbb, hne, hpath⟩ := hall arc harc
    refine ⟨ha, hbb, ?_⟩
    rw [hpath]
    set js := cycPath5 arc.1 ((arc.2.1 + 5 - arc.1) % 5)
    have hndm : (js.map mod5).Nodup := (cycPath5_nodup ha hbb hne).map_on (fun x hx y hy hxy => by
      have hx5 := cycPath5_lt5 _ _ ha x hx; have hy5 := cycPath5_lt5 _ _ ha y hy
      have hv := congrArg Fin.val hxy
      simp [mod5, Nat.mod_eq_of_lt hx5, Nat.mod_eq_of_lt hy5] at hv; exact hv)
    calc (js.map (fun j => S.ms (mod5 j))).sum = ((js.map mod5).map S.ms).sum := by rw [List.map_map]; rfl
      _ = ∑ j ∈ (js.map mod5).toFinset, S.ms j := (List.sum_toFinset S.ms hndm).symm
      _ ≤ ∑ j : Fin 5, S.ms j := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 10 := S.hms_sum
  have hms_sum_arcs : ∀ (ti : Nat), ti < 26 →
      ∑ ai : Fin (tArcsT.at ti).length, ((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum = 10 := by
    intro ti hti
    have h1 := tArcs_dual_sum (ms := S.ms) hti (List.replicate (tArcsT.at ti).length 1)
    have hget : ∀ k < (tArcsT.at ti).length, getNatL (List.replicate (tArcsT.at ti).length 1) k = 1 := by
      have : ∀ n k, k < n → getNatL (List.replicate n 1) k = 1 := by
        intro n; induction n with | zero => intro _ hk; omega | succ n' ih => intro k hk; cases k with | zero => rfl | succ r => exact ih r (by omega)
      exact this _
    have hlt := (chkTArcs_props hti).2.2
    have hlhs : ∑ ai : Fin (tArcsT.at ti).length,
        getNatL (List.replicate (tArcsT.at ti).length 1) ai.1 * ((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum
        = ∑ ai : Fin (tArcsT.at ti).length, ((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum :=
      Finset.sum_congr rfl (fun ai _ => by rw [hget ai.1 ai.2, one_mul])
    have hrhs : ∑ j : Fin 5, S.ms j * getNatL (List.replicate (tArcsT.at ti).length 1) (getArcOf ti j.1)
        = ∑ j : Fin 5, S.ms j :=
      Finset.sum_congr rfl (fun j _ => by rw [hget _ (hlt j.1 j.2).1, mul_one])
    rw [hlhs, hrhs] at h1
    rw [h1, S.hms_sum]
  intro t
  induction t with
  | E =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp [chkTree2, inBox2_not_empty hb'] at hchk
  | B =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp only [chkTree2, inBox2_not_empty hb', Bool.false_or, ltN_true_iff, nat_add_eq, nat_mul_eq] at hchk
    set b' := tightenBox b
    have hlb : ∀ j : Fin 5, (b2 (getB b' j.1).1 : ℝ) * uRad ≤ bFun ‖p (S.q j)‖ := fun j => by
      have ⟨hj1, hj2, hj3⟩ := inBox2_getB hb' j.1 j.2
      exact b2_sound (by omega) (le_trans (g2_div_le hj1 (by omega)) (hcell j).1) (hr_u j)
    have h0 : (b2 b'.1 : ℝ) * uRad ≤ bFun ‖p (S.q 0)‖ := hlb 0
    have h1 : (b2 b'.2.2.1 : ℝ) * uRad ≤ bFun ‖p (S.q 1)‖ := hlb 1
    have h2 : (b2 b'.2.2.2.2.1 : ℝ) * uRad ≤ bFun ‖p (S.q 2)‖ := hlb 2
    have h3 : (b2 b'.2.2.2.2.2.2.1 : ℝ) * uRad ≤ bFun ‖p (S.q 3)‖ := hlb 3
    have h4 : (b2 b'.2.2.2.2.2.2.2.2.1 : ℝ) * uRad ≤ bFun ‖p (S.q 4)‖ := hlb 4
    rw [Fin.sum_univ_five, two_pi_eq_uRad, aOOR] at hsubB
    have hgtR : (360000 : ℝ) < 10 * (A_OO : ℝ) + (b2 b'.1 : ℝ) + (b2 b'.2.2.1 : ℝ)
        + (b2 b'.2.2.2.2.1 : ℝ) + (b2 b'.2.2.2.2.2.2.1 : ℝ) + (b2 b'.2.2.2.2.2.2.2.2.1 : ℝ) := by exact_mod_cast hchk
    nlinarith [uRad_pos]
  | I =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp only [chkTree2, inBox2_not_empty hb', Bool.false_or, ltN_true_iff, nat_add_eq] at hchk
    set b' := tightenBox b
    have hba : ∀ j : Fin 5, (boxAng2 (getB b' j.1).1 (getB b' j.1).2 (getB b' (j + 1).1).1 (getB b' (j + 1).1).2 : ℝ) * uRad
        ≤ ang ‖p (S.q j)‖ ‖p (S.q (j + 1))‖ := fun j => by
      have ⟨p1l, p1u, p1m⟩ := inBox2_getB hb' j.1 j.2
      have ⟨p2l, p2u, p2m⟩ := inBox2_getB hb' (j + 1).1 (j + 1).2
      simp only [Fin.eta] at p1l p1u p2l p2u
      exact boxAng2_sound (by omega) p1m (by omega) p2m
        (le_trans (g2_div_le p1l (by omega)) (hcell j).1) (le_trans (hcell j).2.le (g2_div_le (by omega) p1m))
        (le_trans (g2_div_le p2l (by omega)) (hcell (j + 1)).1) (le_trans (hcell (j + 1)).2.le (g2_div_le (by omega) p2m))
    have h0 : (boxAng2 b'.1 b'.2.1 b'.2.2.1 b'.2.2.2.1 : ℝ) * uRad ≤ ang ‖p (S.q 0)‖ ‖p (S.q 1)‖ := hba 0
    have h1 : (boxAng2 b'.2.2.1 b'.2.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.1 : ℝ) * uRad ≤ ang ‖p (S.q 1)‖ ‖p (S.q 2)‖ := hba 1
    have h2 : (boxAng2 b'.2.2.2.2.1 b'.2.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1 : ℝ) * uRad ≤ ang ‖p (S.q 2)‖ ‖p (S.q 3)‖ := hba 2
    have h3 : (boxAng2 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2 : ℝ) * uRad ≤ ang ‖p (S.q 3)‖ ‖p (S.q 4)‖ := hba 3
    have h4 : (boxAng2 b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2 b'.1 b'.2.1 : ℝ) * uRad ≤ ang ‖p (S.q 4)‖ ‖p (S.q 0)‖ := hba 4
    rw [Fin.sum_univ_five, two_pi_eq_uRad] at hsubI; simp only [Fin.reduceAdd] at hsubI
    have hgtR : (360000 : ℝ) < (boxAng2 b'.1 b'.2.1 b'.2.2.1 b'.2.2.2.1 : ℝ)
        + (boxAng2 b'.2.2.1 b'.2.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.1 : ℝ)
        + (boxAng2 b'.2.2.2.2.1 b'.2.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1 : ℝ)
        + (boxAng2 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2 : ℝ)
        + (boxAng2 b'.2.2.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.2 b'.1 b'.2.1 : ℝ) := by exact_mod_cast hchk
    nlinarith [uRad_pos]
  | J m e0 e1 e2 e3 e4 =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp only [chkTree2, inBox2_not_empty hb', Bool.false_or, Bool.and_eq_true, ltN_true_iff, nat_add_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hgt, he0⟩, he1⟩, he2⟩, he3⟩, he4⟩
    have hib0 := chkBoxIB_sound hb'.1 hb'.2.1 hb'.2.2.1 hb'.2.2.2.1 hb'.2.2.2.2.1 hb'.2.2.2.2.2.1 he0
      (hcell 0).1 (hcell 0).2.le (hcell 1).1 (hcell 1).2.le
    have hib1 := chkBoxIB_sound hb'.2.2.2.1 hb'.2.2.2.2.1 hb'.2.2.2.2.2.1
      hb'.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.1 he1 (hcell 1).1 (hcell 1).2.le (hcell 2).1 (hcell 2).2.le
    have hib2 := chkBoxIB_sound hb'.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.1
      hb'.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.2.1 he2 (hcell 2).1 (hcell 2).2.le (hcell 3).1 (hcell 3).2.le
    have hib3 := chkBoxIB_sound hb'.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.2.1
      hb'.2.2.2.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.2 he3 (hcell 3).1 (hcell 3).2.le (hcell 4).1 (hcell 4).2.le
    have hib4 := chkBoxIB_sound hb'.2.2.2.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hb'.1 hb'.2.1 hb'.2.2.1 he4 (hcell 4).1 (hcell 4).2.le (hcell 0).1 (hcell 0).2.le
    rw [Fin.sum_univ_five] at hsubB hsubI; simp only [Fin.reduceAdd] at hsubI
    have hcomb : 20 * aOOR + (((m * e0 : Nat) : ℝ) + ((m * e1 : Nat) : ℝ) + ((m * e2 : Nat) : ℝ)
        + ((m * e3 : Nat) : ℝ) + ((m * e4 : Nat) : ℝ)) * uRad ≤ 8 * Real.pi := by linarith
    rw [show 8 * Real.pi = (1440000 : ℝ) * uRad by rw [uRad]; ring, aOOR] at hcomb
    have hgtR : (1440000 : ℝ) < 20 * (A_OO : ℝ) + ((m * e0 : Nat) : ℝ) + ((m * e1 : Nat) : ℝ)
        + ((m * e2 : Nat) : ℝ) + ((m * e3 : Nat) : ℝ) + ((m * e4 : Nat) : ℝ) := by exact_mod_cast hgt
    nlinarith [uRad_pos]
  | T m ti y ls =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp only [chkTree2, inBox2_not_empty hb', Bool.false_or, Bool.and_eq_true, ltN_true_iff, nat_add_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨hti, hgt⟩, hdual⟩
    set y' := m * y; set ls' := ls.map (Nat.mul m)
    have ⟨_, _, hbound⟩ := chkArcsDual_sound S hb' hcell (tArcsT.at ti) ((tArcsT.at ti).map (fun _ => y')) ls'
      (hms_arc_le10 ti hti) hdual
    have hget_const : ∀ (l : List (Nat × Nat × List Nat)) (k : Nat), k < l.length →
        getNatL (l.map (fun _ => y')) k = y' := by
      intro l; induction l with | nil => intro _ hk; simp at hk | cons _ rest ihr => intro k hk; cases k with | zero => rfl | succ r => exact ihr r (by simp at hk; exact hk)
    have hsum10 : ∑ ai : Fin (tArcsT.at ti).length, (((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : ℝ) = 10 := by
      rw [← Nat.cast_sum]; exact_mod_cast hms_sum_arcs ti hti
    have hsum_yn : ∑ ai : Fin (tArcsT.at ti).length,
        (getNatL ((tArcsT.at ti).map (fun _ => y')) ai.1 : ℝ) * (((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : ℝ)
        = (y' : ℝ) * 10 := by
      have hc : ∑ ai : Fin (tArcsT.at ti).length,
          (getNatL ((tArcsT.at ti).map (fun _ => y')) ai.1 : ℝ) * (((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : ℝ)
          = ∑ ai : Fin (tArcsT.at ti).length,
          (y' : ℝ) * (((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : ℝ) :=
        Finset.sum_congr rfl (fun ai _ => by rw [hget_const _ ai.1 ai.2])
      rw [hc, ← Finset.mul_sum, hsum10]
    have hW := tArcs_sum_span S hti
    rw [hsum_yn] at hbound; rw [two_pi_eq_uRad] at hW
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero] at hbound
    have hgtR : (360000 : ℝ) < 10 * (y' : ℝ) + (sumNat ls' : ℝ) := by exact_mod_cast hgt
    nlinarith [uRad_pos]
  | P m C shY shL es =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp only [chkTree2, inBox2_not_empty hb', Bool.false_or] at hchk
    set C' := Nat.mul m C; set shY' := Nat.mul m shY; set shL' := Nat.mul m shL
    set es' := es.map (fun e => (e.1, e.2.1, e.2.2.1.map (Nat.mul m), e.2.2.2.map (Nat.mul m)))
    unfold chkLP at hchk; dsimp only [] at hchk
    simp only [Bool.and_eq_true, ltN_true_iff, leN_true_iff, nat_add_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hgt⟩, hentries⟩
    have hsum_es : ∀ (l : List (Nat × Nat × List Nat × List Nat)),
        chkLPEntries (tightenBox b) shY' shL' l = true →
        ((sumLPLn l : ℝ) + ∑ j : Fin 5, (S.ms j : ℝ) * (colSumNat j.1 l : ℝ)) * uRad
        ≤ ((sumLPW l : ℝ) * 360000 + (l.length : ℝ) * (10 * (shY' : ℝ)) + (countLPArcs l : ℝ) * (shL' : ℝ)) * uRad := by
      intro l; induction l with
      | nil => intro _; simp [sumLPLn, colSumNat, sumLPW, countLPArcs]
      | cons e rest ihr =>
        intro he; rcases e with ⟨ti, w, yns, lns⟩
        simp only [chkLPEntries, Bool.and_eq_true, ltN_true_iff] at he
        rcases he with ⟨⟨hti, hdual⟩, hrest_chk⟩
        have ⟨_, hl_len, hbound⟩ := chkArcsDual_sound S hb' hcell (tArcsT.at ti) yns lns (hms_arc_le10 ti hti) hdual
        have hW := tArcs_sum_span S hti
        have hsum10 : ∑ ai : Fin (tArcsT.at ti).length, (((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : ℝ) = 10 := by
          rw [← Nat.cast_sum]; exact_mod_cast hms_sum_arcs ti hti
        have hdu_eq : ∑ ai : Fin (tArcsT.at ti).length,
              (getNatL yns ai.1 : ℝ) * (((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : ℝ)
            = ∑ j : Fin 5, (S.ms j : ℝ) * (getNatL yns (getArcOf ti j.1) : ℝ) := by
          have h1 : ((∑ ai : Fin (tArcsT.at ti).length,
                getNatL yns ai.1 * ((tArcsT.at ti)[ai.1].2.2.map (fun j => S.ms (mod5 j))).sum : Nat) : ℝ)
              = ((∑ j : Fin 5, S.ms j * getNatL yns (getArcOf ti j.1) : Nat) : ℝ) := by
            exact_mod_cast tArcs_dual_sum (ms := S.ms) hti yns
          simpa [Nat.cast_sum, Nat.cast_mul] using h1
        rw [hdu_eq, hsum10, ← hl_len] at hbound; rw [two_pi_eq_uRad] at hW
        have h1_step : ((sumNat lns : ℝ) + ∑ j : Fin 5, (S.ms j : ℝ) * (getNatL yns (getArcOf ti j.1) : ℝ)) * uRad
            ≤ ((w : ℝ) * 360000 + 10 * (shY' : ℝ) + (lns.length : ℝ) * (shL' : ℝ)) * uRad := by
          have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w; nlinarith [uRad_pos]
        have hrec := ihr hrest_chk
        simp only [sumLPLn, colSumNat, sumLPW, countLPArcs, List.length_cons, nat_add_eq]
        have hcol_split : ∑ j : Fin 5, (S.ms j : ℝ) * ((getNatL yns (getArcOf ti j.1) + colSumNat j.1 rest : Nat) : ℝ)
            = (∑ j : Fin 5, (S.ms j : ℝ) * (getNatL yns (getArcOf ti j.1) : ℝ))
              + ∑ j : Fin 5, (S.ms j : ℝ) * (colSumNat j.1 rest : ℝ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hcol_split]; push_cast; linarith
    have hall_le := hsum_es es' hentries
    have hcol_lb : ∀ j : Fin 5, (C' : ℝ) + (es'.length : ℝ) * (shY' : ℝ) ≤ (colSumNat j.1 es' : ℝ) := fun j => by
      fin_cases j
      · exact_mod_cast hc0
      · exact_mod_cast hc1
      · exact_mod_cast hc2
      · exact_mod_cast hc3
      · exact_mod_cast hc4
    have hms_col : 10 * ((C' : ℝ) + (es'.length : ℝ) * (shY' : ℝ))
        ≤ ∑ j : Fin 5, (S.ms j : ℝ) * (colSumNat j.1 es' : ℝ) := by
      have h10 : ∑ j : Fin 5, (S.ms j : ℝ) = 10 := by rw [← Nat.cast_sum]; exact_mod_cast S.hms_sum
      calc 10 * ((C' : ℝ) + (es'.length : ℝ) * (shY' : ℝ))
          = ∑ j : Fin 5, (S.ms j : ℝ) * ((C' : ℝ) + (es'.length : ℝ) * (shY' : ℝ)) := by rw [← Finset.sum_mul, h10]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol_lb j) (Nat.cast_nonneg _)
    have hgtR : 360000 * (sumLPW es' : ℝ) + (countLPArcs es' : ℝ) * (shL' : ℝ)
        < 10 * (C' : ℝ) + (sumLPLn es' : ℝ) := by exact_mod_cast hgt
    nlinarith [uRad_pos]
  | U ts =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp only [chkTree2, inBox2_not_empty hb', Bool.false_or] at hchk
    unfold chkFullUnit at hchk; dsimp only [] at hchk
    simp only [Bool.and_eq_true, eqN_true_iff] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hall_ti, hu0⟩, hu1⟩, hu2⟩, hu3⟩, hu4⟩, hloops⟩
    set b' := tightenBox b
    rcases hb' with ⟨hb0l, hb0u, hb0m, hb1l, hb1u, hb1m, hb2l, hb2u, hb2m, hb3l, hb3u, hb3m, hb4l, hb4u, hb4m⟩
    have hc0 : c 0 = b'.1 := by omega
    have hc1 : c 1 = b'.2.2.1 := by omega
    have hc2 : c 2 = b'.2.2.2.2.1 := by omega
    have hc3 : c 3 = b'.2.2.2.2.2.2.1 := by omega
    have hc4 : c 4 = b'.2.2.2.2.2.2.2.2.1 := by omega
    have hms_tot : S.ms 0 + S.ms 1 + S.ms 2 + S.ms 3 + S.ms 4 = 10 := by
      have := S.hms_sum; simp [Fin.sum_univ_five] at this; omega
    have h3 := chkLoop_true (chkLoop_true (chkLoop_true (chkLoop_true hloops (S.ms 0) (by omega))
      (S.ms 1) (by simp; omega)) (S.ms 2) (by simp; omega)) (S.ms 3) (by simp; omega)
    simp only [nat_sub_eq, show 10 - S.ms 0 - S.ms 1 - S.ms 2 - S.ms 3 = S.ms 4 by omega] at h3
    have hex_ti : ∀ (l : List Nat) (f : Nat → List (Nat × Nat × (Nat × Nat × Nat × Nat) × List Nat)),
        anyCompiled (S.ms 0) (S.ms 1) (S.ms 2) (S.ms 3) (S.ms 4) (l.map f) = true →
        ∃ ti ∈ l, 360000 < evalCompiledArcs (S.ms 0) (S.ms 1) (S.ms 2) (S.ms 3) (S.ms 4) (f ti) := by
      intro l f; induction l with
      | nil => intro h; simp [anyCompiled] at h
      | cons x xs ih =>
        intro h; simp only [List.map_cons, anyCompiled, Bool.or_eq_true, ltN_true_iff] at h
        rcases h with hx | hxs
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨y, hy, hgt⟩ := ih hxs; exact ⟨y, by simp [hy], hgt⟩
    obtain ⟨ti, hti_mem, hgt360⟩ := hex_ti ts _ h3
    have hti26 : ti < 26 := (ltN_true_iff _ _).mp (List.all_eq_true.mp hall_ti ti hti_mem)
    have ⟨_, hall_a, _⟩ := chkTArcs_props hti26
    let lkp : Nat → Nat × Nat × (Nat × Nat × Nat × Nat) := fun idx => match idx with
      | 0 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 0 1
      | 1 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 0 2
      | 2 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 0 3
      | 3 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 0 4
      | 4 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 1 2
      | 5 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 1 3
      | 6 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 1 4
      | 7 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 2 3
      | 8 => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 2 4
      | _ => unitCellPair b'.1 b'.2.2.1 b'.2.2.2.2.1 b'.2.2.2.2.2.2.1 b'.2.2.2.2.2.2.2.2.1 3 4
    have hpair_le : ∀ x y : Fin 5, x ≠ y → ∀ m : Nat,
        let cp := lkp (pairIdx x.1 y.1)
        (phiVal m cp.1 cp.2.1 cp.2.2 : ℝ) * uRad ≤ phiExact m ‖p (S.q x)‖ ‖p (S.q y)‖ := by
      intro x y hxy m
      have hc_lt : ∀ j : Fin 5, c j < 35 := fun j => by
        match j with
        | ⟨0, _⟩ => exact lt_of_lt_of_le hb0u hb0m
        | ⟨1, _⟩ => exact lt_of_lt_of_le hb1u hb1m
        | ⟨2, _⟩ => exact lt_of_lt_of_le hb2u hb2m
        | ⟨3, _⟩ => exact lt_of_lt_of_le hb3u hb3m
        | ⟨4, _⟩ => exact lt_of_lt_of_le hb4u hb4m
      have hps : ∀ u v : Fin 5,
          let cp := unitCellPair (c 0) (c 1) (c 2) (c 3) (c 4) u.1 v.1
          (phiVal m cp.1 cp.2.1 cp.2.2 : ℝ) * uRad ≤ phiExact m ‖p (S.q u)‖ ‖p (S.q v)‖ := fun u v => by
        dsimp only [unitCellPair]
        have hu : (match u.1 with | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => c 3 | _ => c 4) = c u := by fin_cases u <;> rfl
        have hv : (match v.1 with | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => c 3 | _ => c 4) = c v := by fin_cases v <;> rfl
        simp only [hu, hv, nat_add_eq]
        exact phiVal_sound (hc_lt u) (hc_lt v) (hcell u).1 (hcell u).2.le (hcell v).1 (hcell v).2.le
      have hlkp_eq : ∀ u v : Fin 5, u.1 < v.1 →
          lkp (pairIdx u.1 v.1) = unitCellPair (c 0) (c 1) (c 2) (c 3) (c 4) u.1 v.1 := by
        intro u v huv
        dsimp only [lkp]
        rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4]
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        dsimp only [] at huv ⊢
        interval_cases u <;> interval_cases v <;> rfl
      have hsym_idx : pairIdx x.1 y.1 = pairIdx y.1 x.1 := by
        unfold pairIdx; rw [minN_eq, maxN_eq, minN_eq, maxN_eq, min_comm, max_comm]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
      · dsimp only []; rw [hlkp_eq x y hlt]; exact hps x y
      · dsimp only []; rw [hsym_idx, hlkp_eq y x hgt, phiExact_symm]; exact hps y x
    have heval_le : ∀ (arcs : List (Nat × Nat × List Nat)),
        (∀ arc ∈ arcs, arc.1 < 5 ∧ arc.2.1 < 5 ∧ arc.1 ≠ arc.2.1 ∧ (∀ j ∈ arc.2.2, j < 5)) →
        (evalCompiledArcs (S.ms 0) (S.ms 1) (S.ms 2) (S.ms 3) (S.ms 4)
          (arcs.map (fun arc => let cp := lkp (pairIdx arc.1 arc.2.1); (cp.1, cp.2.1, cp.2.2, arc.2.2))) : ℝ) * uRad
        ≤ (arcs.map (fun arc =>
            phiExact ((arc.2.2.map (fun j => S.ms (mod5 j))).sum) ‖p (S.q (mod5 arc.1))‖ ‖p (S.q (mod5 arc.2.1))‖)).sum := by
      intro arcs; induction arcs with
      | nil => intro _; simp [evalCompiledArcs]
      | cons arc rest ihr =>
        intro harcs; have ⟨ha, hbb, hne_ab, hsub5⟩ := harcs arc (by simp)
        have htl := ihr (fun x hx => harcs x (by simp [hx]))
        simp only [List.map_cons, evalCompiledArcs, List.sum_cons, nat_add_eq, Nat.cast_add, add_mul]
        have hhd := hpair_le ⟨arc.1, ha⟩ ⟨arc.2.1, hbb⟩ (fun h => hne_ab (congrArg Fin.val h))
          ((arc.2.2.map (fun j => S.ms (mod5 j))).sum)
        rw [sumArcM_eq (ms := S.ms) arc.2.2 hsub5,
          show mod5 arc.1 = ⟨arc.1, ha⟩ by ext; simp [mod5, Nat.mod_eq_of_lt ha],
          show mod5 arc.2.1 = ⟨arc.2.1, hbb⟩ by ext; simp [mod5, Nat.mod_eq_of_lt hbb]]
        linarith
    have hti_valid : ∀ arc ∈ tArcsT.at ti, arc.1 < 5 ∧ arc.2.1 < 5 ∧ arc.1 ≠ arc.2.1 ∧ (∀ j ∈ arc.2.2, j < 5) :=
      fun arc harc => by
        have ⟨ha, hbb, hne, hpath⟩ := hall_a arc harc
        exact ⟨ha, hbb, hne, fun j hj => by rw [hpath] at hj; exact cycPath5_lt5 _ _ ha j hj⟩
    have hle_W := heval_le (tArcsT.at ti) hti_valid
    have hW := tArcs_sum_span S hti26
    rw [two_pi_eq_uRad] at hW
    have hgtR : (360000 : ℝ) < (evalCompiledArcs (S.ms 0) (S.ms 1) (S.ms 2) (S.ms 3) (S.ms 4)
        ((tArcsT.at ti).map (fun arc => let cp := lkp (pairIdx arc.1 arc.2.1); (cp.1, cp.2.1, cp.2.2, arc.2.2))) : ℝ) := by
      exact_mod_cast hgt360
    have hmul := mul_lt_mul_of_pos_right hgtR uRad_pos
    linarith
  | S k mid tl tr ihl ihr =>
    intro b hb hchk
    have hb' := tightenBox_inBox2 hb hcell hmin0 h14 hsum2
    simp only [chkTree2, inBox2_not_empty hb', Bool.false_or, Bool.and_eq_true, ltN_true_iff] at hchk
    rcases hchk with ⟨⟨⟨hlo, hhi⟩, htl⟩, htr⟩
    set b' := tightenBox b
    let keff : Fin 5 := if hk : k < 5 then ⟨k, hk⟩ else 4
    have hget_eff : (getB b' k).1 ≤ c keff ∧ c keff < (getB b' k).2 ∧ (getB b' k).2 ≤ 35 := by
      by_cases hk5' : k < 5
      · simp only [keff, dif_pos hk5']; exact inBox2_getB hb' k hk5'
      · simp only [keff, dif_neg hk5']
        have hg4 : getB b' k = getB b' 4 := by
          unfold getB; match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl
        rw [hg4]; exact inBox2_getB hb' 4 (by omega)
    have hset_eff : ∀ l u : Nat, l ≤ c keff → c keff < u → u ≤ 35 → inBox2 (setB b' k l u) c := by
      intro l u hl hu hu35
      by_cases hk5' : k < 5
      · simp only [keff, dif_pos hk5'] at hl hu
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk' with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hl, hu, hu35, hb'.2.2.2⟩
        · exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hl, hu, hu35, hb'.2.2.2.2.2.2⟩
        · exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1, hl, hu, hu35, hb'.2.2.2.2.2.2.2.2.2⟩
        · exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1,
            hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.1, hl, hu, hu35, hb'.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1,
            hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.1,
            hb'.2.2.2.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.2.2.2.1, hl, hu, hu35⟩
      · simp only [keff, dif_neg hk5'] at hl hu
        have hs4 : setB b' k l u = setB b' 4 l u := by
          unfold setB; match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl
        rw [hs4]
        exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1, hb'.2.2.2.2.2.1,
          hb'.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.1,
          hb'.2.2.2.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.2.2.2.1, hl, hu, hu35⟩
    by_cases hcmp : c keff < mid
    · exact ihl (setB b' k (getB b' k).1 mid) (hset_eff _ _ hget_eff.1 hcmp (by omega)) htl
    · exact ihr (setB b' k mid (getB b' k).2) (hset_eff _ _ (by omega) hget_eff.2.1 hget_eff.2.2) htr
lemma no_packing_part2 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hk5 : (innerSet p).card = 5)
    (hlo : ∀ i ∈ innerSet p, (95 / 100 : ℝ) ≤ ‖p i‖)
    (h1645 : ∃ i ∈ innerSet p, ‖p i‖ < 1645 / 1000) : False := by
  have hhi := inner_lt_2225_of_k5 hp hk5
  obtain ⟨S0⟩ := sector_partition_5 hp hk5 hlo hhi
  obtain ⟨S, hmin0, h14⟩ := sector5_normalized S0
  have hge := grid_ends
  have hcell_ex : ∀ j : Fin 5, ∃ cj < 35,
      (g2 cj : ℝ) / 1000000 ≤ ‖p (S.q j)‖ ∧ ‖p (S.q j)‖ < (g2 (cj + 1) : ℝ) / 1000000 := fun j =>
    cell_assign_grid (n := 35) (g := g2) (r := ‖p (S.q j)‖) (fun k hk => g2_strictMono_step hk)
      (by rw [hge.2.2.2.2.2.2.2.2.1]; linarith [hlo _ (S.hq_in j)])
      (by rw [hge.2.2.2.2.2.2.2.2.2.2.1]; linarith [hhi _ (S.hq_in j)])
  classical
  let c : Fin 5 → Nat := fun j => (hcell_ex j).choose
  have hcell : ∀ j : Fin 5, c j < 35 ∧
      (g2 (c j) : ℝ) / 1000000 ≤ ‖p (S.q j)‖ ∧ ‖p (S.q j)‖ < (g2 (c j + 1) : ℝ) / 1000000 :=
    fun j => (hcell_ex j).choose_spec
  have hc0_lt16 : c 0 < 16 := by
    obtain ⟨i, hi, hi1645⟩ := h1645
    have himg : Finset.univ.image S.q = innerSet p :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact S.hq_in j)
        (by rw [Finset.card_image_of_injective _ S.hq_inj, Finset.card_univ, Fintype.card_fin, hk5])
    rw [← himg] at hi; rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    have hr0_lt : ‖p (S.q 0)‖ < 1645 / 1000 := lt_of_le_of_lt (hmin0 j) hi1645
    by_contra hge16; push Not at hge16
    have h1 : 1645000 ≤ g2 (c 0) := by rw [← hge.2.2.2.2.2.2.2.2.2.1]; exact g2_mono hge16 (by have := (hcell 0).1; omega)
    have h2 : (1645000 : ℝ) ≤ (g2 (c 0) : ℝ) := by exact_mod_cast h1
    linarith [(hcell 0).2.1]
  have hroot : inBox2 (0, 16, 0, 35, 0, 35, 0, 35, 0, 35) c := by
    dsimp only [inBox2]
    exact ⟨Nat.zero_le _, hc0_lt16, by omega, Nat.zero_le _, (hcell 1).1, le_rfl,
      Nat.zero_le _, (hcell 2).1, le_rfl, Nat.zero_le _, (hcell 3).1, le_rfl,
      Nat.zero_le _, (hcell 4).1, le_rfl⟩
  exact chkTree2_sound hp hk5 S hmin0 h14 (fun j => (hcell j).2) tree2 _ hroot t_tree2
noncomputable def hR (r : ℝ) : ℝ := ang r rho15
noncomputable def aOOR15 : ℝ := ang rho15 rho15
lemma gCos_rIn_rho15_bounds :
    (942629 / 1000000 : ℝ) ≤ gCos rIn rho15 ∧ gCos rIn rho15 ≤ 942630 / 1000000 := by
  have ⟨hr1, hr2⟩ := rIn_bounds; have ⟨hρ1, hρ2⟩ := rho15_bounds
  rw [gCos]; constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith
lemma hR_eq_arccos {r : ℝ} (h1 : (1645 / 1000 : ℝ) ≤ r) (h2 : r ≤ 2225 / 1000) :
    hR r = Real.arccos (gCos r rho15) := by
  have ⟨hρ1, hρ2⟩ := rho15_bounds
  have hg_ge : -1 ≤ gCos r rho15 := by rw [gCos, le_div_iff₀ (by positivity)]; nlinarith
  have hg_le : gCos r rho15 ≤ 1 := by rw [gCos, div_le_iff₀ (by positivity)]; nlinarith
  unfold hR ang; rw [min_eq_right hg_le, max_eq_right hg_ge]
lemma ang_eq_arccos_6b {r1 r2 : ℝ}
    (h1l : (1645 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ 2225 / 1000)
    (h2l : (1645 / 1000 : ℝ) ≤ r2) (h2u : r2 ≤ 2225 / 1000) :
    ang r1 r2 = Real.arccos (gCos r1 r2) := by
  have hg_ge : -1 ≤ gCos r1 r2 := by rw [gCos, le_div_iff₀ (by positivity)]; nlinarith
  have hg_le : gCos r1 r2 ≤ 1 := by rw [gCos, div_le_iff₀ (by positivity)]; nlinarith
  unfold ang; rw [min_eq_right hg_le, max_eq_right hg_ge]
lemma h0_bounds : (34037 / 100000 : ℝ) ≤ hR rIn ∧ hR rIn ≤ 34038 / 100000 := by
  have ⟨hr1, hr2⟩ := rIn_bounds
  rw [hR_eq_arccos (by linarith) (by linarith)]
  have ⟨hg1, hg2⟩ := gCos_rIn_rho15_bounds
  have hpi := Real.pi_gt_three
  constructor
  · apply arccos_ge_of_poly14 (by norm_num) (by linarith)
    have hpoly : (942630 / 1000000 : ℝ) ≤ 1 - (34037 / 100000 : ℝ) ^ 2 / 2 + (34037 / 100000) ^ 4 / 24
      - (34037 / 100000) ^ 6 / 720 + (34037 / 100000) ^ 8 / 40320 - (34037 / 100000) ^ 10 / 3628800
      + (34037 / 100000) ^ 12 / 479001600 - (34037 / 100000) ^ 14 / 87178291200 := by norm_num
    linarith
  · apply arccos_le_of_poly12 (by norm_num) (by linarith)
    have hpoly : 1 - (34038 / 100000 : ℝ) ^ 2 / 2 + (34038 / 100000) ^ 4 / 24
      - (34038 / 100000) ^ 6 / 720 + (34038 / 100000) ^ 8 / 40320 - (34038 / 100000) ^ 10 / 3628800
      + (34038 / 100000) ^ 12 / 479001600 ≤ (942629 / 1000000 : ℝ) := by norm_num
    linarith
lemma arccos_08519_ge : (5511 / 10000 : ℝ) ≤ Real.arccos (8519 / 10000) :=
  arccos_ge_of_poly14 (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)
lemma arccos_09228_ge : (3955 / 10000 : ℝ) ≤ Real.arccos (9228 / 10000) :=
  arccos_ge_of_poly14 (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)
lemma arccos_09587_ge : (28836 / 100000 : ℝ) ≤ Real.arccos (9587 / 10000) :=
  arccos_ge_of_poly14 (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)
lemma arccos_0260_ge : (130775 / 100000 : ℝ) ≤ Real.arccos (260 / 1000) :=
  arccos_ge_of_poly14 (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)
lemma arccos_0370_ge : (1191755 / 1000000 : ℝ) ≤ Real.arccos (370 / 1000) :=
  arccos_ge_of_poly14 (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)
lemma gCos_r_rho15_sub (r : ℝ) (hr : 0 < r) :
    gCos rIn rho15 - gCos r rho15 = (rho15 ^ 2 - 4 - rIn * r) * (r - rIn) / (2 * rIn * rho15 * r) := by
  have hr0 : rIn ≠ 0 := rIn_pos.ne'; have hρ0 : rho15 ≠ 0 := rho15_pos.ne'
  rw [gCos, gCos]; field_simp [hr.ne', hr0, hρ0]; ring
lemma hR_sub_ge_pieceA {r : ℝ} (h1 : rIn ≤ r) (h2 : r ≤ 2225 / 1000) :
    (35 / 100 : ℝ) * (r - rIn) ≤ hR r - hR rIn := by
  have ⟨hr1, hr2⟩ := rIn_bounds; have ⟨hρ1, hρ2⟩ := rho15_bounds
  have hrIn0 : 0 < rIn := rIn_pos; have hρ0 : 0 < rho15 := rho15_pos; have hr0 : 0 < r := by linarith
  have hden0 : 0 < 2 * rIn * rho15 * r := by positivity
  rw [hR_eq_arccos (by linarith) h2, hR_eq_arccos (by linarith) (by linarith)]
  have hge_a : (8519 / 10000 : ℝ) ≤ gCos r rho15 := by
    rw [gCos, le_div_iff₀ (by positivity)]; nlinarith
  have hle_x0 : gCos r rho15 ≤ gCos rIn rho15 := by
    have hsub := gCos_r_rho15_sub r hr0
    have hnum : 0 ≤ (rho15 ^ 2 - 4 - rIn * r) * (r - rIn) := mul_nonneg (by nlinarith) (by linarith)
    linarith [div_nonneg hnum hden0.le]
  have hx0_le1 : gCos rIn rho15 ≤ 1 := by linarith [gCos_rIn_rho15_bounds.2]
  have hsec := arccos_ge_left_secant (a := 8519 / 10000) (x0 := gCos rIn rho15) (x := gCos r rho15) (S_lo := 232 / 100)
    (by norm_num) hge_a hle_x0 hx0_le1 (by
      have hh0 := h0_bounds.2; rw [hR_eq_arccos (by linarith) (by linarith)] at hh0
      linarith [arccos_08519_ge, gCos_rIn_rho15_bounds.2])
  have hdiff := gCos_r_rho15_sub r hr0
  have hsl : (35 / 100 : ℝ) * (r - rIn) ≤ (232 / 100) * (gCos rIn rho15 - gCos r rho15) := by
    rw [hdiff, show (232 / 100 : ℝ) * ((rho15 ^ 2 - 4 - rIn * r) * (r - rIn) / (2 * rIn * rho15 * r))
      = ((232 / 100) * (rho15 ^ 2 - 4 - rIn * r) / (2 * rIn * rho15 * r)) * (r - rIn) by ring]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [le_div_iff₀ hden0]
    have hprod_hi : rIn * rho15 ≤ (17013017 / 10000000) * (35213570 / 10000000) := by nlinarith
    have hr_prod : rIn * rho15 * r ≤ (17013017 / 10000000) * (35213570 / 10000000) * r := by nlinarith
    nlinarith
  linarith
lemma hR_sub_ge_pieceC_pos {r : ℝ} (h1 : rIn ≤ r) (h2 : r ≤ 178 / 100) :
    (697 / 1000 : ℝ) * (r - rIn) ≤ hR r - hR rIn := by
  have ⟨hr1, hr2⟩ := rIn_bounds; have ⟨hρ1, hρ2⟩ := rho15_bounds
  have hrIn0 : 0 < rIn := rIn_pos; have hρ0 : 0 < rho15 := rho15_pos; have hr0 : 0 < r := by linarith
  have hden0 : 0 < 2 * rIn * rho15 * r := by positivity
  rw [hR_eq_arccos (by linarith) (by linarith), hR_eq_arccos (by linarith) (by linarith)]
  have hge_a : (9228 / 10000 : ℝ) ≤ gCos r rho15 := by
    rw [gCos, le_div_iff₀ (by positivity)]; nlinarith
  have hle_x0 : gCos r rho15 ≤ gCos rIn rho15 := by
    have hsub := gCos_r_rho15_sub r hr0
    have hnum : 0 ≤ (rho15 ^ 2 - 4 - rIn * r) * (r - rIn) := mul_nonneg (by nlinarith) (by linarith)
    linarith [div_nonneg hnum hden0.le]
  have hsec := arccos_ge_left_secant (a := 9228 / 10000) (x0 := gCos rIn rho15) (x := gCos r rho15) (S_lo := 2775 / 1000)
    (by norm_num) hge_a hle_x0 (by linarith [gCos_rIn_rho15_bounds.2]) (by
      have hh0 := h0_bounds.2; rw [hR_eq_arccos (by linarith) (by linarith)] at hh0
      linarith [arccos_09228_ge, gCos_rIn_rho15_bounds.2])
  have hdiff := gCos_r_rho15_sub r hr0
  have hsl : (697 / 1000 : ℝ) * (r - rIn) ≤ (2775 / 1000) * (gCos rIn rho15 - gCos r rho15) := by
    rw [hdiff, show (2775 / 1000 : ℝ) * ((rho15 ^ 2 - 4 - rIn * r) * (r - rIn) / (2 * rIn * rho15 * r))
      = ((2775 / 1000) * (rho15 ^ 2 - 4 - rIn * r) / (2 * rIn * rho15 * r)) * (r - rIn) by ring]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [le_div_iff₀ hden0]
    have hprod_hi : rIn * rho15 ≤ (17013017 / 10000000) * (35213570 / 10000000) := by nlinarith
    have hr_prod : rIn * rho15 * r ≤ (17013017 / 10000000) * (35213570 / 10000000) * r := by nlinarith
    nlinarith
  linarith
lemma hR_sub_le_pieceC_neg {r : ℝ} (h1 : (1645 / 1000 : ℝ) ≤ r) (h2 : r ≤ rIn) :
    hR rIn - hR r ≤ (921 / 1000 : ℝ) * (rIn - r) := by
  have ⟨hr1, hr2⟩ := rIn_bounds; have ⟨hρ1, hρ2⟩ := rho15_bounds
  have hrIn0 : 0 < rIn := rIn_pos; have hρ0 : 0 < rho15 := rho15_pos; have hr0 : 0 < r := by linarith
  have hden0 : 0 < 2 * rIn * rho15 * r := by positivity
  rw [hR_eq_arccos h1 (by linarith), hR_eq_arccos (by linarith) (by linarith)]
  have hle_b : gCos r rho15 ≤ 9587 / 10000 := by
    rw [gCos, div_le_iff₀ (by positivity)]; nlinarith
  have hge_x0 : gCos rIn rho15 ≤ gCos r rho15 := by
    have hsub := gCos_r_rho15_sub r hr0
    have hnum : (rho15 ^ 2 - 4 - rIn * r) * (r - rIn) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
    linarith [div_nonpos_of_nonpos_of_nonneg hnum hden0.le]
  have hsec := arccos_ge_right_secant (x0 := gCos rIn rho15) (b := 9587 / 10000) (x := gCos r rho15) (S_hi := 3238 / 1000)
    (by linarith [gCos_rIn_rho15_bounds.1]) hge_x0 hle_b (by norm_num) (by
      have hh0 := h0_bounds.2; rw [hR_eq_arccos (by linarith) (by linarith)] at hh0
      linarith [arccos_09587_ge, gCos_rIn_rho15_bounds.2])
  have hdiff := gCos_r_rho15_sub r hr0
  have hsl : (3238 / 1000 : ℝ) * (gCos r rho15 - gCos rIn rho15) ≤ (921 / 1000) * (rIn - r) := by
    have hneg : gCos r rho15 - gCos rIn rho15 = (rho15 ^ 2 - 4 - rIn * r) * (rIn - r) / (2 * rIn * rho15 * r) := by
      have : -((rho15 ^ 2 - 4 - rIn * r) * (r - rIn) / (2 * rIn * rho15 * r))
        = (rho15 ^ 2 - 4 - rIn * r) * (rIn - r) / (2 * rIn * rho15 * r) := by ring
      linarith
    rw [hneg, show (3238 / 1000 : ℝ) * ((rho15 ^ 2 - 4 - rIn * r) * (rIn - r) / (2 * rIn * rho15 * r))
      = ((3238 / 1000) * (rho15 ^ 2 - 4 - rIn * r) / (2 * rIn * rho15 * r)) * (rIn - r) by ring]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [div_le_iff₀ hden0]
    have hprod_lo : (17013016 / 10000000 : ℝ) * (35213569 / 10000000) ≤ rIn * rho15 := by nlinarith
    have hr_prod : (17013016 / 10000000 : ℝ) * (35213569 / 10000000) * r ≤ rIn * rho15 * r := by nlinarith
    nlinarith
  linarith
lemma gCos_rIn_sub_pair (r1 r2 : ℝ) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    c72 - gCos r1 r2 = (4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2) / (2 * rIn ^ 2 * r1 * r2) := by
  have hc : c72 = 1 - 2 / rIn ^ 2 := by
    have h1 := c72_mul_rIn_sq; have hr0 : rIn ≠ 0 := rIn_pos.ne'
    field_simp [hr0]; linarith
  rw [hc, gCos]; have hr0 : rIn ≠ 0 := rIn_pos.ne'
  field_simp [hr0, hr1.ne', hr2.ne']; ring
lemma ang_sub_ge_pieceB {r1 r2 : ℝ}
    (h1l : (1645 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ rIn)
    (h2l : (1645 / 1000 : ℝ) ≤ r2) (h2u : r2 ≤ rIn) :
    (35 / 100 : ℝ) * ((rIn - r1) + (rIn - r2)) ≤ ang r1 r2 - 2 * Real.pi / 5 := by
  have ⟨hrlo, hrhi⟩ := rIn_bounds; have ⟨hs1, hs2⟩ := s5_bounds
  have hc72_bounds : (309016 / 1000000 : ℝ) < c72 ∧ c72 < 309018 / 1000000 := by
    rw [c72]; constructor <;> linarith
  have hpi_hi : 2 * Real.pi / 5 < 1256638 / 1000000 := by linarith [Real.pi_lt_d20]
  rw [ang_eq_arccos_6b h1l (by linarith) h2l (by linarith)]
  have hg_ge : (260 / 1000 : ℝ) ≤ gCos r1 r2 := by
    rw [gCos, le_div_iff₀ (by positivity)]
    have : 0 ≤ (r1 - r2) ^ 2 := sq_nonneg _
    nlinarith
  set a := rIn - r1; set b := rIn - r2
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha_hi : a ≤ 564 / 10000 := by linarith
  have hb_hi : b ≤ 564 / 10000 := by linarith
  have hnum_eq : 4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2
      = 4 * rIn * (a + b) - 4 * a * b - rIn ^ 2 * (a - b) ^ 2 := by
    simp only [a, b]; ring
  have hquad_le : 4 * a * b + rIn ^ 2 * (a - b) ^ 2 ≤ 3 * (a + b) ^ 2 := by
    have hr2_le : rIn ^ 2 ≤ 3 := by nlinarith
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have hnum_ge : (646 / 100 : ℝ) * (a + b) ≤ 4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2 := by
    rw [hnum_eq]
    have hsq_lin : (a + b) ^ 2 ≤ (1128 / 10000 : ℝ) * (a + b) := by nlinarith
    nlinarith
  have hg_le : gCos r1 r2 ≤ c72 := by
    have hd := gCos_rIn_sub_pair r1 r2 (by linarith) (by linarith)
    have hden : 0 < 2 * rIn ^ 2 * r1 * r2 := by have := rIn_pos; positivity
    linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2) hden.le]
  have harc_c72 : Real.arccos c72 = 2 * Real.pi / 5 := by
    rw [← cos_two_pi_div_five, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hsec := arccos_ge_left_secant (a := 260 / 1000) (x0 := c72) (x := gCos r1 r2) (S_lo := 1042 / 1000)
    (by norm_num) hg_ge hg_le (by linarith) (by rw [harc_c72]; linarith [arccos_0260_ge])
  rw [harc_c72] at hsec
  have hr2_hi : rIn ^ 2 ≤ 2895 / 1000 := by nlinarith
  have hr12_hi : r1 * r2 ≤ 2895 / 1000 := by nlinarith
  have hden_le : 2 * rIn ^ 2 * r1 * r2 ≤ 168 / 10 := by
    have h1 : 2 * rIn ^ 2 * r1 * r2 = 2 * (rIn ^ 2) * (r1 * r2) := by ring
    nlinarith [sq_nonneg rIn]
  have hdiv_ge : (35 / 100 : ℝ) * (a + b) ≤ (1042 / 1000) * (c72 - gCos r1 r2) := by
    rw [gCos_rIn_sub_pair r1 r2 (by linarith) (by linarith)]
    rw [show (1042 / 1000 : ℝ) * ((4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2) / (2 * rIn ^ 2 * r1 * r2))
      = ((1042 / 1000) * (4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2)) / (2 * rIn ^ 2 * r1 * r2) by ring]
    rw [le_div_iff₀ (by have := rIn_pos; positivity)]; nlinarith
  linarith
lemma case6b_pieceC_secants {r1 r2 : ℝ}
    (h1l : (1645 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ rIn)
    (h2l : rIn ≤ r2) (h2u : r2 ≤ 178 / 100) :
    let D := 2 * rIn ^ 2 * r1 * r2
    let N := 4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2
    (162 / 10 : ℝ) ≤ D ∧ D ≤ 1756 / 100 ∧
    (0 ≤ N → (1042 / 1000 : ℝ) * (N / D) ≤ ang r1 r2 - 2 * Real.pi / 5) ∧
    (N ≤ 0 → (1064 / 1000 : ℝ) * (N / D) ≤ ang r1 r2 - 2 * Real.pi / 5) := by
  have ⟨hrlo, hrhi⟩ := rIn_bounds; have ⟨hs1, hs2⟩ := s5_bounds
  have hrIn0 : 0 < rIn := rIn_pos
  have hr1_pos : 0 < r1 := by linarith
  have hr2_pos : 0 < r2 := by linarith
  have hc72_bounds : (309016 / 1000000 : ℝ) < c72 ∧ c72 < 309018 / 1000000 := by
    rw [c72]; constructor <;> linarith
  have hpi_lo : 1256637 / 1000000 < 2 * Real.pi / 5 := by linarith [Real.pi_gt_d20]
  have hpi_hi : 2 * Real.pi / 5 < 1256638 / 1000000 := by linarith [Real.pi_lt_d20]
  have hr2_lo : (2894 / 1000 : ℝ) ≤ rIn ^ 2 := by nlinarith
  have hr2_hi : rIn ^ 2 ≤ 2895 / 1000 := by nlinarith
  have hr12_lo : (2798 / 1000 : ℝ) ≤ r1 * r2 := by nlinarith
  have hr12_hi : r1 * r2 ≤ 3030 / 1000 := by nlinarith
  set D := 2 * rIn ^ 2 * r1 * r2
  have hD_lo : (162 / 10 : ℝ) ≤ D := by
    have : D = 2 * (rIn ^ 2) * (r1 * r2) := by simp only [D]; ring
    nlinarith
  have hD_hi : D ≤ 1756 / 100 := by
    have : D = 2 * (rIn ^ 2) * (r1 * r2) := by simp only [D]; ring
    nlinarith
  have hD_pos : 0 < D := by linarith
  have hg_ge : (260 / 1000 : ℝ) ≤ gCos r1 r2 := by
    rw [gCos, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (r1 - r2)]
  have hg_le : gCos r1 r2 ≤ 370 / 1000 := by
    rw [gCos, div_le_iff₀ (by positivity)]
    have h1 : (r1 - r2) ^ 2 ≤ (178 / 100 - 1645 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have harc_c72 : Real.arccos c72 = 2 * Real.pi / 5 := by
    rw [← cos_two_pi_div_five, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [ang_eq_arccos_6b h1l (by linarith) (by linarith) (by linarith)]
  set N := 4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2
  have hdg : c72 - gCos r1 r2 = N / D := gCos_rIn_sub_pair r1 r2 hr1_pos hr2_pos
  refine ⟨hD_lo, hD_hi, ?_, ?_⟩
  · intro hN0
    have hle : gCos r1 r2 ≤ c72 := by linarith [div_nonneg hN0 hD_pos.le]
    have hs := arccos_ge_left_secant (a := 260 / 1000) (x0 := c72) (x := gCos r1 r2) (S_lo := 1042 / 1000)
      (by norm_num) hg_ge hle (by linarith) (by rw [harc_c72]; linarith [arccos_0260_ge])
    rw [harc_c72, hdg] at hs; linarith
  · intro hN0
    have hge : c72 ≤ gCos r1 r2 := by linarith [div_nonpos_of_nonpos_of_nonneg hN0 hD_pos.le]
    have hs := arccos_ge_right_secant (x0 := c72) (b := 370 / 1000) (x := gCos r1 r2) (S_hi := 1064 / 1000)
      (by linarith) hge hg_le (by norm_num) (by rw [harc_c72]; linarith [arccos_0370_ge])
    rw [harc_c72] at hs
    have : gCos r1 r2 - c72 = -(N / D) := by linarith
    linarith
lemma case6b_pieceC_ang {r1 r2 : ℝ}
    (h1l : (1645 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ rIn)
    (h2l : rIn ≤ r2) (h2u : r2 ≤ 178 / 100)
    (hslope : r2 - rIn ≤ (29 / 25 : ℝ) * (rIn - r1)) :
    (35 / 100 : ℝ) * |(r1 - rIn) + (r2 - rIn)| - (172 / 1000 : ℝ) * min (rIn - r1) (r2 - rIn)
      ≤ ang r1 r2 - 2 * Real.pi / 5 := by
  have ⟨hrlo, hrhi⟩ := rIn_bounds
  have hr2_hi : rIn ^ 2 ≤ 2895 / 1000 := by nlinarith
  have ⟨hD_lo, hD_hi, hsec_pos, hsec_neg⟩ := case6b_pieceC_secants h1l h1u h2l h2u
  set a := rIn - r1; set b := r2 - rIn
  set D := 2 * rIn ^ 2 * r1 * r2
  set N := 4 * rIn ^ 2 - 4 * r1 * r2 - rIn ^ 2 * (r1 - r2) ^ 2
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha_hi : a ≤ 564 / 10000 := by linarith
  have hD_pos : 0 < D := by linarith
  have hN_eq : N = 4 * rIn * (a - b) + 4 * a * b - rIn ^ 2 * (a + b) ^ 2 := by
    simp only [N, a, b]; ring
  have habs_eq : (r1 - rIn) + (r2 - rIn) = b - a := by simp only [a, b]; ring
  rw [habs_eq]
  by_cases hba : b ≤ a
  · rw [abs_of_nonpos (by linarith : b - a ≤ 0), min_eq_right hba]
    have hN_lb : (6478 / 1000 : ℝ) * a - (7132 / 1000 : ℝ) * b ≤ N := by
      have hsq : (a + b) ^ 2 ≤ (1128 / 10000 : ℝ) * (a + b) := by
        have h1 : a + b ≤ 1128 / 10000 := by linarith
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a + b by linarith); linarith
      have h4ab : 0 ≤ 4 * a * b := mul_nonneg (mul_nonneg (by norm_num) ha0) hb0
      have hsub : (6805 / 1000 : ℝ) * (a - b) ≤ 4 * rIn * (a - b) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hq1 : rIn ^ 2 * (a + b) ^ 2 ≤ (2895 / 1000 : ℝ) * (a + b) ^ 2 :=
        mul_le_mul_of_nonneg_right hr2_hi (sq_nonneg _)
      have hq2 : (2895 / 1000 : ℝ) * (a + b) ^ 2 ≤ (2895 / 1000 : ℝ) * ((1128 / 10000 : ℝ) * (a + b)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      linarith
    rcases le_total 0 N with hN0 | hN0
    · refine le_trans ?_ (hsec_pos hN0)
      by_cases hrhs : 0 ≤ (35 / 100 : ℝ) * -(b - a) - (172 / 1000) * b
      · rw [show (1042 / 1000 : ℝ) * (N / D) = ((1042 / 1000) * N) / D by ring, le_div_iff₀ hD_pos]
        have h1 := mul_le_mul_of_nonneg_left hD_hi hrhs
        linarith
      · linarith [div_nonneg hN0 hD_pos.le]
    · refine le_trans ?_ (hsec_neg hN0)
      rw [show (1064 / 1000 : ℝ) * (N / D) = ((1064 / 1000) * N) / D by ring, le_div_iff₀ hD_pos]
      have hrhs_neg : (35 / 100 : ℝ) * -(b - a) - (172 / 1000) * b ≤ 0 := by linarith
      have h1 := mul_le_mul_of_nonpos_left hD_lo hrhs_neg
      linarith
  · push Not at hba
    rw [abs_of_pos (by linarith : 0 < b - a), min_eq_left hba.le]
    have hrhs_neg : (35 / 100 : ℝ) * (b - a) - (172 / 1000) * a ≤ 0 := by linarith
    rcases le_total 0 N with hN0 | hN0
    · exact le_trans (by linarith [div_nonneg hN0 hD_pos.le]) (hsec_pos hN0)
    · refine le_trans ?_ (hsec_neg hN0)
      have hN_lb : (6269 / 1000 : ℝ) * a - (6806 / 1000 : ℝ) * b ≤ N := by
        have hlin1 : (6806 / 1000 : ℝ) * (a - b) ≤ 4 * rIn * (a - b) :=
          mul_le_mul_of_nonpos_right (by linarith) (by linarith)
        have hab_le : a + b ≤ 216 / 100 * a := by linarith
        have hab2 : (a + b) ^ 2 ≤ (216 / 100 * a) ^ 2 := by
          have := mul_le_mul hab_le hab_le (by linarith) (by linarith); linarith
        have h4ab : 4 * a ^ 2 ≤ 4 * a * b := by
          have := mul_le_mul_of_nonneg_left hba.le (show 0 ≤ 4 * a by linarith); linarith
        have ha2 : a ^ 2 ≤ (564 / 10000 : ℝ) * a := by
          have := mul_le_mul_of_nonneg_right ha_hi ha0; linarith
        have hq1 : rIn ^ 2 * (a + b) ^ 2 ≤ (2895 / 1000 : ℝ) * (a + b) ^ 2 :=
          mul_le_mul_of_nonneg_right hr2_hi (sq_nonneg _)
        have hq2 : (2895 / 1000 : ℝ) * (a + b) ^ 2 ≤ (2895 / 1000 : ℝ) * ((216 / 100 * a) ^ 2) :=
          mul_le_mul_of_nonneg_left hab2 (by norm_num)
        have hq3 : (2895 / 1000 : ℝ) * ((216 / 100 * a) ^ 2) = (2895 / 1000 : ℝ) * (216 / 100) ^ 2 * a ^ 2 := by ring
        have hq4 : ((2895 / 1000 : ℝ) * (216 / 100) ^ 2 - 4) * a ^ 2 ≤ ((2895 / 1000 : ℝ) * (216 / 100) ^ 2 - 4) * ((564 / 10000 : ℝ) * a) :=
          mul_le_mul_of_nonneg_left ha2 (by norm_num)
        linarith
      rw [show (1064 / 1000 : ℝ) * (N / D) = ((1064 / 1000) * N) / D by ring, le_div_iff₀ hD_pos]
      have h1 := mul_le_mul_of_nonpos_left hD_lo hrhs_neg
      linarith
lemma hR_pieceD {r : ℝ} (h1 : (178 / 100 : ℝ) ≤ r) (h2 : r ≤ 2225 / 1000) :
    hR rIn + 225 / 10000 + (35 / 100 : ℝ) * (r - rIn) ≤ hR r := by
  have hex : ∃ i < 112,
      ((1780000 + 4000 * i : Nat) : ℝ) / 1000000 ≤ r ∧
      r ≤ ((min (1780000 + 4000 * i + 4000) 2225000 : Nat) : ℝ) / 1000000 := by
    have haux : ∀ n : Nat, n ≤ 112 →
        r ≤ ((min (1780000 + 4000 * n) 2225000 : Nat) : ℝ) / 1000000 →
        (r = 178 / 100 ∨ ∃ i < n, ((1780000 + 4000 * i : Nat) : ℝ) / 1000000 ≤ r ∧
          r ≤ ((min (1780000 + 4000 * i + 4000) 2225000 : Nat) : ℝ) / 1000000) := by
      intro n; induction n with
      | zero => intro _ hle; left; simp at hle; linarith
      | succ k ih =>
        intro hk hle
        by_cases hlt : r ≤ ((min (1780000 + 4000 * k) 2225000 : Nat) : ℝ) / 1000000
        · rcases ih (by omega) hlt with heq | ⟨i, hi, ha, hb⟩
          · exact Or.inl heq
          · exact Or.inr ⟨i, by omega, ha, hb⟩
        · push Not at hlt
          refine Or.inr ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
          · have hmin_eq : min (1780000 + 4000 * k) 2225000 = 1780000 + 4000 * k := Nat.min_eq_left (by omega)
            rw [hmin_eq] at hlt; linarith
          · have heq_k : 1780000 + 4000 * (k + 1) = 1780000 + 4000 * k + 4000 := by omega
            rwa [heq_k] at hle
    rcases haux 112 le_rfl (by norm_num; linarith) with heq | ⟨i, hi, ha, hb⟩
    · exact ⟨0, by omega, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨i, hi, ha, hb⟩
  obtain ⟨i, hi112, hrl, hru⟩ := hex
  have hchk := chkLoop_true t_pieceD i hi112
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, minN_eq] at hchk
  set b0 := 1780000 + 4000 * i
  set b1 := min (b0 + 4000) 2225000
  set rhs := 20793 + ((b1 - 1701301) * 20054 + 999999) / 1000000
  have hhf : (rhs : ℝ) * uRad ≤ hFun r := hFun_ge_of_chkH hrl (by linarith) hchk
  have hhR_ge : hFun r ≤ hR r := by
    rw [hFun_eq_ang_of_pos (by linarith)]
    exact ang_anti_right (by linarith) rho15_pos (by rw [rhoHiR, RHO_HI]; norm_num) rho15_lt_rhoHiR.le
      (by linarith [rho15_bounds.1])
  have hb1_ge : 1701301 ≤ b1 := by omega
  have hceil : (((b1 - 1701301) * 20054 : Nat) : ℝ) / 1000000
      ≤ ((((b1 - 1701301) * 20054 + 999999) / 1000000 : Nat) : ℝ) := by
    rw [show (b1 - 1701301) * 20054 + 999999 = (b1 - 1701301) * 20054 + 1000000 - 1 by omega]
    exact real_le_nat_ceil _ 1000000 (by norm_num)
  have hrhs_ge : (20793 : ℝ) * uRad + (20054 * uRad) * (r - rIn) ≤ (rhs : ℝ) * uRad := by
    have hrIn_ge : (1701301 / 1000000 : ℝ) ≤ rIn := by linarith [rIn_bounds.1]
    have hrb1 : r - rIn ≤ ((b1 - 1701301 : Nat) : ℝ) / 1000000 := by
      rw [Nat.cast_sub hb1_ge]; linarith
    have h1 : (20793 : ℝ) + (((b1 - 1701301 : Nat) : ℝ) / 1000000) * 20054 ≤ (rhs : ℝ) := by
      simp only [rhs, Nat.cast_add]; push_cast at hceil; linarith
    have h2' : (20793 : ℝ) * uRad + ((b1 - 1701301 : Nat) : ℝ) / 1000000 * 20054 * uRad ≤ (rhs : ℝ) * uRad := by
      have hm := mul_le_mul_of_nonneg_right h1 uRad_pos.le; linarith
    have h3 : (20054 * uRad) * (r - rIn) ≤ ((b1 - 1701301 : Nat) : ℝ) / 1000000 * 20054 * uRad := by
      have hm := mul_le_mul_of_nonneg_left hrb1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20054) uRad_pos.le)
      linarith
    linarith
  have hpi := Real.pi_gt_d20
  have h20793 : hR rIn + 225 / 10000 ≤ (20793 : ℝ) * uRad := by
    rw [uRad]; linarith [h0_bounds.2]
  have h20054 : (35 / 100 : ℝ) ≤ 20054 * uRad := by rw [uRad]; linarith
  have hr_ge_rIn : 0 ≤ r - rIn := by linarith [rIn_bounds.2]
  have hmul_sl : (35 / 100 : ℝ) * (r - rIn) ≤ (20054 * uRad) * (r - rIn) :=
    mul_le_mul_of_nonneg_right h20054 hr_ge_rIn
  linarith
lemma case6b_edge_bound {r1 r2 : ℝ}
    (h1l : (1645 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ 2225 / 1000)
    (h2l : (1645 / 1000 : ℝ) ≤ r2) (h2u : r2 ≤ 2225 / 1000) :
    let u1 := r1 - rIn; let u2 := r2 - rIn
    (35 / 100 : ℝ) * |u1 + u2| - (if u1 * u2 < 0 then (172 / 1000 : ℝ) * min |u1| |u2| else 0)
      ≤ max (ang r1 r2) (hR r1 + hR r2 + aOOR15) - 2 * Real.pi / 5 := by
  have hsym_case : ∀ x y : ℝ, (1645 / 1000 : ℝ) ≤ x → x ≤ rIn → rIn ≤ y → y ≤ 2225 / 1000 →
      (35 / 100 : ℝ) * |(x - rIn) + (y - rIn)| - (172 / 1000 : ℝ) * min (rIn - x) (y - rIn)
        ≤ max (ang x y) (hR x + hR y + aOOR15) - 2 * Real.pi / 5 := by
    intro x y hx1 hx2 hy1 hy2
    have hid : 2 * hR rIn + aOOR15 = 2 * Real.pi / 5 := two_h_rIn_add_aOO
    by_cases hy178 : y ≤ 178 / 100
    · by_cases hsl : y - rIn ≤ (29 / 25 : ℝ) * (rIn - x)
      · exact le_trans (case6b_pieceC_ang hx1 hx2 hy1 hy178 hsl) (by linarith [le_max_left (ang x y) (hR x + hR y + aOOR15)])
      · push Not at hsl
        have hpos := hR_sub_ge_pieceC_pos hy1 hy178
        have hneg := hR_sub_le_pieceC_neg hx1 hx2
        have hba : rIn - x ≤ y - rIn := by linarith
        rw [min_eq_left hba, show (x - rIn) + (y - rIn) = (y - rIn) - (rIn - x) by ring,
          abs_of_nonneg (by linarith : 0 ≤ (y - rIn) - (rIn - x))]
        have hmx := le_max_right (ang x y) (hR x + hR y + aOOR15)
        linarith
    · push Not at hy178
      have hD := hR_pieceD hy178.le hy2
      have hneg := hR_sub_le_pieceC_neg hx1 hx2
      have ⟨hr1, hr2⟩ := rIn_bounds
      have hba : rIn - x ≤ y - rIn := by linarith
      rw [min_eq_left hba, show (x - rIn) + (y - rIn) = (y - rIn) - (rIn - x) by ring,
        abs_of_nonneg (by linarith : 0 ≤ (y - rIn) - (rIn - x))]
      have hmx := le_max_right (ang x y) (hR x + hR y + aOOR15)
      linarith
  dsimp only []
  have hid : 2 * hR rIn + aOOR15 = 2 * Real.pi / 5 := two_h_rIn_add_aOO
  by_cases h1 : rIn ≤ r1 <;> by_cases h2 : rIn ≤ r2
  · have hprod : ¬ (r1 - rIn) * (r2 - rIn) < 0 := not_lt.mpr (mul_nonneg (by linarith) (by linarith))
    rw [if_neg hprod, sub_zero, abs_of_nonneg (by linarith)]
    linarith [hR_sub_ge_pieceA h1 h1u, hR_sub_ge_pieceA h2 h2u, le_max_right (ang r1 r2) (hR r1 + hR r2 + aOOR15)]
  · push Not at h2
    have hsc := hsym_case r2 r1 h2l h2.le h1 h1u
    rw [ang_symm, add_comm (hR r2)] at hsc
    have ha1 : |(r2 - rIn) + (r1 - rIn)| = |(r1 - rIn) + (r2 - rIn)| := by rw [add_comm]
    rw [ha1] at hsc
    split_ifs with hneg
    · rw [abs_of_nonneg (by linarith : 0 ≤ r1 - rIn), abs_of_neg (by linarith : r2 - rIn < 0),
        neg_sub, min_comm]
      exact hsc
    · have : 0 ≤ (172 / 1000 : ℝ) * min (rIn - r2) (r1 - rIn) := mul_nonneg (by norm_num) (le_min (by linarith) (by linarith))
      by_cases h1eq : r1 = rIn
      · subst h1eq; simp only [sub_self, zero_add, abs_of_neg (by linarith : r2 - rIn < 0), neg_sub]
        have := ang_sub_ge_pieceB h2l h2.le (by linarith [rIn_bounds.1]) le_rfl
        rw [ang_symm] at this; linarith [le_max_left (ang rIn r2) (hR rIn + hR r2 + aOOR15)]
      · exfalso; exact hneg (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm h1eq))) (by linarith))
  · push Not at h1
    have hsc := hsym_case r1 r2 h1l h1.le h2 h2u
    split_ifs with hneg
    · rw [abs_of_neg (by linarith : r1 - rIn < 0), abs_of_nonneg (by linarith : 0 ≤ r2 - rIn), neg_sub]
      exact hsc
    · by_cases h2eq : r2 = rIn
      · subst h2eq; simp only [sub_self, add_zero, abs_of_neg (by linarith : r1 - rIn < 0), neg_sub]
        have := ang_sub_ge_pieceB h1l h1.le (by linarith [rIn_bounds.1]) le_rfl
        linarith [le_max_left (ang r1 rIn) (hR r1 + hR rIn + aOOR15)]
      · exfalso; exact hneg (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (lt_of_le_of_ne h2 (Ne.symm h2eq))))
  · push Not at h1 h2
    have hprod : ¬ (r1 - rIn) * (r2 - rIn) < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    rw [if_neg hprod, sub_zero, abs_of_nonpos (by linarith)]
    have hB := ang_sub_ge_pieceB h1l h1.le h2l h2.le
    linarith [le_max_left (ang r1 r2) (hR r1 + hR r2 + aOOR15)]
lemma ang_le_131_of_ge_1645 {r1 r2 : ℝ}
    (h1l : (1645 / 1000 : ℝ) ≤ r1) (h1u : r1 ≤ 2225 / 1000)
    (h2l : (1645 / 1000 : ℝ) ≤ r2) (h2u : r2 ≤ 2225 / 1000) :
    ang r1 r2 ≤ 131 / 100 := by
  rw [ang_eq_arccos_6b h1l h1u h2l h2u]
  apply arccos_le_of_poly12 (by norm_num) (by linarith [Real.pi_gt_three])
  have hg : (260 / 1000 : ℝ) ≤ gCos r1 r2 := by
    rw [gCos, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (r1 - r2)]
  have hpoly : 1 - (131 / 100 : ℝ) ^ 2 / 2 + (131 / 100) ^ 4 / 24 - (131 / 100) ^ 6 / 720
      + (131 / 100) ^ 8 / 40320 - (131 / 100) ^ 10 / 3628800 + (131 / 100) ^ 12 / 479001600
      ≤ (260 / 1000 : ℝ) := by norm_num
  linarith
lemma no_packing_part3 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p)
    (hk5 : (innerSet p).card = 5)
    (h1645 : ∀ i ∈ innerSet p, (1645 / 1000 : ℝ) ≤ ‖p i‖) : False := by
  have hhi := inner_lt_2225_of_k5 hp hk5
  obtain ⟨S⟩ := sector_partition_5 hp hk5 (fun i hi => by linarith [h1645 i hi]) hhi
  let r : Fin 5 → ℝ := fun j => ‖p (S.q j)‖
  let u : Fin 5 → ℝ := fun j => r j - rIn
  have hr_lo : ∀ j : Fin 5, (1645 / 1000 : ℝ) ≤ r j := fun j => h1645 _ (S.hq_in j)
  have hr_hi : ∀ j : Fin 5, r j < 2225 / 1000 := fun j => hhi _ (S.hq_in j)
  set M := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j : Fin 5 => |u j|)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (u 0)) (Finset.le_sup' (fun j : Fin 5 => |u j|) (Finset.mem_univ 0))
  by_cases hM0 : M = 0
  · -- Exact optimum M = 0 (all r j = rIn): strict contradiction via slope aOOR15!
    have hr_eq : ∀ j : Fin 5, ‖p (S.q j)‖ = rIn := fun j => by
      have h1 : |u j| ≤ 0 := hM0 ▸ Finset.le_sup' (fun k : Fin 5 => |u k|) (Finset.mem_univ j)
      have h2 : u j = 0 := abs_nonpos_iff.mp h1
      dsimp only [u, r] at h2; linarith
    have hgap_ge : ∀ j : Fin 5, 2 * Real.pi / 5 + ((S.ms j : ℝ) - 2) * aOOR15 ≤ S.gap j := by
      intro j
      have ⟨hang, hstr⟩ := S.hedge_rho15 j
      have ha_pos : 0 ≤ aOOR15 := ang_nonneg _ _
      by_cases hm0 : S.ms j = 0
      · rw [hm0]; rw [hr_eq j, hr_eq (j + 1), ang_rIn_rIn] at hang; push_cast; linarith
      · have hs := hstr (by omega) (hr_lo j) (hr_lo (j + 1))
        rw [hr_eq j, hr_eq (j + 1)] at hs
        have hcast : ((S.ms j - 1 : Nat) : ℝ) = (S.ms j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ S.ms j), Nat.cast_one]
        rw [hcast] at hs
        have hid : 2 * ang rIn rho15 + ang rho15 rho15 = 2 * Real.pi / 5 := two_h_rIn_add_aOO
        unfold aOOR15; linarith
    have hex_pos : ∃ j0 : Fin 5, 1 ≤ S.ms j0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ j : Fin 5, S.ms j = 0 := Finset.sum_eq_zero fun j _ => by have := hall j; omega
      linarith [S.hms_sum]
    obtain ⟨j0, hj0⟩ := hex_pos
    have hstr0 : 2 * Real.pi / 5 + ((S.ms j0 : ℝ) - 2) * aOOR15 < S.gap j0 := by
      have hs := (S.hedge_rho15 j0).2 hj0 (hr_lo j0) (hr_lo (j0 + 1))
      rw [hr_eq j0, hr_eq (j0 + 1), Nat.cast_sub hj0, Nat.cast_one] at hs
      have hid : 2 * ang rIn rho15 + ang rho15 rho15 = 2 * Real.pi / 5 := two_h_rIn_add_aOO
      unfold aOOR15; linarith
    have hsum_lt : ∑ j : Fin 5, (2 * Real.pi / 5 + ((S.ms j : ℝ) - 2) * aOOR15) < ∑ j : Fin 5, S.gap j :=
      Finset.sum_lt_sum (fun j _ => hgap_ge j) ⟨j0, Finset.mem_univ j0, hstr0⟩
    have hsum_lhs : ∑ j : Fin 5, (2 * Real.pi / 5 + ((S.ms j : ℝ) - 2) * aOOR15) = 2 * Real.pi := by
      have h10 : ∑ j : Fin 5, (S.ms j : ℝ) = 10 := by rw [← Nat.cast_sum]; exact_mod_cast S.hms_sum
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, Finset.sum_sub_distrib, h10]; push_cast; ring
    linarith [S.hgap_sum]
  · -- M > 0: reduce every sector j via slope pi / 8 to max(ang, hR + hR + aOOR15), then odd5_cycle_bound!
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have ho10 : ((outerSet p).card : ℝ) = 10 := by
      have := card_inner_add_outer p; exact_mod_cast (show (outerSet p).card = 10 by omega)
    have hsubB_R : 10 * aOOR15 + ∑ i ∈ innerSet p, max 0 (2 * hR ‖p i‖ - aOOR15) ≤ 2 * Real.pi := by
      have h1 := subcycle_B_rho15_le_two_pi hp
      dsimp only [] at h1; rw [ho10] at h1
      have hconv : ∑ i ∈ innerSet p, max 0 (2 * (if ‖p i‖ ≤ 152 / 100 then 0 else ang ‖p i‖ rho15) - ang rho15 rho15)
          = ∑ i ∈ innerSet p, max 0 (2 * hR ‖p i‖ - aOOR15) :=
        Finset.sum_congr rfl fun i hi => by
          have : ¬ ‖p i‖ ≤ 152 / 100 := by linarith [h1645 i hi]
          simp [this, hR, aOOR15]
      rwa [hconv] at h1
    have hsubB_H : 10 * aOOR + ∑ i ∈ innerSet p, bFun ‖p i‖ ≤ 2 * Real.pi := by
      have h1 := subcycle_B_le_two_pi hp; rwa [ho10] at h1
    have hred : ∀ j : Fin 5,
        max (ang (r j) (r (j + 1))) (hR (r j) + hR (r (j + 1)) + aOOR15)
          ≤ S.gap j - ((S.ms j : ℝ) - 2) * (Real.pi / 8) := by
      intro j
      have ⟨hang, hstr⟩ := S.hedge_rho15 j
      by_cases hm2 : S.ms j = 2
      · rw [hm2]; simp only [Nat.cast_ofNat, sub_self, zero_mul, sub_zero]
        apply max_le hang
        have hs := hstr (by omega) (hr_lo j) (hr_lo (j + 1))
        simp only [hm2, Nat.reduceSub, Nat.cast_one, one_mul] at hs; exact hs.le
      · by_cases hm3 : 3 ≤ S.ms j
        · have hs := hstr (by omega) (hr_lo j) (hr_lo (j + 1))
          have hcast : ((S.ms j - 1 : Nat) : ℝ) = (S.ms j : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ S.ms j), Nat.cast_one]
          rw [hcast] at hs
          have ha_gt : Real.pi / 8 ≤ aOOR15 := by
            have h1 : (32995 : ℝ) * uRad ≤ aOOR15 := by
              have := aOOR_le_aOOR15; rw [aOOR, A_OO] at this; push_cast at this; exact this
            rw [uRad] at h1; linarith [Real.pi_pos]
          have hm3R : (1 : ℝ) ≤ (S.ms j : ℝ) - 2 := by
            have h3 : (3 : ℝ) ≤ (S.ms j : ℝ) := by exact_mod_cast hm3
            linarith
          have h1 : hR (r j) + hR (r (j + 1)) + aOOR15 + (aOOR15 - Real.pi / 8)
              ≤ S.gap j - ((S.ms j : ℝ) - 2) * (Real.pi / 8) := by
            have hmul : aOOR15 - Real.pi / 8 ≤ ((S.ms j : ℝ) - 2) * (aOOR15 - Real.pi / 8) := by nlinarith
            have hhs : hR (r j) + hR (r (j + 1)) + ((S.ms j : ℝ) - 1) * aOOR15 < S.gap j := hs
            linarith
          apply max_le _ (by linarith)
          have hh1645 : ∀ x : ℝ, (1645 / 1000 : ℝ) ≤ x → x ≤ 2225 / 1000 → (16525 : ℝ) * uRad ≤ hR x := by
            intro x hx1 hx2
            have hhf : (16525 : ℝ) * uRad ≤ hFun x :=
              hFun_ge_of_chkH (a := 1645000) (k := 16525) (r := x) (by linarith) (by linarith) t_chkH1645
            rw [hFun_eq_ang_of_pos (by linarith)] at hhf
            have hρHi_pos : 0 < rhoHiR := by rw [rhoHiR, RHO_HI]; norm_num
            exact le_trans hhf (ang_anti_right (by linarith) rho15_pos hρHi_pos
              rho15_lt_rhoHiR.le (by linarith [rho15_bounds.1]))
          have h131 := ang_le_131_of_ge_1645 (hr_lo j) (hr_hi j).le (hr_lo (j + 1)) (hr_hi (j + 1)).le
          have hh1 := hh1645 (r j) (hr_lo j) (hr_hi j).le
          have hh2 := hh1645 (r (j + 1)) (hr_lo (j + 1)) (hr_hi (j + 1)).le
          have ha_lo : (32995 : ℝ) * uRad ≤ aOOR15 := by
            have := aOOR_le_aOOR15; rw [aOOR, A_OO] at this; push_cast at this; exact this
          have hnum : (131 / 100 : ℝ) ≤ (16525 : ℝ) * uRad + (16525 : ℝ) * uRad + 2 * ((32995 : ℝ) * uRad) - Real.pi / 8 := by
            rw [uRad]; linarith [Real.pi_gt_d20]
          linarith
        · -- S.ms j = 0 or 1: use chkCase6bM1 + subcycle_B_rho15_le_two_pi!
          have hm1 : S.ms j ≤ 1 := by omega
          have hm1R : (S.ms j : ℝ) - 2 ≤ -1 := by
            have h1 : (S.ms j : ℝ) ≤ 1 := by exact_mod_cast hm1
            linarith
          have hgap_plus : ang (r j) (r (j + 1)) + Real.pi / 8 ≤ S.gap j - ((S.ms j : ℝ) - 2) * (Real.pi / 8) := by
            nlinarith [Real.pi_pos]
          apply max_le (by linarith [Real.pi_pos])
          have hne_q : S.q j ≠ S.q (j + 1) := fun h => by
            have := S.hq_inj h; fin_cases j <;> simp at this
          have hB_pair_H : 10 * aOOR + bFun (r j) + bFun (r (j + 1)) ≤ 2 * Real.pi := by
            have hsub2 : ({S.q j, S.q (j + 1)} : Finset (Fin 15)) ⊆ innerSet p := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact S.hq_in j; exact S.hq_in (j + 1)
            have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => bFun ‖p i‖) hsub2 (fun _ _ _ => bFun_nonneg _)
            rw [Finset.sum_pair hne_q] at hsum2; linarith
          have hB_pair_R : 10 * aOOR15 + max 0 (2 * hR (r j) - aOOR15) + max 0 (2 * hR (r (j + 1)) - aOOR15) ≤ 2 * Real.pi := by
            have hsub2 : ({S.q j, S.q (j + 1)} : Finset (Fin 15)) ⊆ innerSet p := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact S.hq_in j; exact S.hq_in (j + 1)
            have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => max 0 (2 * hR ‖p i‖ - aOOR15))
              hsub2 (fun _ _ _ => le_max_left _ _)
            rw [Finset.sum_pair hne_q] at hsum2; linarith
          have hge := grid_ends
          obtain ⟨ca, hca51, hcal, hcau⟩ := cell_assign_grid (n := 51) (g := g1) (r := r j)
            (fun t ht => (p1_tbl_row (by omega)).1)
            (by rw [hge.1]; linarith [hr_lo j]) (by rw [hge.2.2.2.2.1]; linarith [hr_hi j])
          obtain ⟨cb, hcb51, hcbl, hcbu⟩ := cell_assign_grid (n := 51) (g := g1) (r := r (j + 1))
            (fun t ht => (p1_tbl_row (by omega)).1)
            (by rw [hge.1]; linarith [hr_lo (j + 1)]) (by rw [hge.2.2.2.2.1]; linarith [hr_hi (j + 1)])
          have hca29 : 29 ≤ ca := cell_le_of_le (n := 54) (g := g1) (fun t ht => (p1_tbl_row ht).1)
            (by omega) (by omega) (hr_lo j) (by rw [hge.2.2.1]; norm_num) hcau
          have hcb29 : 29 ≤ cb := cell_le_of_le (n := 54) (g := g1) (fun t ht => (p1_tbl_row ht).1)
            (by omega) (by omega) (hr_lo (j + 1)) (by rw [hge.2.2.1]; norm_num) hcbu
          have hdisj_chk : 360000 < 10 * A_OO + b1 ca + b1 cb ∨ 58525 ≤ ang1 ca cb := by
            rcases le_total ca cb with hle | hle
            · have hc := chkRange_true (chkRange_true t_chkCase6bM1 ca hca29 hca51) cb hle hcb51
              simp only [Bool.or_eq_true, ltN_true_iff, nat_add_eq, nat_mul_eq] at hc
              rcases hc with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)
            · have hc := chkRange_true (chkRange_true t_chkCase6bM1 cb hcb29 hcb51) ca hle hca51
              simp only [Bool.or_eq_true, ltN_true_iff, nat_add_eq, nat_mul_eq, ang1_symm] at hc
              rcases hc with h1 | h2; left; omega; right; omega
          have hang58 : (58525 : ℝ) * uRad ≤ ang (r j) (r (j + 1)) := by
            rcases hdisj_chk with hBbig | hang_le
            · exfalso
              have hba := b1_sound (by omega : ca < 54) hcal (by linarith [hr_hi j])
              have hbb := b1_sound (by omega : cb < 54) hcbl (by linarith [hr_hi (j + 1)])
              rw [two_pi_eq_uRad, aOOR] at hB_pair_H
              have hgtR : (360000 : ℝ) < 10 * (A_OO : ℝ) + (b1 ca : ℝ) + (b1 cb : ℝ) := by exact_mod_cast hBbig
              nlinarith [uRad_pos]
            · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hang_le) uRad_pos.le)
                (ang1_sound (by omega) (by omega) (by linarith [hr_lo j]) (by linarith [hr_lo (j + 1)])
                  hcal hcau.le hcbl hcbu.le)
          have hhr_ub : hR (r j) + hR (r (j + 1)) + aOOR15 ≤ Real.pi - 3 * aOOR15 := by
            have h1 : 2 * hR (r j) - aOOR15 ≤ max 0 (2 * hR (r j) - aOOR15) := le_max_right _ _
            have h2 : 2 * hR (r (j + 1)) - aOOR15 ≤ max 0 (2 * hR (r (j + 1)) - aOOR15) := le_max_right _ _
            linarith
          have ha_lo : (32995 : ℝ) * uRad ≤ aOOR15 := by
            have := aOOR_le_aOOR15; rw [aOOR, A_OO] at this; push_cast at this; exact this
          have hnum : Real.pi - 3 * ((32995 : ℝ) * uRad) - Real.pi / 8 ≤ (58525 : ℝ) * uRad := by
            rw [uRad]; linarith [Real.pi_pos]
          linarith
    have hodd := odd5_cycle_bound u (C := 35 / 100) (D := 172 / 1000) (by norm_num) (by norm_num)
      (fun j => S.gap j - ((S.ms j : ℝ) - 2) * (Real.pi / 8) - 2 * Real.pi / 5)
      (fun j => le_trans (case6b_edge_bound (hr_lo j) (hr_hi j).le (hr_lo (j + 1)) (hr_hi (j + 1)).le)
        (by linarith [hred j]))
    have hsum_zero : ∑ j : Fin 5, (S.gap j - ((S.ms j : ℝ) - 2) * (Real.pi / 8) - 2 * Real.pi / 5) = 0 := by
      have h10 : ∑ j : Fin 5, (S.ms j : ℝ) = 10 := by rw [← Nat.cast_sum]; exact_mod_cast S.hms_sum
      have hsub1 : ∑ j : Fin 5, (S.gap j - ((S.ms j : ℝ) - 2) * (Real.pi / 8) - 2 * Real.pi / 5)
          = (∑ j : Fin 5, S.gap j) - (∑ j : Fin 5, ((S.ms j : ℝ) - 2)) * (Real.pi / 8)
            - ∑ _j : Fin 5, (2 * Real.pi / 5) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hsub1, Finset.sum_sub_distrib, S.hgap_sum, h10, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_zero] at hodd
    linarith
theorem no_packing_lt_rho15 {ρ : ℝ} {p : Fin 15 → ℝ²} (hp : ValidPacking15 ρ p) : False := by
  by_cases hk4 : (innerSet p).card ≤ 4
  · exact no_packing_k_le_4 hp hk4
  by_cases hk9 : 9 ≤ (innerSet p).card
  · exact no_packing_k_ge_9 hp hk9
  by_cases hk6 : 6 ≤ (innerSet p).card
  · exact no_packing_part1 hp (by omega) (by omega) (Or.inl hk6)
  have hk5 : (innerSet p).card = 5 := by omega
  by_cases h95 : ∃ i ∈ innerSet p, ‖p i‖ < 95 / 100
  · exact no_packing_part1 hp (by omega) (by omega) (Or.inr h95)
  push Not at h95
  by_cases h1645 : ∃ i ∈ innerSet p, ‖p i‖ < 1645 / 1000
  · exact no_packing_part2 hp hk5 h95 h1645
  push Not at h1645
  exact no_packing_part3 hp hk5 h1645
theorem isLeast_packing_15 :
    IsLeast {r : ℝ≥0 | Nonempty (SquarePacking.Packing 15 SquarePacking.UnitCircle (SquarePacking.Circle r))} ansNN := by
  refine ⟨exists_packing_15, fun r hr => ?_⟩
  by_contra hlt; push Not at hlt
  have hltR : (r : ℝ) < 1 + rho15 := by rw [← ansNN_coe]; exact_mod_cast hlt
  obtain ⟨pk⟩ := hr
  obtain ⟨p, _, hrad, hsep⟩ := packing_to_centers pk
  have hρ_pos : 0 < (r : ℝ) - 1 := by
    by_contra hle; push Not at hle
    have h0 := hrad 0; have h1 := hrad 1
    have h2 := hsep 0 1 (by decide)
    have htri := norm_sub_le (p 0) (p 1)
    linarith
  exact no_packing_lt_rho15 (ρ := (r : ℝ) - 1) (p := p) ⟨hρ_pos, by linarith, hrad, hsep⟩
end SP15
noncomputable def OMA.answer : ℝ≥0 :=
  1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 + 4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))
theorem OMA.solution :
    SquarePacking.least_fifteen_circle_packing_in_circle.answer = OMA.answer →
    type_of% @SquarePacking.least_fifteen_circle_packing_in_circle := by
  intro h
  rw [h]
  exact SP15.isLeast_packing_15

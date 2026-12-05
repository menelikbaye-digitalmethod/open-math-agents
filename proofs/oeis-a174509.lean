import OMAStatements.S_oeis_a174509

namespace OMA.S_oeis_a174509

/-- `q = sqrt 26 - 5`. -/
noncomputable def q : ℝ := Real.sqrt 26 - 5

/-- `R = -q^2`. -/
noncomputable def R : ℝ := -(q ^ 2)

lemma lt_sqrt26 : (5 : ℝ) < Real.sqrt 26 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt26_lt : Real.sqrt 26 < 11 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma q_pos : 0 < q := by unfold q; linarith [lt_sqrt26]

lemma q_lt : q < 1 / 2 := by unfold q; linarith [sqrt26_lt]

lemma q_sq : q ^ 2 = 1 - 10 * q := by
  unfold q; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 26 by norm_num)]

lemma qpow_pos (k : ℕ) : 0 < q ^ k := pow_pos q_pos k
lemma qpow_nonneg (k : ℕ) : 0 ≤ q ^ k := (qpow_pos k).le

lemma qpow_lt_one (k : ℕ) (hk : k ≠ 0) : q ^ k < 1 :=
  pow_lt_one₀ q_pos.le (by linarith [q_lt]) hk

lemma abs_R : |R| = q ^ 2 := by
  unfold R; rw [abs_neg, abs_of_nonneg (qpow_nonneg 2)]

lemma abs_R_le : |R| ≤ 1 / 4 := by
  rw [abs_R]; nlinarith [q_pos, q_lt]

lemma abs_R_lt_one : |R| < 1 := by linarith [abs_R_le]

lemma R_pow_abs (k : ℕ) : |R ^ k| = (q ^ 2) ^ k := by
  rw [abs_pow, abs_R]

lemma one_sub_R_pow_ge (k : ℕ) (hk : k ≠ 0) : (3 : ℝ) / 4 ≤ |1 - R ^ k| := by
  have h1 : |R ^ k| ≤ 1 / 4 := by
    rw [abs_pow]
    calc |R| ^ k ≤ |R| ^ 1 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le (by omega)
      _ = |R| := pow_one _
      _ ≤ 1 / 4 := abs_R_le
  have h2 := abs_sub_abs_le_abs_sub (1 : ℝ) (R ^ k)
  rw [abs_one] at h2
  linarith

lemma den_ne_zero (j : ℕ) : 1 - R ^ (j + 1) ≠ 0 := by
  have := one_sub_R_pow_ge (j + 1) (by omega)
  intro h; rw [h, abs_zero] at this; linarith

lemma A_formula (n : ℕ) : (A086927 n : ℝ) = (-q) ^ n + (q ^ n)⁻¹ := by
  have hq := q_pos
  set p := q⁻¹ with hp
  have hqp : q * p = 1 := mul_inv_cancel₀ hq.ne'
  have hp2 : p ^ 2 = 10 * p + 1 := by
    linear_combination (-p ^ 2) * q_sq + (q * p + 10 * p + 1) * hqp
  have hnq2 : (-q) ^ 2 = 10 * (-q) + 1 := by
    linear_combination q_sq
  have key : ∀ n, (A086927 n : ℝ) = (-q) ^ n + p ^ n ∧
      (A086927 (n + 1) : ℝ) = (-q) ^ (n + 1) + p ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [A086927]; norm_num, ?_⟩
      simp only [A086927, zero_add, pow_one]
      push_cast
      linear_combination p * q_sq - (q + 10) * hqp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, A086927]
      push_cast
      rw [ih.1, ih.2]
      linear_combination (-(-q) ^ k) * hnq2 + (-p ^ k) * hp2
  rw [(key n).1, hp, inv_pow]

/-- Coefficients of the auxiliary q-series with base `R = -q^2`. -/
noncomputable def c (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => c a j * R ^ j * (1 - a * R ^ j) / (1 - R ^ (j + 1))

noncomputable def H (a z : ℝ) : ℝ := ∑' j : ℕ, c a j * z ^ j

/-- Uniform bound `|c a j| ≤ 3 * (2/3)^j` for `|a| ≤ 1`. -/
lemma abs_c_le {a : ℝ} (ha : |a| ≤ 1) (j : ℕ) : |c a j| ≤ 3 * (2 / 3) ^ j := by
  have step : ∀ j : ℕ, |c a (j + 1)| ≤ 2 * (2 / 3) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [c, pow_zero, mul_one, zero_add, pow_one, one_mul]
      rw [abs_div]
      have hden : (1 : ℝ) ≤ |1 - R| := by
        unfold R; rw [sub_neg_eq_add, abs_of_pos (by linarith [qpow_nonneg 2])]
        linarith [qpow_nonneg 2]
      have hnum : |1 - a| ≤ 2 := by
        calc |1 - a| ≤ |1| + |a| := abs_sub 1 a
          _ ≤ 1 + 1 := by rw [abs_one]; linarith
          _ = 2 := by norm_num
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    | succ j ih =>
      rw [show c a (j + 1 + 1) = c a (j + 1) * R ^ (j + 1) * (1 - a * R ^ (j + 1)) /
        (1 - R ^ (j + 1 + 1)) from rfl]
      rw [abs_div, abs_mul, abs_mul]
      have hden := one_sub_R_pow_ge (j + 1 + 1) (by omega)
      rw [div_le_iff₀ (by linarith)]
      have hR : |R ^ (j + 1)| ≤ 1 / 4 := by
        rw [abs_pow]
        calc |R| ^ (j + 1) ≤ |R| ^ 1 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le (by omega)
          _ = |R| := pow_one _
          _ ≤ 1 / 4 := abs_R_le
      have h1a : |1 - a * R ^ (j + 1)| ≤ 5 / 4 := by
        calc |1 - a * R ^ (j + 1)| ≤ |1| + |a * R ^ (j + 1)| := abs_sub _ _
          _ = 1 + |a| * |R ^ (j + 1)| := by rw [abs_one, abs_mul]
          _ ≤ 1 + 1 * (1 / 4) := by nlinarith [abs_nonneg a, abs_nonneg (R ^ (j + 1))]
          _ = 5 / 4 := by norm_num
      have hpow : (0 : ℝ) ≤ (2 / 3) ^ j := by positivity
      have hmul : |c a (j + 1)| * |R ^ (j + 1)| * |1 - a * R ^ (j + 1)| ≤
          (2 * (2 / 3) ^ j) * (1 / 4) * (5 / 4) := by
        apply mul_le_mul (mul_le_mul ih hR (abs_nonneg _) (by positivity)) h1a
          (abs_nonneg _) (by positivity)
      rw [pow_succ ((2 : ℝ) / 3) j]
      nlinarith
  cases j with
  | zero => simp [c]
  | succ j => have := step j; rw [pow_succ]; linarith

lemma summable_bound : Summable (fun j : ℕ => (3 : ℝ) * (2 / 3) ^ j) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3

lemma summable_term {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1) :
    Summable (fun j => c a j * z ^ j) := by
  refine Summable.of_norm_bounded summable_bound (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c a j| * |z| ^ j ≤ 3 * (2 / 3) ^ j * 1 :=
        mul_le_mul (abs_c_le ha j) (pow_le_one₀ (abs_nonneg z) hz) (by positivity) (by positivity)
    _ = _ := by ring

lemma abs_H_sub_one_le {a z r : ℝ} (ha : |a| ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hz : |z| ≤ r) : |H a z - 1| ≤ 3 * (2 / 3 * r) / (1 - 2 / 3 * r) := by
  have hz1 : |z| ≤ 1 := by linarith
  have S := summable_term ha hz1
  have hsplit : H a z - 1 = ∑' j : ℕ, c a (j + 1) * z ^ (j + 1) := by
    unfold H
    rw [S.tsum_eq_zero_add]
    simp [c]
  rw [hsplit]
  have S' : Summable (fun j : ℕ => c a (j + 1) * z ^ (j + 1)) := (summable_nat_add_iff 1).mpr S
  have hq0 : 0 ≤ (2 : ℝ) / 3 * r := by positivity
  have hq1 : (2 : ℝ) / 3 * r < 1 := by linarith
  have Sb : Summable (fun j : ℕ => 3 * (2 / 3 * r) * (2 / 3 * r) ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hbound : ∀ j : ℕ, ‖c a (j + 1) * z ^ (j + 1)‖ ≤ 3 * (2 / 3 * r) * (2 / 3 * r) ^ j := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hc := abs_c_le ha (j + 1)
    have hzp : |z| ^ (j + 1) ≤ r ^ (j + 1) := pow_le_pow_left₀ (abs_nonneg z) hz (j + 1)
    calc |c a (j + 1)| * |z| ^ (j + 1) ≤ (3 * (2 / 3) ^ (j + 1)) * r ^ (j + 1) :=
          mul_le_mul hc hzp (by positivity) (by positivity)
      _ = 3 * (2 / 3 * r) * (2 / 3 * r) ^ j := by rw [pow_succ, pow_succ, mul_pow]; ring
  calc |∑' j : ℕ, c a (j + 1) * z ^ (j + 1)|
      = ‖∑' j : ℕ, c a (j + 1) * z ^ (j + 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖c a (j + 1) * z ^ (j + 1)‖ := norm_tsum_le_tsum_norm S'.norm
    _ ≤ ∑' j : ℕ, 3 * (2 / 3 * r) * (2 / 3 * r) ^ j := S'.norm.tsum_le_tsum hbound Sb
    _ = 3 * (2 / 3 * r) * (1 - 2 / 3 * r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = 3 * (2 / 3 * r) / (1 - 2 / 3 * r) := by ring

lemma H_pos {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1 / 4) : 0 < H a z := by
  have h := abs_H_sub_one_le ha (by norm_num) le_rfl hz
  norm_num at h
  linarith [(abs_le.mp h).1]

lemma H_bounds_small {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1 / 16) :
    4 / 5 ≤ H a z ∧ H a z ≤ 6 / 5 := by
  have h := abs_H_sub_one_le ha (by norm_num) (by norm_num) hz
  norm_num at h
  have ⟨h1, h2⟩ := abs_le.mp h
  constructor <;> linarith

lemma cX (a : ℝ) (j : ℕ) : c a j * (1 - a * R ^ j) = (1 - a) * c (a * R) j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    simp only [c]
    have hd := den_ne_zero j
    rw [show c a j * R ^ j * (1 - a * R ^ j) = (c a j * (1 - a * R ^ j)) * R ^ j by ring, ih]
    field_simp
    ring

lemma cR1 (a : ℝ) (j : ℕ) :
    c a (j + 1) = c (a * R) (j + 1) - a * R ^ j * c (a * R) j := by
  have h := cX a j
  have hd := den_ne_zero j
  simp only [c]
  rw [mul_assoc (c a j), mul_comm (R ^ j), ← mul_assoc, h]
  field_simp
  ring

lemma abs_mul_R_le {a : ℝ} (ha : |a| ≤ 1) : |a * R| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |R| ≤ 1 * 1 := mul_le_mul ha abs_R_lt_one.le (abs_nonneg R) zero_le_one
    _ = 1 := one_mul 1

/-- `H a z = H (a R) z - a z H (a R) (z R)`. -/
lemma HR1 {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1) :
    H a z = H (a * R) z - a * z * H (a * R) (z * R) := by
  have hb := abs_mul_R_le ha
  have hw := abs_mul_R_le hz
  have S1 := summable_term ha hz
  have S2 := summable_term hb hz
  have S3 := summable_term hb hw
  unfold H
  rw [S1.tsum_eq_zero_add, S2.tsum_eq_zero_add]
  have S2' := (summable_nat_add_iff 1).mpr S2
  have e : ∀ j : ℕ, c a (j + 1) * z ^ (j + 1) =
      c (a * R) (j + 1) * z ^ (j + 1) - a * z * (c (a * R) j * (z * R) ^ j) := by
    intro j; rw [cR1, mul_pow]; ring
  simp_rw [e]
  rw [S2'.tsum_sub (S3.mul_left _), tsum_mul_left]
  simp [c]; ring

/-- `H a z - a H a (z R) = (1 - a) H (a R) z`. -/
lemma HR2 {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1) :
    H a z - a * H a (z * R) = (1 - a) * H (a * R) z := by
  have hb := abs_mul_R_le ha
  have hw := abs_mul_R_le hz
  have S1 := summable_term ha hz
  have S3 := summable_term ha hw
  unfold H
  rw [← tsum_mul_left, ← tsum_mul_left, ← S1.tsum_sub (S3.mul_left _)]
  congr 1; ext j
  rw [show (1 - a) * (c (a * R) j * z ^ j) = ((1 - a) * c (a * R) j) * z ^ j by ring,
    ← cX, mul_pow]; ring

/-- The `a = q` three-term relation `H q z = (1 + z) H q (z R) - q z H q (z R^2)`. -/
lemma HR3 {z : ℝ} (hz : |z| ≤ 1) :
    H q z = (1 + z) * H q (z * R) - q * z * H q (z * R * R) := by
  have hq1 : |q| ≤ 1 := by rw [abs_of_pos q_pos]; linarith [q_lt]
  have hw := abs_mul_R_le hz
  have h1 := HR1 hq1 hz
  have h2 := HR2 hq1 hz
  have h3 := HR2 hq1 hw
  have hq := q_pos
  have : q * (H q z - ((1 + z) * H q (z * R) - q * z * H q (z * R * R))) = 0 := by
    linear_combination (-(1 - q)) * h1 + h2 - q * z * h3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hq.ne'
  · linarith

lemma K_step {a : ℝ} (ha : |a| ≤ 1) :
    H a R = (1 - a * R) * H (a * R ^ 2) R := by
  have hb := abs_mul_R_le ha
  rw [HR1 ha abs_R_lt_one.le]
  have := HR2 hb abs_R_lt_one.le
  rw [show a * R * R = a * R ^ 2 by ring] at this
  linear_combination this

lemma M_step {a : ℝ} (ha : |a| ≤ 1) :
    H a R - a * H a (R ^ 2) =
      (1 - a) * (H (a * R ^ 2) R - (a * R ^ 2) * H (a * R ^ 2) (R ^ 2)) := by
  have hb := abs_mul_R_le ha
  have h2 := HR2 ha abs_R_lt_one.le
  rw [show R * R = R ^ 2 by ring] at h2
  rw [h2, HR1 hb abs_R_lt_one.le]
  rw [show a * R * R = a * R ^ 2 by ring, show R * R = R ^ 2 by ring]

open Filter Topology Finset

lemma qa_abs_le (N : ℕ) : |q * R ^ (2 * N)| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_of_pos q_pos]
  calc q * |R| ^ (2 * N) ≤ 1 * 1 :=
        mul_le_mul (by linarith [q_lt]) (pow_le_one₀ (abs_nonneg R) abs_R_lt_one.le) (by positivity) zero_le_one
    _ = 1 := one_mul 1

lemma R_pow_even (N : ℕ) : R ^ (2 * N) = q ^ (4 * N) := by
  unfold R
  rw [pow_mul, neg_sq, ← pow_mul]
  ring_nf

lemma K_prod (N : ℕ) :
    H q R = (∏ m ∈ range N, (1 + q ^ (4 * m + 3))) * H (q * q ^ (4 * N)) R := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hab : |q * q ^ (4 * N)| ≤ 1 := by
      rw [← R_pow_even]; exact qa_abs_le N
    rw [ih, K_step hab, prod_range_succ]
    have e1 : 1 - q * q ^ (4 * N) * R = 1 + q ^ (4 * N + 3) := by
      unfold R; ring
    have e2 : q * q ^ (4 * N) * R ^ 2 = q * q ^ (4 * (N + 1)) := by
      unfold R; ring
    rw [e1, e2]; ring

/-- `M a = H a R - a * H a (R^2)`. -/
noncomputable def M (a : ℝ) : ℝ := H a R - a * H a (R ^ 2)

lemma M_prod (N : ℕ) :
    M q = (∏ m ∈ range N, (1 - q ^ (4 * m + 1))) * M (q * q ^ (4 * N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hab : |q * q ^ (4 * N)| ≤ 1 := by
      rw [← R_pow_even]; exact qa_abs_le N
    rw [ih]; unfold M
    rw [M_step hab, prod_range_succ]
    have e1 : 1 - q * q ^ (4 * N) = 1 - q ^ (4 * N + 1) := by ring
    have e2 : q * q ^ (4 * N) * R ^ 2 = q * q ^ (4 * (N + 1)) := by
      unfold R; ring
    rw [e1, e2]; ring

lemma M_pos {a : ℝ} (ha : |a| ≤ 1) (ha_lt : a < 1) : 0 < M a := by
  have hb := abs_mul_R_le ha
  have h := HR2 ha abs_R_lt_one.le
  rw [show R * R = R ^ 2 by ring] at h
  unfold M; rw [h]
  have hH := H_pos hb abs_R_le
  nlinarith

lemma continuous_c (j : ℕ) : Continuous (fun a => c a j) := by
  induction j with
  | zero => simp only [c]; exact continuous_const
  | succ j ih =>
    show Continuous (fun a => c a j * R ^ j * (1 - a * R ^ j) / (1 - R ^ (j + 1)))
    exact ((ih.mul continuous_const).mul (continuous_const.sub (continuous_id.mul continuous_const))).div_const _

lemma tendsto_qa4 : Tendsto (fun N : ℕ => q * q ^ (4 * N)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (qpow_nonneg 4) (qpow_lt_one 4 (by norm_num))
  have h2 : Tendsto (fun N : ℕ => q * (q ^ 4) ^ N) atTop (𝓝 (q * 0)) := h1.const_mul q
  simpa [pow_mul] using h2

lemma H_tendsto {z : ℝ} (hz : |z| ≤ 1) :
    Tendsto (fun N : ℕ => H (q * q ^ (4 * N)) z) atTop (𝓝 (H 0 z)) := by
  unfold H
  apply tendsto_tsum_of_dominated_convergence summable_bound
  · intro j
    have h1 := ((continuous_c j).tendsto 0).comp tendsto_qa4
    exact h1.mul_const _
  · refine Eventually.of_forall (fun N j => ?_)
    have hab : |q * q ^ (4 * N)| ≤ 1 := by rw [← R_pow_even]; exact qa_abs_le N
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c (q * q ^ (4 * N)) j| * |z| ^ j ≤ 3 * (2 / 3) ^ j * 1 :=
          mul_le_mul (abs_c_le hab j) (pow_le_one₀ (abs_nonneg z) hz) (by positivity) (by positivity)
      _ = _ := by ring

lemma partial_prod_tendsto :
    Tendsto (fun N : ℕ => (∏ m ∈ range N, (1 + q ^ (4 * m + 3))) /
      (∏ m ∈ range N, (1 - q ^ (4 * m + 1)))) atTop (𝓝 (H q R / M q)) := by
  have hK : Tendsto (fun N : ℕ => H (q * q ^ (4 * N)) R) atTop (𝓝 (H 0 R)) :=
    H_tendsto abs_R_lt_one.le
  have hR2 : |R ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg R) abs_R_lt_one.le
  have hM : Tendsto (fun N : ℕ => M (q * q ^ (4 * N))) atTop (𝓝 (H 0 R)) := by
    have := hK.sub (tendsto_qa4.mul (H_tendsto hR2))
    simpa [M] using this
  have h0 : H 0 R ≠ 0 := (H_pos (by simp) abs_R_le).ne'
  have hlim : Tendsto (fun N : ℕ => H q R / M q * (M (q * q ^ (4 * N)) / H (q * q ^ (4 * N)) R))
      atTop (𝓝 (H q R / M q * (H 0 R / H 0 R))) :=
    (hM.div hK h0).const_mul _
  rw [div_self h0, mul_one] at hlim
  refine hlim.congr (fun N => ?_)
  have hab : |q * q ^ (4 * N)| ≤ 1 := by rw [← R_pow_even]; exact qa_abs_le N
  have hlt : q * q ^ (4 * N) < 1 := by
    have h1 : q ^ (4 * N) ≤ 1 := pow_le_one₀ q_pos.le (by linarith [q_lt])
    nlinarith [q_pos, q_lt]
  have hKN := (H_pos hab abs_R_le).ne'
  have hMN := (M_pos hab hlt).ne'
  have hq1 : |q| ≤ 1 := by rw [abs_of_pos q_pos]; linarith [q_lt]
  have hM1 := (M_pos hq1 (by linarith [q_lt])).ne'
  rw [K_prod N, M_prod N]
  have hp : (∏ m ∈ range N, (1 - q ^ (4 * m + 1))) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro m _
    linarith [qpow_lt_one (4 * m + 1) (by omega)]
  field_simp

/-- The double series. -/
noncomputable def F (p : ℕ × ℕ) : ℝ :=
  (-1) ^ p.2 * (((-1) ^ p.2 * q ^ (2 * p.2 + 1)) ^ (p.1 + 1) / ((p.1 : ℝ) + 1))

lemma summable_F : Summable F := by
  have hg : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one q_pos.le (by linarith [q_lt])
  have hprod := hg.mul_of_nonneg hg (fun n => qpow_nonneg n) (fun n => qpow_nonneg n)
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  obtain ⟨n, k⟩ := p
  rw [Real.norm_eq_abs, F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
    abs_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (qpow_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h1 : (q ^ (2 * k + 1)) ^ (n + 1) ≤ q ^ n * q ^ k := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one q_pos.le (by linarith [q_lt]) (by nlinarith)
  have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (q ^ (2 * k + 1)) ^ (n + 1) / ((n : ℝ) + 1) ≤ (q ^ (2 * k + 1)) ^ (n + 1) :=
        div_le_self (pow_nonneg (qpow_nonneg _) _) h2
    _ ≤ _ := h1

lemma fiber_n (n : ℕ) :
    HasSum (fun k => F (n, k)) (1 / (((n : ℝ) + 1) * (A086927 (n + 1) : ℝ))) := by
  have hr1 : |(-1 : ℝ) ^ n * q ^ (2 * (n + 1))| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (qpow_nonneg _)]
    exact qpow_lt_one _ (by omega)
  have h := (hasSum_geometric_of_abs_lt_one hr1).mul_left (q ^ (n + 1) / ((n : ℝ) + 1))
  have e : ∀ k : ℕ, F (n, k) = q ^ (n + 1) / ((n : ℝ) + 1) * ((-1 : ℝ) ^ n * q ^ (2 * (n + 1))) ^ k := by
    intro k
    unfold F
    dsimp only
    rw [mul_pow ((-1 : ℝ) ^ k), mul_pow ((-1 : ℝ) ^ n), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hs : (-1 : ℝ) ^ k * (-1) ^ (k * (n + 1)) = (-1) ^ (n * k) := by
      rw [← pow_add, show k + k * (n + 1) = n * k + 2 * k by ring, pow_add, pow_mul]
      norm_num
    have hq : q ^ ((2 * k + 1) * (n + 1)) = q ^ (n + 1) * q ^ (2 * (n + 1) * k) := by
      rw [← pow_add]; congr 1; ring
    rw [hq]
    linear_combination (q ^ (n + 1) * q ^ (2 * (n + 1) * k) / ((n : ℝ) + 1)) * hs
  have hv : 1 / (((n : ℝ) + 1) * (A086927 (n + 1) : ℝ)) =
      q ^ (n + 1) / ((n : ℝ) + 1) * (1 - (-1 : ℝ) ^ n * q ^ (2 * (n + 1)))⁻¹ := by
    rw [A_formula]
    have hq1 : 0 < q ^ (n + 1) := qpow_pos _
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq2 : q ^ (2 * (n + 1)) = (q ^ (n + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    have hneg : (-q) ^ (n + 1) = -((-1 : ℝ) ^ n * q ^ (n + 1)) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring
    have hd : 1 - (-1 : ℝ) ^ n * q ^ (2 * (n + 1)) ≠ 0 := by
      intro h0
      have := hr1
      have h1 : (-1 : ℝ) ^ n * q ^ (2 * (n + 1)) = 1 := by linarith
      rw [h1, abs_one] at this; linarith
    rw [hneg, eq_mul_inv_iff_mul_eq₀ hd, hq2]
    have hsum : -((-1 : ℝ) ^ n * q ^ (n + 1)) + (q ^ (n + 1))⁻¹ =
        (1 - (-1 : ℝ) ^ n * (q ^ (n + 1)) ^ 2) / q ^ (n + 1) := by
      field_simp; ring
    have hd2 : 1 - (-1 : ℝ) ^ n * (q ^ (n + 1)) ^ 2 ≠ 0 := by rwa [← hq2]
    rw [hsum]
    field_simp
  rw [show (fun k => F (n, k)) = fun k => q ^ (n + 1) / ((n : ℝ) + 1) * ((-1 : ℝ) ^ n * q ^ (2 * (n + 1))) ^ k
    from funext e, hv]
  exact h

/-- `g k = (-1)^k * (-log (1 - (-1)^k * q^(2k+1)))`. -/
noncomputable def g (k : ℕ) : ℝ := (-1) ^ k * (-Real.log (1 - (-1) ^ k * q ^ (2 * k + 1)))

lemma fiber_k (k : ℕ) : HasSum (fun n => F (n, k)) (g k) := by
  have h1 : |(-1 : ℝ) ^ k * q ^ (2 * k + 1)| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (qpow_nonneg _)]
    exact qpow_lt_one _ (by omega)
  exact (Real.hasSum_pow_div_log_of_abs_lt_one h1).mul_left _

/-- The exponent `L` of the OEIS constant. -/
noncomputable def L : ℝ := ∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A086927 (n + 1) : ℝ))

lemma hasSum_g : HasSum g L := by
  have hF := summable_F.hasSum
  have hn := hF.prod_fiberwise fiber_n
  have hk := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF).prod_fiberwise (fun k => fiber_k k)
  unfold L
  rw [hn.tsum_eq]
  exact hk

lemma exp_partial (N : ℕ) :
    Real.exp (∑ k ∈ range (2 * N), g k) =
      (∏ m ∈ range N, (1 + q ^ (4 * m + 3))) / (∏ m ∈ range N, (1 - q ^ (4 * m + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      Real.exp_add, Real.exp_add, ih, prod_range_succ, prod_range_succ]
    have h1 : 0 < 1 - q ^ (4 * N + 1) := by linarith [qpow_lt_one (4 * N + 1) (by omega)]
    have h3 : 0 < 1 + q ^ (4 * N + 3) := by linarith [qpow_pos (4 * N + 3)]
    have e1 : g (2 * N) = -Real.log (1 - q ^ (4 * N + 1)) := by
      simp only [g]; rw [pow_mul]; norm_num; ring_nf
    have e2 : g (2 * N + 1) = Real.log (1 + q ^ (4 * N + 3)) := by
      simp only [g]; rw [pow_succ, pow_mul]; norm_num; ring_nf
    rw [e1, e2, Real.exp_neg, Real.exp_log h1, Real.exp_log h3]
    have hp : (∏ m ∈ range N, (1 - q ^ (4 * m + 1))) ≠ 0 := by
      rw [prod_ne_zero_iff]; intro m _
      linarith [qpow_lt_one (4 * m + 1) (by omega)]
    field_simp

lemma x_eq : x = H q R / M q := by
  have h1 : Tendsto (fun N : ℕ => ∑ k ∈ range (2 * N), g k) atTop (𝓝 L) :=
    hasSum_g.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id)
  have h2 := (Real.continuous_exp.tendsto L).comp h1
  have h3 : Tendsto (fun N : ℕ => (∏ m ∈ range N, (1 + q ^ (4 * m + 3))) /
      (∏ m ∈ range N, (1 - q ^ (4 * m + 1)))) atTop (𝓝 (Real.exp L)) := by
    refine h2.congr (fun N => ?_)
    simp only [Function.comp, exp_partial]
  exact tendsto_nhds_unique h3 partial_prod_tendsto

lemma cf_step {v w : ℝ} {b : ℤ} (hw : 1 < w) (hv : v = b + 1 / w) :
    (GenContFract.of v).h = b ∧
    (GenContFract.of v).partDens.get? 0 = some (GenContFract.of w).h ∧
    ∀ n, (GenContFract.of v).partDens.get? (n + 1) = (GenContFract.of w).partDens.get? n := by
  have hw0 : 0 < w := by linarith
  have h1 : 0 < 1 / w := by positivity
  have h2 : 1 / w < 1 := by rw [div_lt_one hw0]; exact hw
  have hfl : ⌊v⌋ = b := by
    rw [Int.floor_eq_iff, hv]; constructor <;> linarith
  have hfr : Int.fract v = 1 / w := by
    rw [Int.fract, hfl, hv]; ring
  refine ⟨by rw [GenContFract.of_h_eq_floor, hfl], ?_, ?_⟩
  · have hs := GenContFract.of_s_head (v := v) (by rw [hfr]; exact h1.ne')
    unfold GenContFract.partDens
    rw [Stream'.Seq.map_get?]
    change (GenContFract.of v).s.get? 0 = _ at hs
    rw [hs, hfr, one_div, inv_inv, GenContFract.of_h_eq_floor]
    rfl
  · intro n
    unfold GenContFract.partDens
    rw [Stream'.Seq.map_get?, Stream'.Seq.map_get?, GenContFract.of_s_succ, hfr, one_div, inv_inv]

/-- Tails of the alternating continued fraction `A(1) + 1/(A(2) - 1/(A(3) + ...))`. -/
noncomputable def u (n : ℕ) : ℝ := H q (R ^ (n + 1)) / (q ^ (n + 1) * H q (R ^ (n + 2)))

lemma abs_R_pow_le (k : ℕ) (hk : 1 ≤ k) : |R ^ k| ≤ 1 / 4 := by
  rw [abs_pow]
  calc |R| ^ k ≤ |R| ^ 1 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le hk
    _ = |R| := pow_one _
    _ ≤ 1 / 4 := abs_R_le

lemma abs_R_pow_le2 (k : ℕ) (hk : 2 ≤ k) : |R ^ k| ≤ 1 / 16 := by
  rw [abs_pow]
  calc |R| ^ k ≤ |R| ^ 2 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le hk
    _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg R) abs_R_le 2
    _ = 1 / 16 := by norm_num

lemma u_gt_succ (n : ℕ) : 2 < u (n + 1) := by
  have hq1 : |q| ≤ 1 := by rw [abs_of_pos q_pos]; linarith [q_lt]
  have h1 := H_bounds_small hq1 (abs_R_pow_le2 (n + 2) (by omega))
  have h2 := H_bounds_small hq1 (abs_R_pow_le2 (n + 3) (by omega))
  have hq : q ^ (n + 2) ≤ 1 / 4 := by
    calc q ^ (n + 2) ≤ q ^ 2 := pow_le_pow_of_le_one q_pos.le (by linarith [q_lt]) (by omega)
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ q_pos.le q_lt.le 2
      _ = 1 / 4 := by norm_num
  have hqp := qpow_pos (n + 2)
  unfold u
  rw [lt_div_iff₀ (mul_pos hqp (by linarith [h2.1]))]
  nlinarith

lemma u_rec (n : ℕ) : u n = (A086927 (n + 1) : ℝ) + (-1 : ℝ) ^ n / u (n + 1) := by
  have hq1 : |q| ≤ 1 := by rw [abs_of_pos q_pos]; linarith [q_lt]
  have h := HR3 (le_trans (abs_R_pow_le (n + 1) (by omega)) (by norm_num))
  have e1 : R ^ (n + 1) * R = R ^ (n + 2) := by ring
  have e2 : R ^ (n + 2) * R = R ^ (n + 3) := by ring
  rw [e1, e2] at h
  have hH2 := (H_pos hq1 (abs_R_pow_le (n + 2) (by omega))).ne'
  have hH3 := (H_pos hq1 (abs_R_pow_le (n + 3) (by omega))).ne'
  have hqp := (qpow_pos (n + 1)).ne'
  have hq := q_pos.ne'
  unfold u
  rw [A_formula, h]
  have hRp : R ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * q ^ (n + 1) * q ^ (n + 1) := by
    unfold R
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, show 2 * (n + 1) = (n + 1) + (n + 1) by ring, pow_add]
    ring
  have hneg : (-q) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * q ^ (n + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hqp2 : q ^ (n + 1 + 1) = q ^ (n + 1) * q := by ring
  rw [hRp, hneg, hqp2, pow_succ (-1 : ℝ) n]
  field_simp
  ring

lemma u_gt (n : ℕ) : 2 < u n := by
  cases n with
  | zero =>
    rw [u_rec 0]
    have h1 := u_gt_succ 0
    simp only [A086927, pow_zero]
    push_cast
    have : 0 < 1 / u 1 := by positivity
    linarith
  | succ n => exact u_gt_succ n

lemma tail_dec1 (k : ℕ) :
    u (2 * k) - 1 = (((A086927 (2 * k + 1) - 1 : ℤ)) : ℝ) + 1 / u (2 * k + 1) := by
  rw [u_rec (2 * k), pow_mul]
  norm_num; push_cast; ring

lemma tail_dec2 (k : ℕ) :
    u (2 * k + 1) = (((A086927 (2 * k + 2) - 1 : ℤ)) : ℝ) + 1 / (u (2 * k + 2) / (u (2 * k + 2) - 1)) := by
  have := u_gt (2 * k + 2)
  have hne : u (2 * k + 2) ≠ 0 := by linarith
  rw [u_rec (2 * k + 1), pow_succ, pow_mul]
  norm_num; push_cast
  field_simp; ring

lemma tail_dec3 (k : ℕ) :
    u (2 * k + 2) / (u (2 * k + 2) - 1) = ((1 : ℤ) : ℝ) + 1 / (u (2 * (k + 1)) - 1) := by
  have := u_gt (2 * k + 2)
  have hne : u (2 * k + 2) - 1 ≠ 0 := by linarith
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  push_cast
  field_simp; ring

lemma z_gt (k : ℕ) : 1 < u (2 * k + 2) / (u (2 * k + 2) - 1) := by
  have := u_gt (2 * k + 2)
  rw [one_lt_div (by linarith)]; linarith

lemma tail_h (k : ℕ) : (GenContFract.of (u (2 * k) - 1)).h = ((A086927 (2 * k + 1) - 1 : ℤ) : ℝ) :=
  (cf_step (by linarith [u_gt (2 * k + 1)]) (tail_dec1 k)).1

lemma tail_cf (k : ℕ) : ∀ n : ℕ,
    (GenContFract.of (u (2 * n) - 1)).partDens.get? (3 * k) =
      some ((A086927 (2 * (n + k) + 2) : ℝ) - 1) ∧
    (GenContFract.of (u (2 * n) - 1)).partDens.get? (3 * k + 1) = some 1 ∧
    (GenContFract.of (u (2 * n) - 1)).partDens.get? (3 * k + 2) =
      some ((A086927 (2 * (n + k + 1) + 1) : ℝ) - 1) := by
  have key : ∀ n m, (GenContFract.of (u (2 * n) - 1)).partDens.get? (m + 3) =
      (GenContFract.of (u (2 * (n + 1)) - 1)).partDens.get? m := by
    intro n m
    have s1 := cf_step (by linarith [u_gt (2 * n + 1)]) (tail_dec1 n)
    have s2 := cf_step (z_gt n) (tail_dec2 n)
    have s3 := cf_step (show 1 < u (2 * (n + 1)) - 1 by linarith [u_gt (2 * (n + 1))]) (tail_dec3 n)
    rw [s1.2.2 (m + 2), s2.2.2 (m + 1), s3.2.2 m]
  induction k with
  | zero =>
    intro n
    have s1 := cf_step (by linarith [u_gt (2 * n + 1)]) (tail_dec1 n)
    have s2 := cf_step (z_gt n) (tail_dec2 n)
    have s3 := cf_step (show 1 < u (2 * (n + 1)) - 1 by linarith [u_gt (2 * (n + 1))]) (tail_dec3 n)
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * 0 = 0 by omega, s1.2.1, s2.1]; push_cast; ring_nf
    · rw [show 3 * 0 + 1 = 1 by omega, s1.2.2 0, s2.2.1, s3.1]; simp
    · rw [show 3 * 0 + 2 = 2 by omega, s1.2.2 1, s2.2.2 0, s3.2.1, tail_h (n + 1)]
      push_cast; ring_nf
  | succ k ih =>
    intro n
    obtain ⟨i1, i2, i3⟩ := ih (n + 1)
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * (k + 1) = 3 * k + 3 by ring, key, i1]
      rw [show n + 1 + k = n + (k + 1) by ring]
    · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, key, i2]
    · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, key, i3]
      rw [show n + 1 + k + 1 = n + (k + 1) + 1 by ring]

lemma x_dec : x = ((1 : ℤ) : ℝ) + 1 / (u 0 - 1) := by
  have hu := u_gt 0
  have hq1 : |q| ≤ 1 := by rw [abs_of_pos q_pos]; linarith [q_lt]
  have hM := M_pos hq1 (by linarith [q_lt])
  have hH2 := H_pos hq1 (abs_R_pow_le 2 (by omega))
  have hq := q_pos
  rw [x_eq]
  unfold u M at *
  norm_num at *
  have hne : H q R / (q * H q (R ^ 2)) - 1 ≠ 0 := by linarith
  have hM' : H q R - q * H q (R ^ 2) ≠ 0 := by linarith
  field_simp
  ring

lemma main_proved : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (3 * n - 3) = some 1 ∧
    oeisTerm x (3 * n - 2) = some ((A086927 (2 * n - 1) : ℝ) - 1) ∧
    oeisTerm x (3 * n - 1) = some ((A086927 (2 * n) : ℝ) - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have s0 := cf_step (show 1 < u 0 - 1 by linarith [u_gt 0]) x_dec
  refine ⟨?_, ?_, ?_⟩
  · rcases m with _ | m
    · simp only [show 3 * (0 + 1) - 3 = 0 by omega, oeisTerm, s0.1]; norm_num
    · rw [show 3 * (m + 1 + 1) - 3 = (3 * m + 1 + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 (3 * m + 1)]
      exact (tail_cf m 0).2.1
  · rcases m with _ | m
    · rw [show 3 * (0 + 1) - 2 = 0 + 1 by omega]
      simp only [oeisTerm, s0.2.1, tail_h 0]
      push_cast; simp
    · rw [show 3 * (m + 1 + 1) - 2 = (3 * m + 2 + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 (3 * m + 2), (tail_cf m 0).2.2]
      rw [show 2 * (0 + m + 1) + 1 = 2 * (m + 1 + 1) - 1 by omega]
  · rcases m with _ | m
    · rw [show 3 * (0 + 1) - 1 = (0 + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 0]
      simpa using (tail_cf 0 0).1
    · rw [show 3 * (m + 1 + 1) - 1 = (3 * (m + 1) + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 (3 * (m + 1)), (tail_cf (m + 1) 0).1]
      rw [show 2 * (0 + (m + 1)) + 2 = 2 * (m + 1 + 1) by omega]

-- Control checks against listed OEIS A174509 terms: 1, 9, 101, 1, 1029, 10401, 1, 105049, 1060901
lemma control_terms :
    oeisTerm x 0 = some 1 ∧
    oeisTerm x 1 = some 9 ∧
    oeisTerm x 2 = some 101 ∧
    oeisTerm x 3 = some 1 ∧
    oeisTerm x 4 = some 1029 ∧
    oeisTerm x 5 = some 10401 ∧
    oeisTerm x 6 = some 1 ∧
    oeisTerm x 7 = some 105049 ∧
    oeisTerm x 8 = some 1060901 := by
  have h1 := main_proved 1 (by omega)
  have h2 := main_proved 2 (by omega)
  have h3 := main_proved 3 (by omega)
  norm_num [A086927] at h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2⟩

end OMA.S_oeis_a174509

open OMA.S_oeis_a174509

theorem OMA.solution : type_of% @OMA.S_oeis_a174509.main := main_proved

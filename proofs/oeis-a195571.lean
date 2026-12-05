import OMAStatements.S_oeis_a195571
import Mathlib

namespace OMA.S_oeis_a195571

lemma s_sq : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)
lemma s_gt : (5.09 : ℝ) < Real.sqrt 26 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s_lt : Real.sqrt 26 < 5.1 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma x0_eq : x 0 = (1 + Real.sqrt 26) / 5 := by
  have h : Real.sqrt (1 + (1 / 5 : ℝ) ^ 2) = Real.sqrt 26 / 5 := by
    rw [show (1 : ℝ) + (1 / 5) ^ 2 = (Real.sqrt 26 / 5) ^ 2 by
      simp only [div_pow, s_sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  simp only [x, h]; ring

lemma floor_x0 : ⌊x 0⌋ = 1 := by
  rw [Int.floor_eq_iff, x0_eq]; constructor <;> push_cast <;> linarith [s_gt, s_lt]

lemma x1_eq : x 1 = (Real.sqrt 26 + 4) / 2 := by
  have h1 : x 0 - ⌊x 0⌋ = (Real.sqrt 26 - 4) / 5 := by rw [floor_x0, x0_eq]; push_cast; ring
  have hne : Real.sqrt 26 - 4 ≠ 0 := by linarith [s_gt]
  show 1 / (x 0 - ⌊x 0⌋) = _
  rw [h1]
  field_simp
  nlinarith [s_sq]

lemma floor_x1 : ⌊x 1⌋ = 4 := by
  rw [Int.floor_eq_iff, x1_eq]; constructor <;> push_cast <;> linarith [s_gt, s_lt]

lemma x2_eq : x 2 = (Real.sqrt 26 + 4) / 5 := by
  have h1 : x 1 - ⌊x 1⌋ = (Real.sqrt 26 - 4) / 2 := by rw [floor_x1, x1_eq]; push_cast; ring
  have hne : Real.sqrt 26 - 4 ≠ 0 := by linarith [s_gt]
  show 1 / (x 1 - ⌊x 1⌋) = _
  rw [h1]
  field_simp
  nlinarith [s_sq]

lemma floor_x2 : ⌊x 2⌋ = 1 := by
  rw [Int.floor_eq_iff, x2_eq]; constructor <;> push_cast <;> linarith [s_gt, s_lt]

lemma x3_eq : x 3 = x 0 := by
  have h1 : x 2 - ⌊x 2⌋ = (Real.sqrt 26 - 1) / 5 := by rw [floor_x2, x2_eq]; push_cast; ring
  have hne : Real.sqrt 26 - 1 ≠ 0 := by linarith [s_gt]
  show 1 / (x 2 - ⌊x 2⌋) = _
  rw [h1, x0_eq]
  field_simp
  nlinarith [s_sq]

lemma x_period : ∀ k, x (k + 3) = x k := by
  intro k
  induction k with
  | zero => exact x3_eq
  | succ k ih =>
    show 1 / (x (k + 3) - ⌊x (k + 3)⌋) = 1 / (x k - ⌊x k⌋)
    rw [ih]

lemma d_period (k : ℕ) : d (k + 3) = d k := by
  unfold d; rw [x_period]

lemma d0 : d 0 = 1 := floor_x0
lemma d1 : d 1 = 4 := floor_x1
lemma d2 : d 2 = 1 := floor_x2
lemma d3 : d 3 = 1 := by rw [d_period, d0]
lemma d4 : d 4 = 4 := by rw [show (4:ℕ) = 1 + 3 from rfl, d_period, d1]
lemma d5 : d 5 = 1 := by rw [show (5:ℕ) = 2 + 3 from rfl, d_period, d2]
lemma d6 : d 6 = 1 := by rw [show (6:ℕ) = 3 + 3 from rfl, d_period, d3]
lemma d7 : d 7 = 4 := by rw [show (7:ℕ) = 4 + 3 from rfl, d_period, d4]

lemma d_pos : ∀ k, 0 < d k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> simp [d0, d1, d2]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [d_period]; exact ih j (by omega)

lemma p_rec (k : ℕ) : p (k + 2) = d (k + 2) * p (k + 1) + p k := rfl
lemma q_rec (k : ℕ) : q (k + 2) = d (k + 2) * q (k + 1) + q k := rfl

lemma pv0 : p 0 = 1 := by simp [p, d0]
lemma pv1 : p 1 = 5 := by simp [p, d0, d1]
lemma pv2 : p 2 = 6 := by rw [p_rec, d2]; simp [pv1, pv0]
lemma pv3 : p 3 = 11 := by rw [show (3:ℕ) = 1 + 2 from rfl, p_rec, d3]; simp [pv1, pv2]
lemma pv4 : p 4 = 50 := by rw [show (4:ℕ) = 2 + 2 from rfl, p_rec, d4]; simp [pv2, pv3]
lemma pv5 : p 5 = 61 := by rw [show (5:ℕ) = 3 + 2 from rfl, p_rec, d5]; simp [pv3, pv4]
lemma pv6 : p 6 = 111 := by rw [show (6:ℕ) = 4 + 2 from rfl, p_rec, d6]; simp [pv4, pv5]
lemma pv7 : p 7 = 505 := by rw [show (7:ℕ) = 5 + 2 from rfl, p_rec, d7]; simp [pv5, pv6]
lemma qv0 : q 0 = 1 := by simp [q]
lemma qv1 : q 1 = 4 := by simp [q, d1]
lemma qv2 : q 2 = 5 := by rw [q_rec, d2]; simp [qv1, qv0]
lemma qv3 : q 3 = 9 := by rw [show (3:ℕ) = 1 + 2 from rfl, q_rec, d3]; simp [qv1, qv2]
lemma qv4 : q 4 = 41 := by rw [show (4:ℕ) = 2 + 2 from rfl, q_rec, d4]; simp [qv2, qv3]
lemma qv5 : q 5 = 50 := by rw [show (5:ℕ) = 3 + 2 from rfl, q_rec, d5]; simp [qv3, qv4]
lemma qv6 : q 6 = 91 := by rw [show (6:ℕ) = 4 + 2 from rfl, q_rec, d6]; simp [qv4, qv5]
lemma qv7 : q 7 = 414 := by rw [show (7:ℕ) = 5 + 2 from rfl, q_rec, d7]; simp [qv5, qv6]

lemma p_six : ∀ k, p (k + 6) = 10 * p (k + 3) + p k ∧ p (k + 7) = 10 * p (k + 4) + p (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp only [zero_add]
    rw [pv6, pv3, pv0, pv7, pv4, pv1]; norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have a1 : p (k + 1 + 7) = d (k + 8) * p (k + 7) + p (k + 6) := p_rec (k + 6)
    have a2 : p (k + 1 + 4) = d (k + 5) * p (k + 4) + p (k + 3) := p_rec (k + 3)
    have a3 : p (k + 1 + 1) = d (k + 2) * p (k + 1) + p k := p_rec k
    have h5 : d (k + 5) = d (k + 2) := d_period (k + 2)
    have h8 : d (k + 8) = d (k + 2) := by rw [show k + 8 = (k + 5) + 3 by ring, d_period, h5]
    rw [a1, a2, a3, h8, h5]
    have := ih.1; have := ih.2
    show d (k + 2) * p (k + 7) + p (k + 6) = 10 * (d (k + 2) * p (k + 4) + p (k + 3)) + (d (k + 2) * p (k + 1) + p k)
    rw [ih.2, ih.1]; ring

lemma q_six : ∀ k, q (k + 6) = 10 * q (k + 3) + q k ∧ q (k + 7) = 10 * q (k + 4) + q (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp only [zero_add]
    rw [qv6, qv3, qv0, qv7, qv4, qv1]; norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have a1 : q (k + 1 + 7) = d (k + 8) * q (k + 7) + q (k + 6) := q_rec (k + 6)
    have a2 : q (k + 1 + 4) = d (k + 5) * q (k + 4) + q (k + 3) := q_rec (k + 3)
    have a3 : q (k + 1 + 1) = d (k + 2) * q (k + 1) + q k := q_rec k
    have h5 : d (k + 5) = d (k + 2) := d_period (k + 2)
    have h8 : d (k + 8) = d (k + 2) := by rw [show k + 8 = (k + 5) + 3 by ring, d_period, h5]
    rw [a1, a2, a3, h8, h5]
    show d (k + 2) * q (k + 7) + q (k + 6) = 10 * (d (k + 2) * q (k + 4) + q (k + 3)) + (d (k + 2) * q (k + 1) + q k)
    rw [ih.2, ih.1]; ring

lemma det_pq : ∀ k, p (k + 1) * q k - p k * q (k + 1) = (-1) ^ k := by
  intro k
  induction k with
  | zero => simp [pv0, pv1, qv0, qv1]
  | succ k ih =>
    rw [p_rec, q_rec, pow_succ]
    linear_combination (-1 : ℤ) * ih

lemma pq_pos : ∀ k, 0 < p k ∧ 0 < q k ∧ 0 < p (k + 1) ∧ 0 < q (k + 1) := by
  intro k
  induction k with
  | zero => simp [pv0, pv1, qv0, qv1]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨h3, h4, ?_, ?_⟩
    · rw [p_rec]; have := d_pos (k + 2); positivity
    · rw [q_rec]; have := d_pos (k + 2); positivity

lemma cop (k : ℕ) : IsCoprime (p k) (q k) := by
  refine ⟨-(q (k + 1)) * (-1) ^ k, p (k + 1) * (-1) ^ k, ?_⟩
  have h := det_pq k
  have hsq : ((-1 : ℤ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; simp
  linear_combination ((-1 : ℤ) ^ k) * h + hsq

lemma par : ∀ k, (k % 3 = 0 → p k % 2 = 1 ∧ q k % 2 = 1) ∧ (k % 3 ≠ 0 → (p k + q k) % 2 = 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 6 with h | h
    · interval_cases k <;> simp [pv0, pv1, pv2, pv3, pv4, pv5, qv0, qv1, qv2, qv3, qv4, qv5]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
      have hp := (p_six j).1
      have hq := (q_six j).1
      have := ih j (by omega)
      constructor
      · intro h3
        have := this.1 (by omega)
        omega
      · intro h3
        have := this.2 (by omega)
        omega

lemma a_val (k : ℕ) : (a (k + 1) : ℤ) = (if k % 3 = 0 then 1 else 2) * (p k * q k) := by
  have hc := cop k
  have hpq := pq_pos k
  have hP := hpq.1
  have hQ := hpq.2.1
  have hpar := par k
  have hP2 : IsCoprime (p k ^ 2 - q k ^ 2) (p k) := by
    have h1 : IsCoprime (-(q k ^ 2)) (p k) := (hc.symm.pow_left).neg_left
    have h2 := h1.add_mul_left_left (p k)
    have : -(q k ^ 2) + p k * p k = p k ^ 2 - q k ^ 2 := by ring
    rwa [this] at h2
  have hQ2 : IsCoprime (p k ^ 2 - q k ^ 2) (q k) := by
    have h1 : IsCoprime (p k ^ 2) (q k) := hc.pow_left
    have h3 : IsCoprime (p k ^ 2 + q k * (-(q k))) (q k) := h1.add_mul_left_left (-(q k))
    have : p k ^ 2 + q k * (-(q k)) = p k ^ 2 - q k ^ 2 := by ring
    rwa [this] at h3
  have hexp : a (k + 1) = ((((p k : ℤ) : ℚ) ^ 2 - ((q k : ℤ) : ℚ) ^ 2) /
      (2 * ((p k : ℤ) : ℚ) * ((q k : ℤ) : ℚ))).den := by
    simp [a]
  by_cases h3 : k % 3 = 0
  · rw [if_pos h3]
    obtain ⟨hpo, hqo⟩ := hpar.1 h3
    obtain ⟨s, hs⟩ : ∃ s, p k = 2 * s + 1 := ⟨p k / 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, q k = 2 * t + 1 := ⟨q k / 2, by omega⟩
    obtain ⟨U, hU⟩ : ∃ U, p k ^ 2 - q k ^ 2 = 2 * U :=
      ⟨2 * (s * s + s - t * t - t), by rw [hs, ht]; ring⟩
    have hUp : IsCoprime U (p k) := by
      rw [hU] at hP2; exact hP2.of_mul_left_right
    have hUq : IsCoprime U (q k) := by
      rw [hU] at hQ2; exact hQ2.of_mul_left_right
    have hUc : IsCoprime U (p k * q k) := hUp.mul_right hUq
    have hval : (((p k : ℤ) : ℚ) ^ 2 - ((q k : ℤ) : ℚ) ^ 2) / (2 * ((p k : ℤ) : ℚ) * ((q k : ℤ) : ℚ))
        = ((U : ℤ) : ℚ) / ((p k * q k : ℤ) : ℚ) := by
      have hP' : ((p k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
      have hQ' : ((q k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hU' : ((p k : ℤ) : ℚ) ^ 2 - ((q k : ℤ) : ℚ) ^ 2 = 2 * (U : ℚ) := by exact_mod_cast hU
      rw [hU']; push_cast; field_simp
    rw [hexp, hval]
    have := Rat.den_div_eq_of_coprime (a := U) (b := p k * q k) (by positivity)
      (Int.isCoprime_iff_gcd_eq_one.mp hUc)
    rw [this]; ring
  · rw [if_neg h3]
    have hodd := hpar.2 h3
    obtain ⟨m, hm⟩ : ∃ m, p k ^ 2 - q k ^ 2 = 2 * m + 1 := by
      have : (p k ^ 2 - q k ^ 2) % 2 = 1 := by
        have h1 : p k ^ 2 - q k ^ 2 = (p k + q k) * (p k - q k) := by ring
        rw [h1, Int.mul_emod]
        have : (p k - q k) % 2 = 1 := by omega
        rw [this, hodd]; norm_num
      exact ⟨(p k ^ 2 - q k ^ 2) / 2, by omega⟩
    have h2 : IsCoprime (p k ^ 2 - q k ^ 2) 2 := by
      rw [hm]; exact ⟨1, -m, by ring⟩
    have hc2 : IsCoprime (p k ^ 2 - q k ^ 2) (2 * p k * q k) :=
      (h2.mul_right hP2).mul_right hQ2
    have hval : (((p k : ℤ) : ℚ) ^ 2 - ((q k : ℤ) : ℚ) ^ 2) / (2 * ((p k : ℤ) : ℚ) * ((q k : ℤ) : ℚ))
        = (((p k ^ 2 - q k ^ 2 : ℤ)) : ℚ) / ((2 * p k * q k : ℤ) : ℚ) := by
      push_cast; rfl
    rw [hexp, hval]
    have := Rat.den_div_eq_of_coprime (a := p k ^ 2 - q k ^ 2) (b := 2 * p k * q k) (by positivity)
      (Int.isCoprime_iff_gcd_eq_one.mp hc2)
    rw [this]; ring

end OMA.S_oeis_a195571

theorem OMA.solution : type_of% @OMA.S_oeis_a195571.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  have e1 : j + 10 - 3 = (j + 6) + 1 := by omega
  have e2 : j + 10 - 6 = (j + 3) + 1 := by omega
  have e3 : j + 10 - 9 = j + 1 := by omega
  rw [e1, e2, e3, show j + 10 = (j + 9) + 1 by omega, OMA.S_oeis_a195571.a_val, OMA.S_oeis_a195571.a_val,
    OMA.S_oeis_a195571.a_val, OMA.S_oeis_a195571.a_val]
  have c1 : (j + 9) % 3 = (j + 6) % 3 := by omega
  have c2 : (j + 6) % 3 = (j + 3) % 3 := by omega
  have c3 : (j + 3) % 3 = j % 3 := by omega
  rw [c1, c2, c3]
  have hp := (OMA.S_oeis_a195571.p_six (j + 3)).1
  have hp' := (OMA.S_oeis_a195571.p_six j).1
  have hq := (OMA.S_oeis_a195571.q_six (j + 3)).1
  have hq' := (OMA.S_oeis_a195571.q_six j).1
  rw [show j + 3 + 6 = j + 9 by ring] at hp hq
  rw [show j + 3 + 3 = j + 6 by ring] at hp hq
  rw [hp, hq, hp', hq']
  split_ifs <;> ring

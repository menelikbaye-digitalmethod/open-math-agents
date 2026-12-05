import OMAStatements.S_oeis_a227777

namespace A227777

open Real

/-- Partial quotients of `e = [1; 0, 1, 1, 2, 1, 1, 4, 1, 1, 6, ...]`. -/
def cfa (i : ℕ) : ℕ := if i % 3 = 1 then 2 * (i / 3) else 1

/-- Numerators of the convergents. -/
def cfp : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (i + 2) => cfa (i + 2) * cfp (i + 1) + cfp i

/-- Denominators of the convergents. -/
def cfq : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | (i + 2) => cfa (i + 2) * cfq (i + 1) + cfq i

theorem cfp_rec (i : ℕ) : cfp (i + 2) = cfa (i + 2) * cfp (i + 1) + cfp i := by
  rw [cfp]

theorem cfq_rec (i : ℕ) : cfq (i + 2) = cfa (i + 2) * cfq (i + 1) + cfq i := by
  rw [cfq]

/-- The signed error `(-1)^i (q_i e - p_i)`, which turns out to be positive. -/
noncomputable def Y (i : ℕ) : ℝ := (-1 : ℝ) ^ i * ((cfq i : ℝ) * exp 1 - (cfp i : ℝ))

theorem Y_rec (i : ℕ) : Y (i + 2) = Y i - (cfa (i + 2) : ℝ) * Y (i + 1) := by
  unfold Y
  rw [cfq_rec, cfp_rec]
  push_cast
  ring

/-- The integrals of Cohn's proof. -/
noncomputable def J (a b : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x ^ a * (1 - x) ^ b * exp x

theorem J_cont (a b : ℕ) : Continuous fun x : ℝ => x ^ a * (1 - x) ^ b * exp x := by
  fun_prop

theorem J_pos (a b : ℕ) : 0 < J a b := by
  unfold J
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (J_cont a b).intervalIntegrable _ _
  · intro x hx
    have h1 : 0 < x := hx.1
    have h2 : 0 < 1 - x := by linarith [hx.2]
    positivity
  · norm_num

theorem J_add (a b : ℕ) : J (a + 1) b + J a (b + 1) = J a b := by
  unfold J
  rw [← intervalIntegral.integral_add ((J_cont _ _).intervalIntegrable _ _)
    ((J_cont _ _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

theorem J_ibp (a b : ℕ) :
    ((a : ℝ) + 1) * J a (b + 1) - ((b : ℝ) + 1) * J (a + 1) b + J (a + 1) (b + 1) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ (a + 1) * (1 - x) ^ (b + 1) * exp x)
        (((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1) * exp x)
          - ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b * exp x)
          + x ^ (a + 1) * (1 - x) ^ (b + 1) * exp x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * x ^ a) x := by
      simpa using hasDerivAt_pow (a + 1) x
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (b + 1))
        ((((b + 1 : ℕ) : ℝ) * (1 - x) ^ (b + 1 - 1)) * (-1)) x :=
      (hasDerivAt_pow (b + 1) (1 - x)).comp x ((hasDerivAt_id' x).const_sub 1)
    have h3 := (h1.fun_mul h2).fun_mul (Real.hasDerivAt_exp x)
    refine h3.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hint : IntervalIntegrable (fun x : ℝ =>
      ((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1) * exp x)
          - ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b * exp x)
          + x ^ (a + 1) * (1 - x) ^ (b + 1) * exp x) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have e1 : ∫ x in (0:ℝ)..1, (((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1) * exp x)
          - ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b * exp x)
          + x ^ (a + 1) * (1 - x) ^ (b + 1) * exp x)
      = ((a : ℝ) + 1) * J a (b + 1) - ((b : ℝ) + 1) * J (a + 1) b + J (a + 1) (b + 1) := by
    unfold J
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  rw [← e1, h]
  simp

theorem J00 : J 0 0 = exp 1 - 1 := by
  unfold J
  simp [integral_exp]

theorem J10 : J 1 0 = 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun x : ℝ => x * exp x) (exp x + x * exp x) x := by
    intro x _
    have h3 := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_exp x)
    exact h3.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => exp x + x * exp x) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have e1 : ∫ x in (0:ℝ)..1, (exp x + x * exp x) = J 0 0 + J 1 0 := by
    unfold J
    rw [← intervalIntegral.integral_add ((J_cont _ _).intervalIntegrable _ _)
      ((J_cont _ _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [e1, J00] at h
  simp at h
  linarith

theorem J01 : J 0 1 = exp 1 - 2 := by
  have := J_add 0 0
  rw [J00, J10] at this
  linarith

theorem cfa_three (n : ℕ) : cfa (3 * n + 3) = 1 := by
  unfold cfa
  split_ifs with h <;> omega

theorem cfa_four (n : ℕ) : cfa (3 * n + 4) = 2 * (n + 1) := by
  unfold cfa
  split_ifs with h <;> omega

theorem cfa_five (n : ℕ) : cfa (3 * n + 5) = 1 := by
  unfold cfa
  split_ifs with h <;> omega

theorem Y_J (n : ℕ) :
    Y (3 * n) = J n n / (n.factorial : ℝ) ∧ Y (3 * n + 1) = J (n + 1) n / (n.factorial : ℝ)
      ∧ Y (3 * n + 2) = J n (n + 1) / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [Y, cfq, cfp, J00]
    · simp [Y, cfq, cfp, J10]
    · simp [Y, cfq, cfp, cfa, J01]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have r3 : Y (3 * n + 3) = Y (3 * n + 1) - Y (3 * n + 2) := by
      have := Y_rec (3 * n + 1)
      rw [cfa_three] at this
      simpa using this
    have r4 : Y (3 * n + 4) = Y (3 * n + 2) - 2 * ((n : ℝ) + 1) * Y (3 * n + 3) := by
      have := Y_rec (3 * n + 2)
      rw [cfa_four] at this
      simpa using this
    have r5 : Y (3 * n + 5) = Y (3 * n + 3) - Y (3 * n + 4) := by
      have := Y_rec (3 * n + 3)
      rw [cfa_five] at this
      simpa using this
    have i1 := J_ibp n n
    have i2 : ((n : ℝ) + 1) * J n (n + 2) - ((((n + 1 : ℕ)) : ℝ) + 1) * J (n + 1) (n + 1)
        + J (n + 1) (n + 2) = 0 := J_ibp n (n + 1)
    push_cast at i2
    have s1 : J (n + 2) (n + 1) + J (n + 1) (n + 2) = J (n + 1) (n + 1) := J_add (n + 1) (n + 1)
    have s2 : J (n + 1) (n + 1) + J n (n + 2) = J n (n + 1) := J_add n (n + 1)
    have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hpos : (0:ℝ) < (n.factorial : ℝ) := by positivity
    have hn1 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    have e3 : Y (3 * n + 3) = J (n + 1) (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [r3, h1, h2, hf]
      field_simp
      linarith
    have e4 : Y (3 * n + 4) = J (n + 2) (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [r4, h2, e3, hf]
      field_simp
      linear_combination (-1 : ℝ) * s1 + i2 - ((n : ℝ) + 1) * s2
    have e5 : Y (3 * n + 5) = J (n + 1) (n + 2) / ((n + 1).factorial : ℝ) := by
      rw [r5, e3, e4]
      field_simp
      linarith
    exact ⟨e3, e4, e5⟩

theorem Y_pos (i : ℕ) : 0 < Y i := by
  obtain ⟨h0, h1, h2⟩ := Y_J (i / 3)
  have hpos : (0:ℝ) < ((i / 3).factorial : ℝ) := by positivity
  have hi : i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 ∨ i = 3 * (i / 3) + 2 := by omega
  rcases hi with h | h | h
  · rw [h, h0]; exact div_pos (J_pos _ _) hpos
  · rw [h, h1]; exact div_pos (J_pos _ _) hpos
  · rw [h, h2]; exact div_pos (J_pos _ _) hpos

theorem Yq (i : ℕ) : Y i * (cfq (i + 1) : ℝ) + Y (i + 1) * (cfq i : ℝ) = 1 := by
  induction i with
  | zero => simp [Y, cfq, cfp]
  | succ i ih =>
    have h1 := Y_rec i
    have h2 := cfq_rec i
    have h3 : (cfq (i + 2) : ℝ) = (cfa (i + 2) : ℝ) * (cfq (i + 1) : ℝ) + (cfq i : ℝ) := by
      rw [h2]; push_cast; ring
    show Y (i + 1) * (cfq (i + 2) : ℝ) + Y (i + 2) * (cfq (i + 1) : ℝ) = 1
    rw [h1, h3]
    linear_combination ih


/-! ### Generic facts about the convergents -/

theorem cfa_pos (i : ℕ) (hi : 2 ≤ i) : 1 ≤ cfa i := by
  unfold cfa
  split_ifs with h <;> omega

theorem cfq_pos' : ∀ i : ℕ, 1 ≤ cfq (i + 2)
  | 0 => by decide
  | 1 => by decide
  | (i + 2) => by
    rw [cfq_rec]
    exact le_trans (cfq_pos' i) (Nat.le_add_left _ _)

theorem cfq_pos (i : ℕ) (hi : 2 ≤ i) : 1 ≤ cfq i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  exact cfq_pos' j

theorem cfq_ge (i : ℕ) : i + 1 ≤ cfq (i + 3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h1 : cfq (i + 4) = cfa (i + 4) * cfq (i + 3) + cfq (i + 2) := cfq_rec (i + 2)
    have h2 := cfa_pos (i + 4) (by omega)
    have h3 := cfq_pos' i
    have h4 : cfq (i + 3) ≤ cfa (i + 4) * cfq (i + 3) := Nat.le_mul_of_pos_left _ h2
    show i + 1 + 1 ≤ cfq (i + 4)
    omega

theorem Y_lt (i : ℕ) (hi : 2 ≤ i) : Y i * (cfq (i + 1) : ℝ) < 1 := by
  have h := Yq i
  have h1 := Y_pos (i + 1)
  have h2 : (1:ℝ) ≤ (cfq i : ℝ) := by exact_mod_cast cfq_pos i hi
  nlinarith

theorem Y_gt (i : ℕ) (hi : 2 ≤ i) : (cfa (i + 2) : ℝ) < Y i * (cfq (i + 2) : ℝ) := by
  have h := Yq i
  have hr := Y_rec i
  have h2 := Y_pos (i + 2)
  have hq : (cfq (i + 2) : ℝ) = (cfa (i + 2) : ℝ) * (cfq (i + 1) : ℝ) + (cfq i : ℝ) := by
    rw [cfq_rec]; push_cast; ring
  have hqi : (1:ℝ) ≤ (cfq i : ℝ) := by exact_mod_cast cfq_pos i hi
  have key : Y i * (cfq (i + 2) : ℝ) - (cfa (i + 2) : ℝ) = (cfq i : ℝ) * Y (i + 2) := by
    rw [hq, hr]
    linear_combination (cfa (i + 2) : ℝ) * h
  have hpos : 0 < (cfq i : ℝ) * Y (i + 2) := mul_pos (by linarith) h2
  linarith

theorem X_even (i : ℕ) (h : Even i) : (cfq i : ℝ) * exp 1 - (cfp i : ℝ) = Y i := by
  unfold Y
  rw [h.neg_one_pow, one_mul]

theorem X_odd (i : ℕ) (h : Odd i) : (cfq i : ℝ) * exp 1 - (cfp i : ℝ) = - Y i := by
  unfold Y
  rw [h.neg_one_pow]
  ring

/-! ### A Farey-type lemma -/

theorem farey_left (Q Q' : ℕ) (hQ' : 0 < Q') (Xu Xw D d : ℝ)
    (hdet : Xu * (Q' : ℝ) - Xw * (Q : ℝ) = 1) (hdD : d < D)
    (hu : D * (Q : ℝ) < Xu) (hw : Xw ≤ d * (Q' : ℝ))
    (hHK : (D * (Q' : ℝ) - Xw) * (d * (Q' : ℝ) - Xw) ≤ D - d) :
    ∃ t : ℕ, 1 ≤ t ∧ d * ((Q : ℝ) + (t : ℝ) * (Q' : ℝ)) < Xu + (t : ℝ) * Xw ∧
      Xu + (t : ℝ) * Xw ≤ D * ((Q : ℝ) + (t : ℝ) * (Q' : ℝ)) ∧
      (Q : ℝ) + (t : ℝ) * (Q' : ℝ) < 1 / (D * (Q' : ℝ) - Xw) + (Q' : ℝ) := by
  have hQ'r : (0:ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'
  have hQr : (0:ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = D * (Q' : ℝ) - Xw := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = d * (Q' : ℝ) - Xw := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Xu - D * (Q : ℝ) := ⟨_, rfl⟩
  rw [← hH, ← hK] at hHK
  rw [← hH]
  have hGpos : 0 < G := by rw [hG]; linarith
  have hKnn : 0 ≤ K := by rw [hK]; linarith
  have hHK' : H - K = (D - d) * (Q' : ℝ) := by rw [hH, hK]; ring
  have hHpos : 0 < H := by nlinarith
  have hid : G * (Q' : ℝ) + H * (Q : ℝ) = 1 := by rw [hG, hH]; linarith
  have hGH : 0 ≤ G / H := by positivity
  have ht1 : G / H ≤ (⌈G / H⌉₊ : ℝ) := Nat.le_ceil _
  have ht2 : (⌈G / H⌉₊ : ℝ) < G / H + 1 := Nat.ceil_lt_add_one hGH
  have ht1' : G ≤ (⌈G / H⌉₊ : ℝ) * H := by
    have := mul_le_mul_of_nonneg_right ht1 hHpos.le
    rwa [div_mul_cancel₀ _ hHpos.ne'] at this
  have ht2' : (⌈G / H⌉₊ : ℝ) * H < G + H := by
    have := mul_lt_mul_of_pos_right ht2 hHpos
    rwa [add_mul, div_mul_cancel₀ _ hHpos.ne', one_mul] at this
  have htpos : 0 < ⌈G / H⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈G / H⌉₊ := ⟨_, rfl⟩
  rw [← ht] at ht1' ht2' htpos
  have htr : (0:ℝ) < (t : ℝ) := by exact_mod_cast htpos
  refine ⟨t, htpos, ?_, ?_, ?_⟩
  · -- strict lower inequality: t K < G + (D - d) Q
    have hgoal : (t : ℝ) * K < G + (D - d) * (Q : ℝ) := by
      rcases hKnn.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero]
        have : 0 ≤ (D - d) * (Q : ℝ) := mul_nonneg (by linarith) hQr
        linarith
      · -- t K H < (G + H) K ≤ (G + (D-d) Q) H
        have h1 : (t : ℝ) * H * K < (G + H) * K := mul_lt_mul_of_pos_right ht2' hpos
        have h2 : (G + H) * K ≤ (G + (D - d) * (Q : ℝ)) * H := by
          have e : (G + (D - d) * (Q : ℝ)) * H - (G + H) * K = (D - d) - H * K := by
            have : G * (H - K) = G * ((D - d) * (Q' : ℝ)) := by rw [hHK']
            linear_combination this + (D - d) * hid
          linarith
        have h3 : (t : ℝ) * K * H < (G + (D - d) * (Q : ℝ)) * H := by
          calc (t : ℝ) * K * H = (t : ℝ) * H * K := by ring
            _ < (G + H) * K := h1
            _ ≤ _ := h2
        exact lt_of_mul_lt_mul_right h3 hHpos.le
    rw [hG, hK] at hgoal
    linarith
  · rw [hG, hH] at ht1'
    linarith
  · -- Q + t Q' < 1 / H + Q'
    have h1 : ((Q : ℝ) + (t : ℝ) * (Q' : ℝ) - (Q' : ℝ)) * H < 1 := by
      have : ((t : ℝ) * H - G - H) * (Q' : ℝ) < 0 := mul_neg_of_neg_of_pos (by linarith) hQ'r
      linarith
    have h2 : (Q : ℝ) + (t : ℝ) * (Q' : ℝ) - (Q' : ℝ) < 1 / H := by
      rw [lt_div_iff₀ hHpos]
      exact h1
    linarith

/-! ### The partial sums `s n` and the number `e` -/

open OMA.S_oeis_a227777 in
theorem s_real (n : ℕ) :
    ((s n : ℚ) : ℝ) = ∑ m ∈ Finset.range (n + 1), (1:ℝ) ^ m / (m.factorial : ℝ) := by
  unfold OMA.S_oeis_a227777.s
  push_cast
  simp

open OMA.S_oeis_a227777 in
theorem s_succ (n : ℕ) :
    ((s (n + 1) : ℚ) : ℝ) = ((s n : ℚ) : ℝ) + 1 / ((n + 1).factorial : ℝ) := by
  rw [s_real, s_real, Finset.sum_range_succ]
  simp

open OMA.S_oeis_a227777 in
theorem s_le_e (n : ℕ) : ((s n : ℚ) : ℝ) ≤ exp 1 := by
  rw [s_real]
  exact Real.sum_le_exp_of_nonneg zero_le_one (n + 1)

open OMA.S_oeis_a227777 in
theorem e_sub_s_le (n : ℕ) :
    exp 1 - ((s n : ℚ) : ℝ) ≤ ((n : ℝ) + 2) / (((n + 1).factorial : ℝ) * ((n : ℝ) + 1)) := by
  have h := Real.exp_bound (x := 1) (by simp) (n := n + 1) (Nat.succ_pos n)
  rw [← s_real] at h
  have h2 := le_trans (le_abs_self _) h
  refine le_trans h2 (le_of_eq ?_)
  simp only [abs_one, one_pow, one_mul]
  push_cast
  ring


/-! ### Recurrences along a period of six -/

theorem q_any (k m c : ℕ) (h : cfa (6 * k + (m + 2)) = c) :
    cfq (6 * k + (m + 2)) = c * cfq (6 * k + (m + 2) - 1) + cfq (6 * k + (m + 2) - 2) := by
  have e := cfq_rec (6 * k + m)
  rw [show 6 * k + m + 2 = 6 * k + (m + 2) by omega] at e
  rw [show 6 * k + m + 1 = 6 * k + (m + 2) - 1 by omega] at e
  rw [show 6 * k + m = 6 * k + (m + 2) - 2 by omega] at e
  rw [h] at e
  exact e

theorem Y_any (k m c : ℕ) (h : cfa (6 * k + (m + 2)) = c) :
    Y (6 * k + (m + 2)) = Y (6 * k + m) - (c : ℝ) * Y (6 * k + m + 1) := by
  have e := Y_rec (6 * k + m)
  rw [show 6 * k + m + 2 = 6 * k + (m + 2) by omega] at e
  rw [h] at e
  exact e

theorem q2 (k : ℕ) : cfq (6 * k + 2) = cfq (6 * k + 1) + cfq (6 * k) := by
  simpa using q_any k 0 (1) (by unfold cfa; split_ifs <;> omega)

theorem q3 (k : ℕ) : cfq (6 * k + 3) = cfq (6 * k + 2) + cfq (6 * k + 1) := by
  simpa using q_any k 1 (1) (by unfold cfa; split_ifs <;> omega)

theorem q4 (k : ℕ) : cfq (6 * k + 4) = (4 * k + 2) * cfq (6 * k + 3) + cfq (6 * k + 2) := by
  simpa using q_any k 2 (4 * k + 2) (by unfold cfa; split_ifs <;> omega)

theorem q5 (k : ℕ) : cfq (6 * k + 5) = cfq (6 * k + 4) + cfq (6 * k + 3) := by
  simpa using q_any k 3 (1) (by unfold cfa; split_ifs <;> omega)

theorem q6 (k : ℕ) : cfq (6 * k + 6) = cfq (6 * k + 5) + cfq (6 * k + 4) := by
  simpa using q_any k 4 (1) (by unfold cfa; split_ifs <;> omega)

theorem y6 (k : ℕ) : Y (6 * k + 6) = Y (6 * k + 4) - Y (6 * k + 5) := by
  simpa using Y_any k 4 1 (by unfold cfa; split_ifs <;> omega)

theorem q7 (k : ℕ) : cfq (6 * k + 7) = (4 * k + 4) * cfq (6 * k + 6) + cfq (6 * k + 5) := by
  simpa using q_any k 5 (4 * k + 4) (by unfold cfa; split_ifs <;> omega)

theorem q8 (k : ℕ) : cfq (6 * k + 8) = cfq (6 * k + 7) + cfq (6 * k + 6) := by
  simpa using q_any k 6 (1) (by unfold cfa; split_ifs <;> omega)

theorem y8 (k : ℕ) : Y (6 * k + 8) = Y (6 * k + 6) - Y (6 * k + 7) := by
  simpa using Y_any k 6 1 (by unfold cfa; split_ifs <;> omega)

theorem q9 (k : ℕ) : cfq (6 * k + 9) = cfq (6 * k + 8) + cfq (6 * k + 7) := by
  simpa using q_any k 7 (1) (by unfold cfa; split_ifs <;> omega)

theorem q10 (k : ℕ) : cfq (6 * k + 10) = (4 * k + 6) * cfq (6 * k + 9) + cfq (6 * k + 8) := by
  simpa using q_any k 8 (4 * k + 6) (by unfold cfa; split_ifs <;> omega)

theorem q11 (k : ℕ) : cfq (6 * k + 11) = cfq (6 * k + 10) + cfq (6 * k + 9) := by
  simpa using q_any k 9 (1) (by unfold cfa; split_ifs <;> omega)

theorem q12 (k : ℕ) : cfq (6 * k + 12) = cfq (6 * k + 11) + cfq (6 * k + 10) := by
  simpa using q_any k 10 (1) (by unfold cfa; split_ifs <;> omega)

theorem q13 (k : ℕ) : cfq (6 * k + 13) = (4 * k + 8) * cfq (6 * k + 12) + cfq (6 * k + 11) := by
  simpa using q_any k 11 (4 * k + 8) (by unfold cfa; split_ifs <;> omega)

theorem q1_ge (m : ℕ) : 4 * m * cfq (6 * m) ≤ cfq (6 * m + 1) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have e1 : 6 * (k + 1) + 1 = 6 * k + 7 := by ring
    have e2 : 6 * (k + 1) = 6 * k + 6 := by ring
    have e3 : 4 * (k + 1) = 4 * k + 4 := by ring
    rw [e1, e2, e3, q7 k]
    exact Nat.le_add_right _ _
/-! ### Growth of the denominators -/

theorem growth (m : ℕ) (hm : 15 ≤ m) : (4 * m + 10).factorial ≤ 4 * m * cfq (6 * m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have r1 := q1_ge m
    have r2 := q2 m
    have r3 := q3 m
    have r4 := q4 m
    have r5 := q5 m
    have r6 := q6 m
    -- q_{6m+3} ≥ (8m+1) q_{6m} and q_{6m+6} ≥ (8m+5) q_{6m+3}
    have s3 : (8 * m + 1) * cfq (6 * m) ≤ cfq (6 * m + 3) := by nlinarith
    have s4 : (4 * m + 2) * cfq (6 * m + 3) ≤ cfq (6 * m + 4) := by omega
    have s6 : (8 * m + 5) * cfq (6 * m + 3) ≤ cfq (6 * m + 6) := by nlinarith
    have s7 : (8 * m + 5) * ((8 * m + 1) * cfq (6 * m)) ≤ cfq (6 * m + 6) :=
      le_trans (Nat.mul_le_mul_left _ s3) s6
    have e1 : (4 * m + 14).factorial = (4 * m + 14) * (4 * m + 13).factorial :=
      Nat.factorial_succ (4 * m + 13)
    have e2 : (4 * m + 13).factorial = (4 * m + 13) * (4 * m + 12).factorial :=
      Nat.factorial_succ (4 * m + 12)
    have e3 : (4 * m + 12).factorial = (4 * m + 12) * (4 * m + 11).factorial :=
      Nat.factorial_succ (4 * m + 11)
    have e4 : (4 * m + 11).factorial = (4 * m + 11) * (4 * m + 10).factorial :=
      Nat.factorial_succ (4 * m + 10)
    have a1 : (4 * m + 14) * (4 * m + 13) ≤ (8 * m + 5) * (8 * m + 1) := by nlinarith
    have a2 : (4 * m + 12) * (4 * m + 11) ≤ (8 * m + 5) * (8 * m + 1) := by nlinarith
    show (4 * (m + 1) + 10).factorial ≤ 4 * (m + 1) * cfq (6 * (m + 1)) ^ 2
    have e0 : (4 * (m + 1) + 10).factorial = (4 * m + 14).factorial := by
      rw [show 4 * (m + 1) + 10 = 4 * m + 14 by ring]
    have e5 : cfq (6 * (m + 1)) = cfq (6 * m + 6) := by
      rw [show 6 * (m + 1) = 6 * m + 6 by ring]
    rw [e0, e5, e1, e2, e3, e4]
    calc (4 * m + 14) * ((4 * m + 13) * ((4 * m + 12) * ((4 * m + 11) * (4 * m + 10).factorial)))
        = ((4 * m + 14) * (4 * m + 13)) * (((4 * m + 12) * (4 * m + 11)) * (4 * m + 10).factorial) := by
          ring
      _ ≤ ((8 * m + 5) * (8 * m + 1)) * (((8 * m + 5) * (8 * m + 1)) * (4 * m * cfq (6 * m) ^ 2)) :=
          Nat.mul_le_mul a1 (Nat.mul_le_mul a2 ih)
      _ = 4 * m * ((8 * m + 5) * ((8 * m + 1) * cfq (6 * m))) ^ 2 := by ring
      _ ≤ 4 * m * cfq (6 * m + 6) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s7 2)
      _ ≤ 4 * (m + 1) * cfq (6 * m + 6) ^ 2 := Nat.mul_le_mul_right _ (by omega)

/-! ### Small cases -/

/-- `n! * s n`. -/
def sA : ℕ → ℕ
  | 0 => 1
  | (n + 1) => (n + 1) * sA n + 1

open OMA.S_oeis_a227777 in
theorem s_eq (n : ℕ) : ((s n : ℚ) : ℝ) = (sA n : ℝ) / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [s_real, sA]
  | succ n ih =>
    rw [s_succ, ih]
    have h1 : (0:ℝ) < (n.factorial : ℝ) := by positivity
    have h2 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (sA (n + 1) : ℝ) = ((n : ℝ) + 1) * (sA n : ℝ) + 1 := by
      simp only [sA]; push_cast; ring
    rw [h2, h3]
    have h4 : (0:ℝ) < (n : ℝ) + 1 := by positivity
    field_simp

/-- Explicit splitting fractions `c/d` for `n = 1, ..., 65`. -/
def table : List (ℕ × ℕ) :=
  [(2, 1), (5, 2), (8, 3), (19, 7), (106, 39), (299, 110), (685, 252), (1264, 465), (2721, 1001),
   (25946, 9545), (75117, 27634), (370143, 136168), (1602139, 589394), (1084483, 398959),
   (14665106, 5394991), (99402293, 36568060), (353613854, 130087267), (848456353, 312129649),
   (15710565395, 5779594018), (14862109042, 5467464369), (188116679428, 69204258903),
   (505750058469, 186055048882), (1098127402131, 403978495031), (23624177026682, 8690849042711),
   (69774403677915, 25668568633102), (669727350143944, 246378923308185),
   (3162937716712657, 1163579759684330), (2124008553358849, 781379079653017),
   (54185293223976266, 19933655390947129), (479171604802350998, 176277382199912093),
   (2497856584799630975, 918910084542495672), (5739439214861417731, 2111421691000680031),
   (169366580127359119906, 62306482850371181535), (502360301167215941987, 184808026860112864574),
   (4831278674685354629040, 1777328098986754744081),
   (10159178211323063782336, 3737352803142621672705),
   (20651350143685984386753, 7597207150294985028449),
   (691986726674000405367266, 254567690306886869294561),
   (4781953036286944884410603, 1759182210697323129976580),
   (38865005616394815543105078, 14297636547284291968993405),
   (95453198574445723828731283, 35115269349593807734275559),
   (3675629806167762524819328285, 1352188639046093337146389358),
   (3580176607593316800990597002, 1317073369696499529412113799),
   (88358976806939571338820149654, 32505451010217362542491538267),
   (264981477222244268292631717679, 97481237761302493819740339242),
   (551157654494325100219720823521, 202759569932735203392750534601),
   (22876575111522797753057490407482, 8415821667943532643424692161961),
   (113280560248625338564848010390368, 41673589199852192810337959740603),
   (1424138344736612180335810550142215, 523911218412527765230580339630912),
   (5809282781540579734807870490135707, 2137115703280030518529266567729650),
   (3887922518549903580007212080087619, 1430286763442005122380663256416207),
   (176923075590304888525531097273982386, 65086362178494210233361906483832079),
   (4026463590872963496707135904420631069, 1481253175707504779021136553307559540),
   (15575085136720939321251950325860577118, 5729753616294536485384460493778741923),
   (32899961416752178009859175564060540001, 12103219420556805047490636736113723601),
   (1628723069243563841424764717912230668626, 599173732536358623058458690012484942225),
   (8077815423384314851104105238433032263128, 2971662223840679505197312176590197263923),
   (108038746912565955501133883306505456977909, 39745233839057653178349541218544738250242),
   (491792641945357392755064503453057212390779, 180920402291085302470658814306654735114874),
   (328936610022595053671656225722124941859603, 121009016275940921794129018452199442130199),
   (17599720909297370559186027911263814589887386, 6474575492885665396206437200564314582046071),
   (366304772995018831206190023879318856969039076, 134755995187839564102393891027328611801665501),
   (1795995486546476819858906407348344530723561005, 660709815937150548797762451717062230402105164),
   (3836084509552958662170715611874327591112528193, 1411216625660768826689856121112859468857943929),
   (220592294551899409147848497882572239241089328682, 81151370046478955229602036336680757674192756889)]

def goodPair (n : ℕ) (cd : ℕ × ℕ) : Bool :=
  decide (0 < cd.2) && decide (sA n * cd.2 ≤ cd.1 * n.factorial) &&
    decide (cd.1 * (n + 1).factorial < sA (n + 1) * cd.2) &&
    decide (cd.2 * cd.2 ≤ n * n * n.factorial)

theorem table_good : ∀ n : ℕ, n < 65 → goodPair (n + 1) (table.getD n (0, 0)) = true := by
  decide +kernel

/-! ### Real arithmetic used in the case analysis -/

theorem le_sqrt_of_sq (x N F : ℝ) (hN : 0 ≤ N) (hF : 0 ≤ F) (h : x ^ 2 ≤ N ^ 2 * F) :
    x ≤ N * Real.sqrt F := by
  by_contra hc
  have hc' := not_le.mp hc
  have h0 : 0 ≤ N * Real.sqrt F := mul_nonneg hN (Real.sqrt_nonneg F)
  have h1 := mul_self_lt_mul_self h0 hc'
  have hs := Real.mul_self_sqrt hF
  nlinarith

theorem du_small (N u d : ℝ) (hN : 66 ≤ N) (hu : 0 < u)
    (h2 : d * ((N + 2) ^ 2 * u) ≤ N + 3) : 60 * (d * u) ≤ 1 := by
  have hpos : 0 < (N + 2) ^ 2 := by positivity
  have h : 60 * (d * u) * (N + 2) ^ 2 ≤ 1 * (N + 2) ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h hpos

theorem du_N (N u d : ℝ) (hN : 66 ≤ N) (hu : 0 < u)
    (h2 : d * ((N + 2) ^ 2 * u) ≤ N + 3) : (N - 5) * (d * u) ≤ 1 := by
  have hpos : 0 < (N + 2) ^ 2 := by positivity
  have h : (N - 5) * (d * u) * (N + 2) ^ 2 ≤ 1 * (N + 2) ^ 2 := by
    have : (N - 5) * (d * ((N + 2) ^ 2 * u)) ≤ (N - 5) * (N + 3) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  exact le_of_mul_le_mul_right h hpos

theorem bound_jump (N F q H : ℝ) (hN : 5 ≤ N) (hF : 0 < F) (hq : 0 < q)
    (h1 : 4 * F ≤ q ^ 2) (h2 : q ^ 2 ≤ (N - 2) ^ 2 * F) (hH : q ≤ H * ((N + 1) * F))
    (hHpos : 0 < H) : 1 / H + q ≤ N * Real.sqrt F := by
  have hr : 0 ≤ Real.sqrt F := Real.sqrt_nonneg F
  have hs : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF.le
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.sqrt F := ⟨_, rfl⟩
  rw [← hrdef] at hr hs ⊢
  have hlo : 2 * r ≤ q := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have hhi : q ≤ (N - 2) * r := by
    by_contra hc
    have hc' := not_le.mp hc
    have h0 : 0 ≤ (N - 2) * r := mul_nonneg (by linarith) hr
    have := mul_self_lt_mul_self h0 hc'
    nlinarith
  have hinv : 1 / H ≤ (N + 1) * F / q := by
    rw [div_le_div_iff₀ hHpos hq]
    linarith
  have hkey : (N + 1) * F / q + q ≤ N * r := by
    have : (N + 1) * F + q * q ≤ N * r * q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    have e : (N + 1) * F / q + q = ((N + 1) * F + q * q) / q := by
      field_simp
    rw [e, div_le_iff₀ hq]
    exact this
  linarith

theorem window_arith (N F d a γ : ℝ) (hN : 66 ≤ N) (hF : 0 < F) (ha : 0 ≤ a) (hγ : 3 / 2 ≤ γ)
    (h1 : 1 ≤ d * ((N + 2) * ((N + 1) * F))) (hA : γ * (d * a) ≤ 1) : a ≤ N ^ 2 * F := by
  have hP : 0 < (N + 2) * ((N + 1) * F) := by positivity
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (N + 2) * ((N + 1) * F) := ⟨_, rfl⟩
  rw [← hPdef] at h1 hP
  have s1 : a ≤ a * (d * P) := by nlinarith
  have s2 : γ * a ≤ P := by
    have : γ * (d * a) * P ≤ 1 * P := mul_le_mul_of_nonneg_right hA hP.le
    nlinarith
  have s3 : (3 / 2) * a ≤ P := by nlinarith
  have s4 : P ≤ (3 / 2) * (N ^ 2 * F) := by
    rw [hPdef]
    nlinarith [mul_pos hF (show (0:ℝ) < N by linarith)]
  linarith

theorem arith_I0 (N F d kk q5 q6 q7 Y6 : ℝ) (hN : 66 ≤ N) (hF : 0 < F) (hd : 0 < d)
    (h1 : 1 ≤ d * ((N + 2) * ((N + 1) * F))) (hk : 0 ≤ kk)
    (e7 : q7 = (4 * kk + 4) * q6 + q5) (hq5 : 0 ≤ q5) (hq6 : 1 ≤ q6) (hY6 : 0 < Y6)
    (hlt : Y6 * q7 < 1) (hlow : d * q6 < Y6) : q6 ^ 2 ≤ N ^ 2 * F := by
  apply window_arith N F d (q6 ^ 2) 4 hN hF (by positivity) (by norm_num) h1
  have hq7 : 4 * q6 ≤ q7 := by nlinarith
  have a1 : d * q6 * (4 * q6) ≤ d * q6 * q7 := mul_le_mul_of_nonneg_left hq7 (by positivity)
  have a2 : d * q6 * q7 ≤ Y6 * q7 := mul_le_mul_of_nonneg_right hlow.le (by linarith)
  nlinarith

theorem arith_I2 (N F d kk q5 q6 q7 q8 q9 Y8 : ℝ) (hN : 66 ≤ N) (hF : 0 < F) (hd : 0 < d)
    (h1 : 1 ≤ d * ((N + 2) * ((N + 1) * F))) (hk : 0 ≤ kk)
    (e7 : q7 = (4 * kk + 4) * q6 + q5) (e8 : q8 = q7 + q6) (e9 : q9 = q8 + q7)
    (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6) (hq8 : 1 ≤ q8) (hY8 : 0 < Y8)
    (hlt : Y8 * q9 < 1) (hlow : d * q8 < Y8) : q8 ^ 2 ≤ N ^ 2 * F := by
  apply window_arith N F d (q8 ^ 2) (9 / 5) hN hF (by positivity) (by norm_num) h1
  have hq7 : 4 * q6 ≤ q7 := by nlinarith
  have hq9 : 9 * q8 ≤ 5 * q9 := by linarith
  have a1 : d * q8 * (9 * q8) ≤ d * q8 * (5 * q9) := mul_le_mul_of_nonneg_left hq9 (by positivity)
  have a2 : d * q8 * q9 ≤ Y8 * q9 := mul_le_mul_of_nonneg_right hlow.le (by linarith)
  nlinarith

theorem arith_I4 (N F d kk q8 q9 q10 q11 q12 q13 Y10 Y11 : ℝ) (hN : 66 ≤ N) (hF : 0 < F)
    (hd : 0 < d) (h1 : 1 ≤ d * ((N + 2) * ((N + 1) * F))) (hk : 0 ≤ kk)
    (e10 : q10 = (4 * kk + 6) * q9 + q8) (e11 : q11 = q10 + q9) (e12 : q12 = q11 + q10)
    (e13 : q13 = (4 * kk + 8) * q12 + q11)
    (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9) (hq10 : 1 ≤ q10) (hY10 : 0 < Y10) (hY11 : 0 < Y11)
    (hdet : Y10 * q11 + Y11 * q10 = 1) (hgt : 4 * kk + 8 < Y11 * q13)
    (hlow : d * q10 < Y10) : q10 ^ 2 ≤ N ^ 2 * F := by
  apply window_arith N F d (q10 ^ 2) (43 / 27) hN hF (by positivity) (by norm_num) h1
  have hq9' : 2 * q9 ≤ q10 := by nlinarith
  have hq11 : 2 * q11 ≤ 3 * q10 := by linarith
  have hq12 : 2 * q12 ≤ 5 * q10 := by linarith
  have hq13 : 2 * q13 ≤ (20 * kk + 43) * q10 := by
    have : (4 * kk + 8) * (2 * q12) ≤ (4 * kk + 8) * (5 * q10) :=
      mul_le_mul_of_nonneg_left hq12 (by linarith)
    nlinarith
  -- Y11 q10 > 16/43
  have b1 : Y11 * (2 * q13) ≤ Y11 * ((20 * kk + 43) * q10) :=
    mul_le_mul_of_nonneg_left hq13 hY11.le
  have b2 : 16 * (20 * kk + 43) ≤ 43 * (8 * kk + 16) := by linarith
  have b3 : (16:ℝ) / 43 < Y11 * q10 := by
    have hpos : (0:ℝ) < 20 * kk + 43 := by linarith
    have : 16 * (20 * kk + 43) < 43 * (Y11 * q10) * (20 * kk + 43) := by nlinarith
    have : (16:ℝ) < 43 * (Y11 * q10) := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    linarith
  have b4 : Y10 * q10 ≤ Y10 * q11 := mul_le_mul_of_nonneg_left (by linarith) hY10.le
  have b5 : d * q10 * q10 ≤ Y10 * q10 := mul_le_mul_of_nonneg_right hlow.le (by linarith)
  nlinarith

theorem poly1 (N : ℝ) (hN : 66 ≤ N) : 4 * N * (N + 3) ≤ (N + 2) ^ 2 * (N + 1) := by
  have h1 : 0 ≤ N := by linarith
  have h2 : 0 ≤ N * N * (N - 66) := mul_nonneg (mul_nonneg h1 h1) (by linarith)
  have h3 : 0 ≤ N * (N - 66) := mul_nonneg h1 (by linarith)
  nlinarith

theorem poly2 (N : ℝ) (hN : 66 ≤ N) : (25 / 4) * (N + 1) ≤ (N - 2) ^ 2 := by
  have h3 : 0 ≤ N * (N - 66) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem poly3 (N : ℝ) : (N - 5) * (N + 1) ≤ (N - 2) ^ 2 := by
  nlinarith

theorem setup_real (N F D d : ℝ) (hN : 66 ≤ N) (hF : 0 < F) (hd : 0 < d)
    (h2 : d * ((N + 2) ^ 2 * ((N + 1) * F)) ≤ N + 3)
    (h3 : D * ((N + 1) * F) = d * ((N + 1) * F) + 1) :
    d < D ∧ (D - d) * ((N + 1) * F) = 1 ∧ 1 ≤ D * ((N + 1) * F) ∧
      60 * (d * ((N + 1) * F)) ≤ 1 ∧ (N - 5) * (d * ((N + 1) * F)) ≤ 1 := by
  have hu0 : 0 < (N + 1) * F := by positivity
  have hDd : (D - d) * ((N + 1) * F) = 1 := by linarith
  have hdD : d < D := by
    by_contra hc
    have hc' := not_lt.mp hc
    have : (D - d) * ((N + 1) * F) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
    linarith
  have hdu0 : 0 < d * ((N + 1) * F) := mul_pos hd hu0
  exact ⟨hdD, hDd, by linarith, du_small N _ d hN hu0 h2, du_N N _ d hN hu0 h2⟩

set_option maxHeartbeats 1000000 in
theorem arith_IIA (N F D d kk q2 q3 q4 q5 q6 q7 q8 Y4 Y6 : ℝ)
    (hN : 66 ≤ N) (hF : 0 < F) (hd : 0 < d)
    (h2 : d * ((N + 2) ^ 2 * ((N + 1) * F)) ≤ N + 3)
    (h3 : D * ((N + 1) * F) = d * ((N + 1) * F) + 1)
    (hk : 0 ≤ kk) (hrel : 4 * kk + 6 ≤ N)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (e4 : q4 = (4 * kk + 2) * q3 + q2) (e5 : q5 = q4 + q3) (e6 : q6 = q5 + q4)
    (e7 : q7 = (4 * kk + 4) * q6 + q5) (e8 : q8 = q7 + q6)
    (hq4 : 1 ≤ q4) (hY4 : 0 < Y4) (hY6 : 0 < Y6)
    (hY4lt : Y4 * q5 < 1) (hY6gt : 1 < Y6 * q8)
    (hu : D * q4 < Y4) (hw : Y6 ≤ d * q6) :
    (D * q6 - Y6) * (d * q6 - Y6) ≤ D - d ∧ 1 / (D * q6 - Y6) + q6 ≤ N * Real.sqrt F := by
  obtain ⟨hdD, hDd, hDu, hdu, -⟩ := setup_real N F D d hN hF hd h2 h3
  have hu0 : 0 < (N + 1) * F := by positivity
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = (N + 1) * F := ⟨_, rfl⟩
  rw [← hudef] at h2 hDd hDu hdu hu0
  clear h3
  have hD : 0 < D := by linarith
  have hq5 : q4 ≤ q5 := by linarith
  have hq34 : 2 * q3 ≤ q4 := by linarith [mul_nonneg hk hq3]
  have hq6a : 2 * q6 ≤ 5 * q4 := by linarith
  have hq6b : 2 * q4 ≤ q6 := by linarith
  have hq6pos : 0 < q6 := by linarith
  have hq56 : q5 ≤ q6 := by linarith
  have f1 : D * q4 ^ 2 < 1 := by
    have a1 : D * q4 * q4 < Y4 * q4 := mul_lt_mul_of_pos_right hu (by linarith)
    have a2 : Y4 * q4 ≤ Y4 * q5 := mul_le_mul_of_nonneg_left hq5 hY4.le
    linarith
  have f2 : q6 ^ 2 ≤ (25 / 4) * q4 ^ 2 := by
    have := mul_le_mul hq6a hq6a (by linarith) (by linarith)
    linarith
  have f3 : D * q6 ^ 2 < 25 / 4 := by
    have := mul_le_mul_of_nonneg_left f2 hD.le
    linarith
  have hK : 0 ≤ d * q6 - Y6 := by linarith
  have hHlow : (D - d) * q6 ≤ D * q6 - Y6 := by linarith
  have hHpos : 0 < D * q6 - Y6 := by
    have : 0 < (D - d) * q6 := mul_pos (by linarith) hq6pos
    linarith
  constructor
  · have a1 : (D * q6 - Y6) * (d * q6 - Y6) ≤ (D * q6) * (d * q6) :=
      mul_le_mul (by linarith) (by linarith) hK (by positivity)
    have a3 : d * (D * q6 ^ 2) ≤ d * (25 / 4) := mul_le_mul_of_nonneg_left f3.le hd.le
    have a4 : d * (25 / 4) ≤ D - d := by
      have e1 : d * (25 / 4) * u ≤ (D - d) * u := by rw [hDd]; linarith
      exact le_of_mul_le_mul_right e1 hu0
    linarith
  · apply bound_jump N F q6 (D * q6 - Y6) (by linarith) hF hq6pos
    · -- 4 F ≤ q6 ^ 2
      have c1 : q8 ≤ N * q6 := by
        have := mul_nonneg (sub_nonneg.mpr hrel) hq6pos.le
        linarith
      have c2 : 1 < Y6 * (N * q6) := lt_of_lt_of_le hY6gt (mul_le_mul_of_nonneg_left c1 hY6.le)
      have c3 : Y6 * (N * q6) ≤ d * q6 * (N * q6) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      have c4 : 1 < d * N * q6 ^ 2 := by linarith
      have c5 : 4 * F * (d * N) ≤ 1 := by
        have hpos : 0 < (N + 2) ^ 2 * (N + 1) := by positivity
        have e1 : 4 * F * (d * N) * ((N + 2) ^ 2 * (N + 1)) ≤ 1 * ((N + 2) ^ 2 * (N + 1)) := by
          have e : 4 * F * (d * N) * ((N + 2) ^ 2 * (N + 1)) = 4 * N * (d * ((N + 2) ^ 2 * u)) := by
            rw [hudef]; ring
          rw [e]
          have e2 : 4 * N * (d * ((N + 2) ^ 2 * u)) ≤ 4 * N * (N + 3) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          have e3 := poly1 N hN
          linarith
        exact le_of_mul_le_mul_right e1 hpos
      have c6 : 4 * F * 1 < 4 * F * (d * N * q6 ^ 2) :=
        mul_lt_mul_of_pos_left c4 (by positivity)
      have c8 : (4 * F * (d * N)) * q6 ^ 2 ≤ 1 * q6 ^ 2 :=
        mul_le_mul_of_nonneg_right c5 (by positivity)
      linarith
    · -- q6 ^ 2 ≤ (N - 2) ^ 2 * F
      have c1 : q6 ^ 2 * 1 ≤ q6 ^ 2 * (D * u) := mul_le_mul_of_nonneg_left hDu (sq_nonneg q6)
      have c3 : (D * q6 ^ 2) * u ≤ (25 / 4) * u := mul_le_mul_of_nonneg_right f3.le hu0.le
      have c4 : (25 / 4) * u ≤ (N - 2) ^ 2 * F := by
        rw [hudef]
        have := mul_le_mul_of_nonneg_right (poly2 N hN) hF.le
        linarith
      linarith
    · rw [← hudef]
      have c1 := mul_le_mul_of_nonneg_right hHlow hu0.le
      have c2 : (D - d) * q6 * u = q6 * ((D - d) * u) := by ring
      rw [c2, hDd, mul_one] at c1
      exact c1
    · exact hHpos

set_option maxHeartbeats 1000000 in
theorem arith_IIB (N F D d kk q4 q5 q6 q7 q8 q9 q10 Y6 Y8 : ℝ)
    (hN : 66 ≤ N) (hF : 0 < F) (hd : 0 < d)
    (h2 : d * ((N + 2) ^ 2 * ((N + 1) * F)) ≤ N + 3)
    (h3 : D * ((N + 1) * F) = d * ((N + 1) * F) + 1)
    (hk : 0 ≤ kk) (hrel : 4 * kk + 14 ≤ N)
    (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (e6 : q6 = q5 + q4) (e7 : q7 = (4 * kk + 4) * q6 + q5) (e8 : q8 = q7 + q6)
    (e9 : q9 = q8 + q7) (e10 : q10 = (4 * kk + 6) * q9 + q8)
    (hq6 : 1 ≤ q6) (hY6 : 0 < Y6) (hY8 : 0 < Y8)
    (hY6lt : Y6 * q7 < 1) (hY8gt : 4 * kk + 6 < Y8 * q10)
    (hu : D * q6 < Y6) (hw : Y8 ≤ d * q8) :
    (D * q8 - Y8) * (d * q8 - Y8) ≤ D - d ∧ 1 / (D * q8 - Y8) + q8 ≤ N * Real.sqrt F := by
  obtain ⟨hdD, hDd, hDu, hdu, hduN⟩ := setup_real N F D d hN hF hd h2 h3
  have hu0 : 0 < (N + 1) * F := by positivity
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = (N + 1) * F := ⟨_, rfl⟩
  rw [← hudef] at h2 hDd hDu hdu hduN hu0
  clear h3
  have hD : 0 < D := by linarith
  have hq6pos : 0 < q6 := by linarith
  have hkq6 : 0 ≤ kk * q6 := mul_nonneg hk hq6pos.le
  have hq56 : q5 ≤ q6 := by linarith
  have hq7a : (4 * kk + 4) * q6 ≤ q7 := by linarith
  have hq8a : q8 ≤ (4 * kk + 6) * q6 := by linarith
  have hq7pos : 4 * q6 ≤ q7 := by linarith
  have hq8pos : 0 < q8 := by linarith
  have hq8ge : q7 ≤ q8 := by linarith
  have hkpos : (0:ℝ) < 4 * kk + 4 := by linarith
  have f1 : D * q6 ^ 2 * (4 * kk + 4) < 1 := by
    have a1 : D * q6 * ((4 * kk + 4) * q6) < Y6 * ((4 * kk + 4) * q6) :=
      mul_lt_mul_of_pos_right hu (by positivity)
    have a2 : Y6 * ((4 * kk + 4) * q6) ≤ Y6 * q7 := mul_le_mul_of_nonneg_left hq7a hY6.le
    linarith
  have f2 : q8 * q8 ≤ ((4 * kk + 6) * q6) * ((4 * kk + 6) * q6) :=
    mul_le_mul hq8a hq8a hq8pos.le (by positivity)
  have f3 : D * q8 ^ 2 < 4 * kk + 9 := by
    have a1 : D * (q8 * q8) ≤ D * (((4 * kk + 6) * q6) * ((4 * kk + 6) * q6)) :=
      mul_le_mul_of_nonneg_left f2 hD.le
    have a2 : (4 * kk + 6) ^ 2 * (D * q6 ^ 2 * (4 * kk + 4)) < (4 * kk + 6) ^ 2 * 1 :=
      mul_lt_mul_of_pos_left f1 (by positivity)
    have a3 : (4 * kk + 6) ^ 2 ≤ (4 * kk + 9) * (4 * kk + 4) := by
      have := mul_nonneg hk hk
      linarith
    have a4 : D * q8 ^ 2 * (4 * kk + 4) < (4 * kk + 9) * (4 * kk + 4) := by
      have := mul_le_mul_of_nonneg_right a1 hkpos.le
      linarith
    exact lt_of_mul_lt_mul_right a4 hkpos.le
  have g : (6:ℝ) / 13 < Y8 * q8 := by
    have hq9 : q9 ≤ 2 * q8 := by linarith
    have hq10 : q10 ≤ (8 * kk + 13) * q8 := by
      have := mul_le_mul_of_nonneg_left hq9 (show (0:ℝ) ≤ 4 * kk + 6 by linarith)
      linarith
    have a1 : Y8 * q10 ≤ Y8 * ((8 * kk + 13) * q8) := mul_le_mul_of_nonneg_left hq10 hY8.le
    have hpos : (0:ℝ) < 8 * kk + 13 := by linarith
    have a3 : (6:ℝ) < 13 * (Y8 * q8) := by
      by_contra hc
      have hc' := not_lt.mp hc
      have := mul_le_mul_of_nonneg_right hc' hpos.le
      linarith
    linarith
  have hK : 0 ≤ d * q8 - Y8 := by linarith
  have hHlow : (D - d) * q8 ≤ D * q8 - Y8 := by linarith
  have hHpos : 0 < D * q8 - Y8 := by
    have : 0 < (D - d) * q8 := mul_pos (by linarith) hq8pos
    linarith
  constructor
  · have a1 : (D * q8 - Y8) * (d * q8 - Y8) ≤ (D * q8) * (d * q8) :=
      mul_le_mul (by linarith) (by linarith) hK (by positivity)
    have a3 : d * (D * q8 ^ 2) ≤ d * (N - 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have a4 : d * (N - 5) ≤ D - d := by
      have e1 : d * (N - 5) * u ≤ (D - d) * u := by rw [hDd]; linarith
      exact le_of_mul_le_mul_right e1 hu0
    linarith
  · apply bound_jump N F q8 (D * q8 - Y8) (by linarith) hF hq8pos
    · -- 4 F ≤ q8 ^ 2
      have c1 : Y8 * q8 ≤ d * q8 * q8 := mul_le_mul_of_nonneg_right hw hq8pos.le
      have c2 : (6:ℝ) / 13 < d * q8 ^ 2 := by linarith
      have c3 : F ≤ u := by
        rw [hudef]
        have := mul_nonneg (show (0:ℝ) ≤ N by linarith) hF.le
        linarith
      have c4 : 60 * (d * F) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left c3 hd.le
        linarith
      have c5 : 4 * F * (6 / 13) < 4 * F * (d * q8 ^ 2) :=
        mul_lt_mul_of_pos_left c2 (by positivity)
      have c7 : ((26 / 3) * (d * F)) * q8 ^ 2 ≤ 1 * q8 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    · -- q8 ^ 2 ≤ (N - 2) ^ 2 * F
      have c1 : q8 ^ 2 * 1 ≤ q8 ^ 2 * (D * u) := mul_le_mul_of_nonneg_left hDu (sq_nonneg q8)
      have c3 : (D * q8 ^ 2) * u ≤ (N - 5) * u :=
        mul_le_mul_of_nonneg_right (by linarith) hu0.le
      have c4 : (N - 5) * u ≤ (N - 2) ^ 2 * F := by
        rw [hudef]
        have := mul_le_mul_of_nonneg_right (poly3 N) hF.le
        linarith
      linarith
    · rw [← hudef]
      have c1 := mul_le_mul_of_nonneg_right hHlow hu0.le
      have c2 : (D - d) * q8 * u = q8 * ((D - d) * u) := by ring
      rw [c2, hDd, mul_one] at c1
      exact c1
    · exact hHpos

set_option maxHeartbeats 1000000 in
theorem arith_IIL (N F D d kk q7 q8 q9 q10 q11 q12 Y8 Y9 Y10 : ℝ)
    (hN : 66 ≤ N) (hF : 0 < F) (hd : 0 < d)
    (h2 : d * ((N + 2) ^ 2 * ((N + 1) * F)) ≤ N + 3)
    (h3 : D * ((N + 1) * F) = d * ((N + 1) * F) + 1)
    (hk : 0 ≤ kk) (hrel : 2 * kk + 9 ≤ N)
    (hq7 : 0 ≤ q7) (hq78 : q7 ≤ q8) (e9 : q9 = q8 + q7)
    (e10 : q10 = (4 * kk + 6) * q9 + q8) (e11 : q11 = q10 + q9) (e12 : q12 = q11 + q10)
    (hq8 : 1 ≤ q8) (hY8 : 0 < Y8) (hY9 : 0 < Y9) (hY10 : 0 < Y10)
    (hdet : Y8 * q9 + Y9 * q8 = 1)
    (hY9lt : Y9 * q10 < 1) (hY9gt : 1 < Y9 * q11) (hY10gt : 1 < Y10 * q12)
    (hu : D * q8 < Y8) (hw : Y10 ≤ d * q10) :
    (D * q9 + Y9) * (d * q9 + Y9) ≤ D - d ∧ 1 / (D * q9 + Y9) + q9 ≤ N * Real.sqrt F := by
  obtain ⟨hdD, hDd, hDu, hdu, -⟩ := setup_real N F D d hN hF hd h2 h3
  have hu0 : 0 < (N + 1) * F := by positivity
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = (N + 1) * F := ⟨_, rfl⟩
  rw [← hudef] at h2 hDd hDu hdu hu0
  clear h3
  have hD : 0 < D := by linarith
  have hq9a : q9 ≤ 2 * q8 := by linarith
  have hq9b : q8 ≤ q9 := by linarith
  have hq9pos : 0 < q9 := by linarith
  have hkq9 : 0 ≤ kk * q9 := mul_nonneg hk hq9pos.le
  have hq10a : (4 * kk + 6) * q9 ≤ q10 := by linarith
  have hq10b : q10 ≤ (4 * kk + 7) * q9 := by linarith
  have hq11b : q11 ≤ (4 * kk + 8) * q9 := by linarith
  have hq12b : q12 ≤ (8 * kk + 15) * q9 := by linarith
  have hq10pos : 0 < q10 := by linarith
  have hq12pos : 0 < q12 := by linarith
  have hzpos : 0 < Y9 * q9 := mul_pos hY9 hq9pos
  have hz1 : (4 * kk + 6) * (Y9 * q9) < 1 := by
    have := mul_le_mul_of_nonneg_left hq10a hY9.le
    linarith
  have hz2 : 1 < (4 * kk + 8) * (Y9 * q9) := by
    have := mul_le_mul_of_nonneg_left hq11b hY9.le
    linarith
  have f1 : D * q8 * q9 < 1 := by
    have a1 : D * q8 * q9 < Y8 * q9 := mul_lt_mul_of_pos_right hu hq9pos
    have a2 : 0 < Y9 * q8 := mul_pos hY9 (by linarith)
    linarith
  have f2 : D * q9 ^ 2 < 2 := by
    have := mul_le_mul_of_nonneg_left hq9a (show 0 ≤ D * q9 by positivity)
    linarith
  have b : 1 < d * ((4 * kk + 7) * (8 * kk + 15)) * q9 ^ 2 := by
    have a1 : Y10 * q12 ≤ d * q10 * q12 := mul_le_mul_of_nonneg_right hw hq12pos.le
    have a2 : q10 * q12 ≤ ((4 * kk + 7) * q9) * ((8 * kk + 15) * q9) :=
      mul_le_mul hq10b hq12b hq12pos.le (by positivity)
    have a3 : d * (q10 * q12) ≤ d * (((4 * kk + 7) * q9) * ((8 * kk + 15) * q9)) :=
      mul_le_mul_of_nonneg_left a2 hd.le
    linarith
  have t3 : Y9 ^ 2 < 3 * d := by
    have hpos : (0:ℝ) < (4 * kk + 6) ^ 2 := by positivity
    have a1 : ((4 * kk + 6) * (Y9 * q9)) * ((4 * kk + 6) * (Y9 * q9)) < 1 * 1 :=
      mul_lt_mul'' hz1 hz1 (by positivity) (by positivity)
    have a2 : Y9 ^ 2 * (4 * kk + 6) ^ 2 * 1
        < Y9 ^ 2 * (4 * kk + 6) ^ 2 * (d * ((4 * kk + 7) * (8 * kk + 15)) * q9 ^ 2) :=
      mul_lt_mul_of_pos_left b (by positivity)
    have a4 : (d * ((4 * kk + 7) * (8 * kk + 15)))
          * (((4 * kk + 6) * (Y9 * q9)) * ((4 * kk + 6) * (Y9 * q9)))
        < (d * ((4 * kk + 7) * (8 * kk + 15))) * (1 * 1) :=
      mul_lt_mul_of_pos_left a1 (by positivity)
    have a5 : (4 * kk + 7) * (8 * kk + 15) ≤ 3 * (4 * kk + 6) ^ 2 := by
      have := mul_nonneg hk hk
      linarith
    have a6 : d * ((4 * kk + 7) * (8 * kk + 15)) ≤ d * (3 * (4 * kk + 6) ^ 2) :=
      mul_le_mul_of_nonneg_left a5 hd.le
    have a7 : Y9 ^ 2 * (4 * kk + 6) ^ 2 < 3 * d * (4 * kk + 6) ^ 2 := by linarith
    exact lt_of_mul_lt_mul_right a7 hpos.le
  constructor
  · have t1 : d * (D * q9 ^ 2) ≤ d * 2 := mul_le_mul_of_nonneg_left f2.le hd.le
    have t2 : (D + d) * (Y9 * q9) ≤ (D + d) * (1 / 6) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have := mul_nonneg hk hzpos.le
      linarith
    have a4 : d * 2 + (D + d) * (1 / 6) + 3 * d ≤ D - d := by
      have e1 : (d * 2 + (D + d) * (1 / 6) + 3 * d) * u ≤ (D - d) * u := by
        have e2 : (d * 2 + (D + d) * (1 / 6) + 3 * d) * u
            = (16 / 3) * (d * u) + (1 / 6) * ((D - d) * u) := by ring
        rw [e2, hDd]
        linarith
      exact le_of_mul_le_mul_right e1 hu0
    linarith
  · have hHpos : 0 < D * q9 + Y9 := by positivity
    have hw0 : 0 < 1 / (D * q9 + Y9) := by positivity
    obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = 1 / (D * q9 + Y9) := ⟨_, rfl⟩
    rw [← hwdef] at hw0 ⊢
    have hwH : w * (D * q9 + Y9) = 1 := by
      rw [hwdef]
      field_simp
    apply le_sqrt_of_sq _ N F (by linarith) hF.le
    have c1 : D < (kk + 2) * (D * q9 + Y9) ^ 2 := by
      have s1 : 4 * (D * q9) * Y9 ≤ (D * q9 + Y9) ^ 2 := by
        have := sq_nonneg (D * q9 - Y9)
        linarith
      have s2 : D * 1 < D * ((4 * kk + 8) * (Y9 * q9)) := mul_lt_mul_of_pos_left hz2 hD
      have s3 : (kk + 2) * (4 * (D * q9) * Y9) ≤ (kk + 2) * (D * q9 + Y9) ^ 2 :=
        mul_le_mul_of_nonneg_left s1 (by linarith)
      linarith
    have c2 : w ^ 2 < (kk + 2) * u := by
      have s1 : D * u < (kk + 2) * (D * q9 + Y9) ^ 2 * u := mul_lt_mul_of_pos_right c1 hu0
      have s2 : w ^ 2 * 1 < w ^ 2 * ((kk + 2) * (D * q9 + Y9) ^ 2 * u) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have s3 : w ^ 2 * ((kk + 2) * (D * q9 + Y9) ^ 2 * u)
          = (kk + 2) * u * (w * (D * q9 + Y9)) ^ 2 := by ring
      rw [s3, hwH] at s2
      linarith
    have c3 : q9 ^ 2 < 2 * u := by
      have s1 : q9 ^ 2 * 1 ≤ q9 ^ 2 * (D * u) := mul_le_mul_of_nonneg_left hDu (sq_nonneg q9)
      have s3 : (D * q9 ^ 2) * u < 2 * u := mul_lt_mul_of_pos_right f2 hu0
      linarith
    have c4 : (w + q9) ^ 2 ≤ 2 * w ^ 2 + 2 * q9 ^ 2 := by
      have := sq_nonneg (w - q9)
      linarith
    have c5 : (2 * kk + 8) * u ≤ N ^ 2 * F := by
      rw [hudef]
      have e1 : (2 * kk + 8) * ((N + 1) * F) ≤ (N - 1) * ((N + 1) * F) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e2 : (N - 1) * ((N + 1) * F) ≤ N ^ 2 * F := by
        have h0 : (N - 1) * (N + 1) ≤ N ^ 2 := by linarith [sq_nonneg N]
        have := mul_le_mul_of_nonneg_right h0 hF.le
        linarith
      linarith
    linarith

/-! ### The case analysis -/

/-- Standing assumptions on `D = e - s(n)` and `d = e - s(n+1)`. -/
def Setup (n : ℕ) (D d : ℝ) : Prop :=
  66 ≤ n ∧ 0 < d ∧
    1 ≤ d * (((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ))) ∧
    d * (((n : ℝ) + 2) ^ 2 * (((n : ℝ) + 1) * (n.factorial : ℝ))) ≤ (n : ℝ) + 3 ∧
    D * (((n : ℝ) + 1) * (n.factorial : ℝ)) = d * (((n : ℝ) + 1) * (n.factorial : ℝ)) + 1

/-- There is a fraction `c/dd < e` with error in `(d, D]` and small denominator. -/
def Good (n : ℕ) (D d : ℝ) : Prop :=
  ∃ c dd : ℕ, 0 < dd ∧ d * (dd : ℝ) < exp 1 * (dd : ℝ) - (c : ℝ) ∧
    exp 1 * (dd : ℝ) - (c : ℝ) ≤ D * (dd : ℝ) ∧
    (dd : ℝ) ≤ (n : ℝ) * Real.sqrt (n.factorial : ℝ)

theorem window_finish (n : ℕ) (D d : ℝ) (i : ℕ) (hi : Even i) (h2 : 2 ≤ i)
    (hlow : d * (cfq i : ℝ) < Y i) (hup : Y i ≤ D * (cfq i : ℝ))
    (hb : (cfq i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n.factorial : ℝ)) : Good n D d := by
  have e : exp 1 * (cfq i : ℝ) - (cfp i : ℝ) = Y i := by
    rw [mul_comm]
    exact X_even i hi
  refine ⟨cfp i, cfq i, cfq_pos i h2, ?_, ?_, ?_⟩
  · rw [e]; exact hlow
  · rw [e]; exact hup
  · exact le_sqrt_of_sq _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb

theorem gap_finish (n : ℕ) (D d : ℝ) (iu iw : ℕ) (Xu Xw : ℝ)
    (hXu : (cfq iu : ℝ) * exp 1 - (cfp iu : ℝ) = Xu)
    (hXw : (cfq iw : ℝ) * exp 1 - (cfp iw : ℝ) = Xw)
    (hQ' : 0 < cfq iw)
    (hdet : Xu * (cfq iw : ℝ) - Xw * (cfq iu : ℝ) = 1) (hdD : d < D)
    (hu : D * (cfq iu : ℝ) < Xu) (hw : Xw ≤ d * (cfq iw : ℝ))
    (hHK : (D * (cfq iw : ℝ) - Xw) * (d * (cfq iw : ℝ) - Xw) ≤ D - d)
    (hB : 1 / (D * (cfq iw : ℝ) - Xw) + (cfq iw : ℝ)
      ≤ (n : ℝ) * Real.sqrt (n.factorial : ℝ)) :
    Good n D d := by
  obtain ⟨t, ht1, h1, h2, h3⟩ :=
    farey_left (cfq iu) (cfq iw) hQ' Xu Xw D d hdet hdD hu hw hHK
  have hc : ((cfq iu + t * cfq iw : ℕ) : ℝ) = (cfq iu : ℝ) + (t : ℝ) * (cfq iw : ℝ) := by
    push_cast
    ring
  have e : exp 1 * ((cfq iu + t * cfq iw : ℕ) : ℝ) - ((cfp iu + t * cfp iw : ℕ) : ℝ)
      = Xu + (t : ℝ) * Xw := by
    rw [← hXu, ← hXw]
    push_cast
    ring
  refine ⟨cfp iu + t * cfp iw, cfq iu + t * cfq iw, ?_, ?_, ?_, ?_⟩
  · have : 0 < t * cfq iw := Nat.mul_pos ht1 hQ'
    omega
  · rw [e, hc]; exact h1
  · rw [e, hc]; exact h2
  · rw [hc]; linarith

theorem rel_of_lt (k n x : ℕ) (hn : 66 ≤ n) (hx : 4 * k * cfq (6 * k) ^ 2 ≤ x)
    (hlt : x < (n + 1).factorial) : 4 * k + 10 ≤ n := by
  by_cases hk : 15 ≤ k
  · have g := growth k hk
    have h1 : (4 * k + 10).factorial < (n + 1).factorial :=
      lt_of_le_of_lt (le_trans g hx) hlt
    by_contra hc
    have h2 : n + 1 ≤ 4 * k + 10 := by omega
    exact absurd (Nat.factorial_le h2) (not_le.mpr h1)
  · omega

theorem lt_factorial_of (n x : ℕ) (D : ℝ)
    (hDu : 1 ≤ D * (((n : ℝ) + 1) * (n.factorial : ℝ))) (hx : D * (x : ℝ) < 1) :
    x < (n + 1).factorial := by
  have hu0 : (0:ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) := by positivity
  have hf : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h1 : (x : ℝ) * 1 ≤ (x : ℝ) * (D * (((n : ℝ) + 1) * (n.factorial : ℝ))) :=
    mul_le_mul_of_nonneg_left hDu (Nat.cast_nonneg _)
  have h2 : D * (x : ℝ) * (((n : ℝ) + 1) * (n.factorial : ℝ))
      < 1 * (((n : ℝ) + 1) * (n.factorial : ℝ)) := mul_lt_mul_of_pos_right hx hu0
  have h3 : (x : ℝ) < (((n + 1).factorial : ℕ) : ℝ) := by
    rw [hf]
    linarith
  exact_mod_cast h3

theorem case_I0 (n : ℕ) (D d : ℝ) (hS : Setup n D d) (k : ℕ)
    (hlow : d * (cfq (6 * k + 6) : ℝ) < Y (6 * k + 6))
    (hup : Y (6 * k + 6) ≤ D * (cfq (6 * k + 6) : ℝ)) : Good n D d := by
  obtain ⟨hn, hd, h1, -, -⟩ := hS
  have hN : (66:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  apply window_finish n D d (6 * k + 6) ⟨3 * k + 3, by ring⟩ (by omega) hlow hup
  have e7 : (cfq (6 * k + 7) : ℝ)
      = (4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ) + (cfq (6 * k + 5) : ℝ) := by
    rw [q7 k]; push_cast; ring
  have hlt : Y (6 * k + 6) * (cfq (6 * k + 7) : ℝ) < 1 := Y_lt (6 * k + 6) (by omega)
  have hq6 : (1:ℝ) ≤ (cfq (6 * k + 6) : ℝ) := by exact_mod_cast cfq_pos (6 * k + 6) (by omega)
  exact arith_I0 (n : ℝ) (n.factorial : ℝ) d (k : ℝ) _ _ _ _ hN hF hd h1 (Nat.cast_nonneg _) e7
    (Nat.cast_nonneg _) hq6 (Y_pos _) hlt hlow

theorem case_I2 (n : ℕ) (D d : ℝ) (hS : Setup n D d) (k : ℕ)
    (hlow : d * (cfq (6 * k + 8) : ℝ) < Y (6 * k + 8))
    (hup : Y (6 * k + 8) ≤ D * (cfq (6 * k + 8) : ℝ)) : Good n D d := by
  obtain ⟨hn, hd, h1, -, -⟩ := hS
  have hN : (66:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  apply window_finish n D d (6 * k + 8) ⟨3 * k + 4, by ring⟩ (by omega) hlow hup
  have e7 : (cfq (6 * k + 7) : ℝ)
      = (4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ) + (cfq (6 * k + 5) : ℝ) := by
    rw [q7 k]; push_cast; ring
  have e8 : (cfq (6 * k + 8) : ℝ) = (cfq (6 * k + 7) : ℝ) + (cfq (6 * k + 6) : ℝ) := by
    rw [q8 k]; push_cast; ring
  have e9 : (cfq (6 * k + 9) : ℝ) = (cfq (6 * k + 8) : ℝ) + (cfq (6 * k + 7) : ℝ) := by
    rw [q9 k]; push_cast; ring
  have hlt : Y (6 * k + 8) * (cfq (6 * k + 9) : ℝ) < 1 := Y_lt (6 * k + 8) (by omega)
  have hq8 : (1:ℝ) ≤ (cfq (6 * k + 8) : ℝ) := by exact_mod_cast cfq_pos (6 * k + 8) (by omega)
  exact arith_I2 (n : ℝ) (n.factorial : ℝ) d (k : ℝ) _ _ _ _ _ _ hN hF hd h1 (Nat.cast_nonneg _)
    e7 e8 e9 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq8 (Y_pos _) hlt hlow

theorem case_I4 (n : ℕ) (D d : ℝ) (hS : Setup n D d) (k : ℕ)
    (hlow : d * (cfq (6 * k + 10) : ℝ) < Y (6 * k + 10))
    (hup : Y (6 * k + 10) ≤ D * (cfq (6 * k + 10) : ℝ)) : Good n D d := by
  obtain ⟨hn, hd, h1, -, -⟩ := hS
  have hN : (66:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  apply window_finish n D d (6 * k + 10) ⟨3 * k + 5, by ring⟩ (by omega) hlow hup
  have e10 : (cfq (6 * k + 10) : ℝ)
      = (4 * (k : ℝ) + 6) * (cfq (6 * k + 9) : ℝ) + (cfq (6 * k + 8) : ℝ) := by
    rw [q10 k]; push_cast; ring
  have e11 : (cfq (6 * k + 11) : ℝ) = (cfq (6 * k + 10) : ℝ) + (cfq (6 * k + 9) : ℝ) := by
    rw [q11 k]; push_cast; ring
  have e12 : (cfq (6 * k + 12) : ℝ) = (cfq (6 * k + 11) : ℝ) + (cfq (6 * k + 10) : ℝ) := by
    rw [q12 k]; push_cast; ring
  have e13 : (cfq (6 * k + 13) : ℝ)
      = (4 * (k : ℝ) + 8) * (cfq (6 * k + 12) : ℝ) + (cfq (6 * k + 11) : ℝ) := by
    rw [q13 k]; push_cast; ring
  have hdet : Y (6 * k + 10) * (cfq (6 * k + 11) : ℝ)
      + Y (6 * k + 11) * (cfq (6 * k + 10) : ℝ) = 1 := Yq (6 * k + 10)
  have hc : cfa (6 * k + 13) = 4 * k + 8 := by unfold cfa; split_ifs <;> omega
  have hgt0 : ((cfa (6 * k + 13) : ℕ) : ℝ) < Y (6 * k + 11) * (cfq (6 * k + 13) : ℝ) :=
    Y_gt (6 * k + 11) (by omega)
  have hgt : 4 * (k : ℝ) + 8 < Y (6 * k + 11) * (cfq (6 * k + 13) : ℝ) := by
    rw [hc] at hgt0
    push_cast at hgt0
    exact hgt0
  have hq10 : (1:ℝ) ≤ (cfq (6 * k + 10) : ℝ) := by
    exact_mod_cast cfq_pos (6 * k + 10) (by omega)
  exact arith_I4 (n : ℝ) (n.factorial : ℝ) d (k : ℝ) _ _ _ _ _ _ _ _ hN hF hd h1
    (Nat.cast_nonneg _) e10 e11 e12 e13 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq10
    (Y_pos _) (Y_pos _) hdet hgt hlow

theorem case_IIA (n : ℕ) (D d : ℝ) (hS : Setup n D d) (k : ℕ)
    (hu : D * (cfq (6 * k + 4) : ℝ) < Y (6 * k + 4))
    (hw : Y (6 * k + 6) ≤ d * (cfq (6 * k + 6) : ℝ)) : Good n D d := by
  obtain ⟨hn, hd, -, h2, h3⟩ := hS
  have hN : (66:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  obtain ⟨hdD, -, hDu, -, -⟩ := setup_real (n : ℝ) (n.factorial : ℝ) D d hN hF hd h2 h3
  have hD : 0 < D := by linarith
  have e4 : (cfq (6 * k + 4) : ℝ)
      = (4 * (k : ℝ) + 2) * (cfq (6 * k + 3) : ℝ) + (cfq (6 * k + 2) : ℝ) := by
    rw [q4 k]; push_cast; ring
  have e5 : (cfq (6 * k + 5) : ℝ) = (cfq (6 * k + 4) : ℝ) + (cfq (6 * k + 3) : ℝ) := by
    rw [q5 k]; push_cast; ring
  have e6 : (cfq (6 * k + 6) : ℝ) = (cfq (6 * k + 5) : ℝ) + (cfq (6 * k + 4) : ℝ) := by
    rw [q6 k]; push_cast; ring
  have e7 : (cfq (6 * k + 7) : ℝ)
      = (4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ) + (cfq (6 * k + 5) : ℝ) := by
    rw [q7 k]; push_cast; ring
  have e8 : (cfq (6 * k + 8) : ℝ) = (cfq (6 * k + 7) : ℝ) + (cfq (6 * k + 6) : ℝ) := by
    rw [q8 k]; push_cast; ring
  have hq3 : (0:ℝ) ≤ (cfq (6 * k + 3) : ℝ) := Nat.cast_nonneg _
  have hq4 : (1:ℝ) ≤ (cfq (6 * k + 4) : ℝ) := by exact_mod_cast cfq_pos (6 * k + 4) (by omega)
  have hY4 := Y_pos (6 * k + 4)
  have hY4lt : Y (6 * k + 4) * (cfq (6 * k + 5) : ℝ) < 1 := Y_lt (6 * k + 4) (by omega)
  have hc8 : cfa (6 * k + 8) = 1 := by unfold cfa; split_ifs <;> omega
  have hgt0 : ((cfa (6 * k + 8) : ℕ) : ℝ) < Y (6 * k + 6) * (cfq (6 * k + 8) : ℝ) :=
    Y_gt (6 * k + 6) (by omega)
  have hY6gt : 1 < Y (6 * k + 6) * (cfq (6 * k + 8) : ℝ) := by
    rw [hc8] at hgt0
    push_cast at hgt0
    exact hgt0
  -- the relation between k and n
  have hDq : D * ((cfq (6 * k + 4) ^ 2 : ℕ) : ℝ) < 1 := by
    push_cast
    have a1 : D * (cfq (6 * k + 4) : ℝ) * (cfq (6 * k + 4) : ℝ)
        < Y (6 * k + 4) * (cfq (6 * k + 4) : ℝ) := mul_lt_mul_of_pos_right hu (by linarith)
    have a2 : Y (6 * k + 4) * (cfq (6 * k + 4) : ℝ) ≤ Y (6 * k + 4) * (cfq (6 * k + 5) : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hY4.le
    linarith
  have hx : 4 * k * cfq (6 * k) ^ 2 ≤ cfq (6 * k + 4) ^ 2 := by
    have r1 := q1_ge k
    have r2 := q2 k
    have r3 := q3 k
    have r4 := q4 k
    have r5 : cfq (6 * k + 3) ≤ (4 * k + 2) * cfq (6 * k + 3) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have a : 4 * k * cfq (6 * k) ≤ cfq (6 * k + 4) := by omega
    have b : cfq (6 * k) ≤ cfq (6 * k + 4) := by omega
    calc 4 * k * cfq (6 * k) ^ 2 = (4 * k * cfq (6 * k)) * cfq (6 * k) := by ring
      _ ≤ cfq (6 * k + 4) * cfq (6 * k + 4) := Nat.mul_le_mul a b
      _ = cfq (6 * k + 4) ^ 2 := by ring
  have hrelN := rel_of_lt k n _ hn hx (lt_factorial_of n _ D hDu hDq)
  have hrel : 4 * (k : ℝ) + 6 ≤ (n : ℝ) := by
    have : ((4 * k + 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrelN
    push_cast at this
    linarith
  obtain ⟨hHK, hB⟩ := arith_IIA (n : ℝ) (n.factorial : ℝ) D d (k : ℝ) _ _ _ _ _ _ _ _ _ hN hF hd
    h2 h3 (Nat.cast_nonneg _) hrel (Nat.cast_nonneg _) hq3 e4 e5 e6 e7 e8 hq4 hY4 (Y_pos _)
    hY4lt hY6gt hu hw
  have hYq : Y (6 * k + 4) * (cfq (6 * k + 5) : ℝ)
      + Y (6 * k + 5) * (cfq (6 * k + 4) : ℝ) = 1 := Yq (6 * k + 4)
  have hdet : Y (6 * k + 4) * (cfq (6 * k + 6) : ℝ)
      - Y (6 * k + 6) * (cfq (6 * k + 4) : ℝ) = 1 := by
    rw [y6 k, e6]
    linear_combination hYq
  exact gap_finish n D d (6 * k + 4) (6 * k + 6) _ _ (X_even _ ⟨3 * k + 2, by ring⟩)
    (X_even _ ⟨3 * k + 3, by ring⟩) (cfq_pos _ (by omega)) hdet hdD hu hw hHK hB

theorem case_IIB (n : ℕ) (D d : ℝ) (hS : Setup n D d) (k : ℕ)
    (hu : D * (cfq (6 * k + 6) : ℝ) < Y (6 * k + 6))
    (hw : Y (6 * k + 8) ≤ d * (cfq (6 * k + 8) : ℝ)) : Good n D d := by
  obtain ⟨hn, hd, -, h2, h3⟩ := hS
  have hN : (66:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  obtain ⟨hdD, -, hDu, -, -⟩ := setup_real (n : ℝ) (n.factorial : ℝ) D d hN hF hd h2 h3
  have hD : 0 < D := by linarith
  have e6 : (cfq (6 * k + 6) : ℝ) = (cfq (6 * k + 5) : ℝ) + (cfq (6 * k + 4) : ℝ) := by
    rw [q6 k]; push_cast; ring
  have e7 : (cfq (6 * k + 7) : ℝ)
      = (4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ) + (cfq (6 * k + 5) : ℝ) := by
    rw [q7 k]; push_cast; ring
  have e8 : (cfq (6 * k + 8) : ℝ) = (cfq (6 * k + 7) : ℝ) + (cfq (6 * k + 6) : ℝ) := by
    rw [q8 k]; push_cast; ring
  have e9 : (cfq (6 * k + 9) : ℝ) = (cfq (6 * k + 8) : ℝ) + (cfq (6 * k + 7) : ℝ) := by
    rw [q9 k]; push_cast; ring
  have e10 : (cfq (6 * k + 10) : ℝ)
      = (4 * (k : ℝ) + 6) * (cfq (6 * k + 9) : ℝ) + (cfq (6 * k + 8) : ℝ) := by
    rw [q10 k]; push_cast; ring
  have hq5 : (0:ℝ) ≤ (cfq (6 * k + 5) : ℝ) := Nat.cast_nonneg _
  have hq6 : (1:ℝ) ≤ (cfq (6 * k + 6) : ℝ) := by exact_mod_cast cfq_pos (6 * k + 6) (by omega)
  have hk0 : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hY6 := Y_pos (6 * k + 6)
  have hY6lt : Y (6 * k + 6) * (cfq (6 * k + 7) : ℝ) < 1 := Y_lt (6 * k + 6) (by omega)
  have hc10 : cfa (6 * k + 10) = 4 * k + 6 := by unfold cfa; split_ifs <;> omega
  have hgt0 : ((cfa (6 * k + 10) : ℕ) : ℝ) < Y (6 * k + 8) * (cfq (6 * k + 10) : ℝ) :=
    Y_gt (6 * k + 8) (by omega)
  have hY8gt : 4 * (k : ℝ) + 6 < Y (6 * k + 8) * (cfq (6 * k + 10) : ℝ) := by
    rw [hc10] at hgt0
    push_cast at hgt0
    exact hgt0
  -- the relation between k and n
  have hDq : D * (((4 * k + 4) * cfq (6 * k + 6) ^ 2 : ℕ) : ℝ) < 1 := by
    push_cast
    have hpos : (0:ℝ) < (4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ) := by positivity
    have a1 : D * (cfq (6 * k + 6) : ℝ) * ((4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ))
        < Y (6 * k + 6) * ((4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ)) :=
      mul_lt_mul_of_pos_right hu hpos
    have a2 : Y (6 * k + 6) * ((4 * (k : ℝ) + 4) * (cfq (6 * k + 6) : ℝ))
        ≤ Y (6 * k + 6) * (cfq (6 * k + 7) : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hY6.le
    linarith
  have hx : 4 * (k + 1) * cfq (6 * (k + 1)) ^ 2 ≤ (4 * k + 4) * cfq (6 * k + 6) ^ 2 := by
    have e1 : 6 * (k + 1) = 6 * k + 6 := by ring
    have e2 : 4 * (k + 1) = 4 * k + 4 := by ring
    rw [e1, e2]
  have hrelN := rel_of_lt (k + 1) n _ hn hx (lt_factorial_of n _ D hDu hDq)
  have hrel : 4 * (k : ℝ) + 14 ≤ (n : ℝ) := by
    have : ((4 * (k + 1) + 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrelN
    push_cast at this
    linarith
  obtain ⟨hHK, hB⟩ := arith_IIB (n : ℝ) (n.factorial : ℝ) D d (k : ℝ) _ _ _ _ _ _ _ _ _ hN hF hd
    h2 h3 hk0 hrel (Nat.cast_nonneg _) hq5 e6 e7 e8 e9 e10 hq6 hY6 (Y_pos _)
    hY6lt hY8gt hu hw
  have hYq : Y (6 * k + 6) * (cfq (6 * k + 7) : ℝ)
      + Y (6 * k + 7) * (cfq (6 * k + 6) : ℝ) = 1 := Yq (6 * k + 6)
  have hdet : Y (6 * k + 6) * (cfq (6 * k + 8) : ℝ)
      - Y (6 * k + 8) * (cfq (6 * k + 6) : ℝ) = 1 := by
    rw [y8 k, e8]
    linear_combination hYq
  exact gap_finish n D d (6 * k + 6) (6 * k + 8) _ _ (X_even _ ⟨3 * k + 3, by ring⟩)
    (X_even _ ⟨3 * k + 4, by ring⟩) (cfq_pos _ (by omega)) hdet hdD hu hw hHK hB

theorem case_IIL (n : ℕ) (D d : ℝ) (hS : Setup n D d) (k : ℕ)
    (hu : D * (cfq (6 * k + 8) : ℝ) < Y (6 * k + 8))
    (hw : Y (6 * k + 10) ≤ d * (cfq (6 * k + 10) : ℝ)) : Good n D d := by
  obtain ⟨hn, hd, -, h2, h3⟩ := hS
  have hN : (66:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  obtain ⟨hdD, -, hDu, -, -⟩ := setup_real (n : ℝ) (n.factorial : ℝ) D d hN hF hd h2 h3
  have hD : 0 < D := by linarith
  have e8 : (cfq (6 * k + 8) : ℝ) = (cfq (6 * k + 7) : ℝ) + (cfq (6 * k + 6) : ℝ) := by
    rw [q8 k]; push_cast; ring
  have e9 : (cfq (6 * k + 9) : ℝ) = (cfq (6 * k + 8) : ℝ) + (cfq (6 * k + 7) : ℝ) := by
    rw [q9 k]; push_cast; ring
  have e10 : (cfq (6 * k + 10) : ℝ)
      = (4 * (k : ℝ) + 6) * (cfq (6 * k + 9) : ℝ) + (cfq (6 * k + 8) : ℝ) := by
    rw [q10 k]; push_cast; ring
  have e11 : (cfq (6 * k + 11) : ℝ) = (cfq (6 * k + 10) : ℝ) + (cfq (6 * k + 9) : ℝ) := by
    rw [q11 k]; push_cast; ring
  have e12 : (cfq (6 * k + 12) : ℝ) = (cfq (6 * k + 11) : ℝ) + (cfq (6 * k + 10) : ℝ) := by
    rw [q12 k]; push_cast; ring
  have hq6 : (0:ℝ) ≤ (cfq (6 * k + 6) : ℝ) := Nat.cast_nonneg _
  have hq7 : (0:ℝ) ≤ (cfq (6 * k + 7) : ℝ) := Nat.cast_nonneg _
  have hq8 : (1:ℝ) ≤ (cfq (6 * k + 8) : ℝ) := by exact_mod_cast cfq_pos (6 * k + 8) (by omega)
  have hY8 := Y_pos (6 * k + 8)
  have hY9 := Y_pos (6 * k + 9)
  have hdet : Y (6 * k + 8) * (cfq (6 * k + 9) : ℝ)
      + Y (6 * k + 9) * (cfq (6 * k + 8) : ℝ) = 1 := Yq (6 * k + 8)
  have hY9lt : Y (6 * k + 9) * (cfq (6 * k + 10) : ℝ) < 1 := Y_lt (6 * k + 9) (by omega)
  have hc11 : cfa (6 * k + 11) = 1 := by unfold cfa; split_ifs <;> omega
  have hc12 : cfa (6 * k + 12) = 1 := by unfold cfa; split_ifs <;> omega
  have hgt9 : ((cfa (6 * k + 11) : ℕ) : ℝ) < Y (6 * k + 9) * (cfq (6 * k + 11) : ℝ) :=
    Y_gt (6 * k + 9) (by omega)
  have hgt10 : ((cfa (6 * k + 12) : ℕ) : ℝ) < Y (6 * k + 10) * (cfq (6 * k + 12) : ℝ) :=
    Y_gt (6 * k + 10) (by omega)
  have hY9gt : 1 < Y (6 * k + 9) * (cfq (6 * k + 11) : ℝ) := by
    rw [hc11] at hgt9
    push_cast at hgt9
    exact hgt9
  have hY10gt : 1 < Y (6 * k + 10) * (cfq (6 * k + 12) : ℝ) := by
    rw [hc12] at hgt10
    push_cast at hgt10
    exact hgt10
  -- the relation between k and n
  have hDq : D * ((cfq (6 * k + 8) * cfq (6 * k + 9) : ℕ) : ℝ) < 1 := by
    push_cast
    have hq9pos : (0:ℝ) < (cfq (6 * k + 9) : ℝ) := by linarith
    have a1 : D * (cfq (6 * k + 8) : ℝ) * (cfq (6 * k + 9) : ℝ)
        < Y (6 * k + 8) * (cfq (6 * k + 9) : ℝ) := mul_lt_mul_of_pos_right hu hq9pos
    have a2 : 0 < Y (6 * k + 9) * (cfq (6 * k + 8) : ℝ) := mul_pos hY9 (by linarith)
    linarith
  have hx : 4 * (k + 1) * cfq (6 * (k + 1)) ^ 2 ≤ cfq (6 * k + 8) * cfq (6 * k + 9) := by
    have e1 : 6 * (k + 1) = 6 * k + 6 := by ring
    have e2 : 4 * (k + 1) = 4 * k + 4 := by ring
    rw [e1, e2]
    have r7 := q7 k
    have r8 := q8 k
    have r9 := q9 k
    have a : (4 * k + 4) * cfq (6 * k + 6) ≤ cfq (6 * k + 8) := by omega
    have b : cfq (6 * k + 6) ≤ cfq (6 * k + 9) := by omega
    calc (4 * k + 4) * cfq (6 * k + 6) ^ 2
        = ((4 * k + 4) * cfq (6 * k + 6)) * cfq (6 * k + 6) := by ring
      _ ≤ cfq (6 * k + 8) * cfq (6 * k + 9) := Nat.mul_le_mul a b
  have hrelN := rel_of_lt (k + 1) n _ hn hx (lt_factorial_of n _ D hDu hDq)
  have hrel : 2 * (k : ℝ) + 9 ≤ (n : ℝ) := by
    have : ((4 * (k + 1) + 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrelN
    push_cast at this
    have hk0 : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨hHK, hB⟩ := arith_IIL (n : ℝ) (n.factorial : ℝ) D d (k : ℝ) _ _ _ _ _ _ _ _ _ hN hF hd
    h2 h3 (Nat.cast_nonneg _) hrel hq7 (by linarith) e9 e10 e11 e12 hq8 hY8 hY9 (Y_pos _)
    hdet hY9lt hY9gt hY10gt hu hw
  have hXw : (cfq (6 * k + 9) : ℝ) * exp 1 - (cfp (6 * k + 9) : ℝ) = - Y (6 * k + 9) :=
    X_odd _ ⟨3 * k + 4, by ring⟩
  have hdet' : Y (6 * k + 8) * (cfq (6 * k + 9) : ℝ)
      - (- Y (6 * k + 9)) * (cfq (6 * k + 8) : ℝ) = 1 := by linarith
  have hw' : - Y (6 * k + 9) ≤ d * (cfq (6 * k + 9) : ℝ) := by
    have : 0 ≤ d * (cfq (6 * k + 9) : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg _)
    linarith
  have hHK' : (D * (cfq (6 * k + 9) : ℝ) - (- Y (6 * k + 9)))
      * (d * (cfq (6 * k + 9) : ℝ) - (- Y (6 * k + 9))) ≤ D - d := by
    rw [sub_neg_eq_add, sub_neg_eq_add]
    exact hHK
  have hB' : 1 / (D * (cfq (6 * k + 9) : ℝ) - (- Y (6 * k + 9))) + (cfq (6 * k + 9) : ℝ)
      ≤ (n : ℝ) * Real.sqrt (n.factorial : ℝ) := by
    rw [sub_neg_eq_add]
    exact hB
  exact gap_finish n D d (6 * k + 8) (6 * k + 9) _ _ (X_even _ ⟨3 * k + 4, by ring⟩)
    hXw (cfq_pos _ (by omega)) hdet' hdD hu hw' hHK' hB'

/-! ### Choosing the convergent -/

theorem large_case (n : ℕ) (D d : ℝ) (hS : Setup n D d) : Good n D d := by
  classical
  have hS0 := hS
  obtain ⟨hn, hd, h1, h2, h3⟩ := hS
  have hN : (66:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  have hF1 : (1:ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨hdD, hDd, hDu, hdu, -⟩ := setup_real (n : ℝ) (n.factorial : ℝ) D d hN hF hd h2 h3
  have hD : 0 < D := by linarith
  -- `D` is small
  have hDsmall : 21 * D < 1 := by
    have a1 : D * (((n : ℝ) + 1) * (n.factorial : ℝ)) ≤ 2 := by linarith
    have a2 : (67:ℝ) ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) := by nlinarith
    have a3 : D * 67 ≤ D * (((n : ℝ) + 1) * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left a2 hD.le
    linarith
  -- some even-index convergent is at least `s n`
  have hex : ∃ j : ℕ, Y (2 * j + 2) ≤ D * (cfq (2 * j + 2) : ℝ) := by
    refine ⟨⌈1 / D⌉₊, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈1 / D⌉₊ := ⟨_, rfl⟩
    rw [← hj]
    have hjD : 1 ≤ (j : ℝ) * D := by
      have : 1 / D ≤ (j : ℝ) := by rw [hj]; exact Nat.le_ceil _
      rw [div_le_iff₀ hD] at this
      exact this
    have hlt : Y (2 * j + 2) * (cfq (2 * j + 3) : ℝ) < 1 := Y_lt (2 * j + 2) (by omega)
    have hq3 : ((2 * j + 1 : ℕ) : ℝ) ≤ (cfq (2 * j + 3) : ℝ) := by
      exact_mod_cast cfq_ge (2 * j)
    push_cast at hq3
    have hq2 : (1:ℝ) ≤ (cfq (2 * j + 2) : ℝ) := by
      exact_mod_cast cfq_pos (2 * j + 2) (by omega)
    have hY := Y_pos (2 * j + 2)
    have a1 : Y (2 * j + 2) * (2 * (j : ℝ) + 1) ≤ Y (2 * j + 2) * (cfq (2 * j + 3) : ℝ) :=
      mul_le_mul_of_nonneg_left hq3 hY.le
    have hj0 : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have a2 : Y (2 * j + 2) < D := by
      by_contra hc
      have hc' := not_lt.mp hc
      have b1 : D * (2 * (j : ℝ) + 1) ≤ Y (2 * j + 2) * (2 * (j : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hc' (by linarith)
      linarith
    have a3 : D * 1 ≤ D * (cfq (2 * j + 2) : ℝ) := mul_le_mul_of_nonneg_left hq2 hD.le
    linarith
  obtain ⟨j0, hj0def⟩ : ∃ j0 : ℕ, j0 = Nat.find hex := ⟨_, rfl⟩
  have hP : Y (2 * j0 + 2) ≤ D * (cfq (2 * j0 + 2) : ℝ) := by
    rw [hj0def]
    exact Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < j0 → D * (cfq (2 * m + 2) : ℝ) < Y (2 * m + 2) := by
    intro m hm
    rw [hj0def] at hm
    exact not_le.mp (Nat.find_min hex hm)
  -- `j0` is at least 2
  have hj2 : 2 ≤ j0 := by
    by_contra hc
    have hcases : j0 = 0 ∨ j0 = 1 := by omega
    rcases hcases with h | h
    · rw [h] at hP
      have e1 : cfq 2 = 1 := by decide
      have e2 : cfq 4 = 3 := by decide
      have e3 : cfa 4 = 2 := by decide
      have g := Y_gt 2 (le_refl 2)
      rw [e3, e2] at g
      have hP' : Y 2 ≤ D * (cfq 2 : ℝ) := hP
      rw [e1] at hP'
      push_cast at g hP'
      linarith
    · rw [h] at hP
      have e2 : cfq 4 = 3 := by decide
      have e3 : cfq 6 = 7 := by decide
      have e4 : cfa 6 = 1 := by decide
      have g := Y_gt 4 (by norm_num)
      rw [e4, e3] at g
      have hP' : Y 4 ≤ D * (cfq 4 : ℝ) := hP
      rw [e2] at hP'
      push_cast at g hP'
      linarith
  have hpred := hmin (j0 - 1) (by omega)
  have hmod : j0 % 3 = 0 ∨ j0 % 3 = 1 ∨ j0 % 3 = 2 := by omega
  rcases hmod with h | h | h
  · -- index `6k+8`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j0 = 3 * k + 3 := ⟨j0 / 3 - 1, by omega⟩
    have i1 : 2 * j0 + 2 = 6 * k + 8 := by omega
    have i2 : 2 * (j0 - 1) + 2 = 6 * k + 6 := by omega
    rw [i1] at hP
    rw [i2] at hpred
    by_cases hlow : d * (cfq (6 * k + 8) : ℝ) < Y (6 * k + 8)
    · exact case_I2 n D d hS0 k hlow hP
    · exact case_IIB n D d hS0 k hpred (not_lt.mp hlow)
  · -- index `6k+10`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j0 = 3 * k + 4 := ⟨j0 / 3 - 1, by omega⟩
    have i1 : 2 * j0 + 2 = 6 * k + 10 := by omega
    have i2 : 2 * (j0 - 1) + 2 = 6 * k + 8 := by omega
    rw [i1] at hP
    rw [i2] at hpred
    by_cases hlow : d * (cfq (6 * k + 10) : ℝ) < Y (6 * k + 10)
    · exact case_I4 n D d hS0 k hlow hP
    · exact case_IIL n D d hS0 k hpred (not_lt.mp hlow)
  · -- index `6k+6`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j0 = 3 * k + 2 := ⟨j0 / 3, by omega⟩
    have i1 : 2 * j0 + 2 = 6 * k + 6 := by omega
    have i2 : 2 * (j0 - 1) + 2 = 6 * k + 4 := by omega
    rw [i1] at hP
    rw [i2] at hpred
    by_cases hlow : d * (cfq (6 * k + 6) : ℝ) < Y (6 * k + 6)
    · exact case_I0 n D d hS0 k hlow hP
    · exact case_IIA n D d hS0 k hpred (not_lt.mp hlow)

/-! ### Conclusion -/

open OMA.S_oeis_a227777 in
theorem a_le_of (n c dd : ℕ) (hd : 0 < dd) (h1 : ((s n : ℚ) : ℝ) ≤ (c : ℝ) / (dd : ℝ))
    (h2 : (c : ℝ) / (dd : ℝ) < ((s (n + 1) : ℚ) : ℝ)) : a n ≤ dd := by
  unfold OMA.S_oeis_a227777.a
  apply Nat.sInf_le
  refine ⟨hd, (c : ℤ), ?_, ?_⟩
  · have : ((s n : ℚ) : ℝ) ≤ ((((c : ℤ) : ℚ) / (dd : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact h1
    exact_mod_cast this
  · have : ((((c : ℤ) : ℚ) / (dd : ℚ) : ℚ) : ℝ) < ((s (n + 1) : ℚ) : ℝ) := by
      push_cast
      exact h2
    exact_mod_cast this

open OMA.S_oeis_a227777 in
theorem setup_holds (n : ℕ) (hn : 66 ≤ n) :
    Setup n (exp 1 - ((s n : ℚ) : ℝ)) (exp 1 - ((s (n + 1) : ℚ) : ℝ)) := by
  have hF : (0:ℝ) < (n.factorial : ℝ) := by positivity
  have hN : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have f1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hP : (0:ℝ) < ((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by positivity
  have s1 := s_succ n
  have s2 := s_succ (n + 1)
  have le2 := s_le_e (n + 2)
  have ub := e_sub_s_le (n + 1)
  rw [f1] at s1
  rw [show n + 1 + 1 = n + 2 from rfl, f2] at s2
  rw [show n + 1 + 1 = n + 2 from rfl, f2] at ub
  push_cast at ub
  -- lower bound for d
  have hlow : 1 / (((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)))
      ≤ exp 1 - ((s (n + 1) : ℚ) : ℝ) := by linarith
  have hdpos : 0 < exp 1 - ((s (n + 1) : ℚ) : ℝ) := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hn, hdpos, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hlow hP.le
    rwa [one_div, inv_mul_cancel₀ hP.ne'] at this
  · have hpos2 : (0:ℝ) < ((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * ((n : ℝ) + 1 + 1) := by
      positivity
    have := mul_le_mul_of_nonneg_right ub hpos2.le
    rw [div_mul_cancel₀ _ hpos2.ne'] at this
    linarith
  · have hu0 : (0:ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) := by positivity
    have e : exp 1 - ((s n : ℚ) : ℝ)
        = (exp 1 - ((s (n + 1) : ℚ) : ℝ)) + 1 / (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
      rw [s1]; ring
    rw [e, add_mul, one_div, inv_mul_cancel₀ hu0.ne']

end A227777

open OMA.S_oeis_a227777 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227777.main := by
  intro n hn
  by_cases hsmall : n < 66
  · -- small cases, from the table
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m < 65 := by omega
    have hg := A227777.table_good m hm
    obtain ⟨c, dd, hcd⟩ : ∃ c dd : ℕ, A227777.table.getD m (0, 0) = (c, dd) := ⟨_, _, rfl⟩
    rw [hcd] at hg
    simp only [A227777.goodPair, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
    have hdd : (0:ℝ) < (dd : ℝ) := by exact_mod_cast g1
    have hF0 : (0:ℝ) < ((m + 1).factorial : ℝ) := by positivity
    have hF1 : (0:ℝ) < ((m + 1 + 1).factorial : ℝ) := by positivity
    have h1 : ((s (m + 1) : ℚ) : ℝ) ≤ (c : ℝ) / (dd : ℝ) := by
      rw [A227777.s_eq, div_le_div_iff₀ hF0 hdd]
      exact_mod_cast g2
    have h2 : (c : ℝ) / (dd : ℝ) < ((s (m + 1 + 1) : ℚ) : ℝ) := by
      rw [A227777.s_eq, div_lt_div_iff₀ hdd hF1]
      exact_mod_cast g3
    have h3 := A227777.a_le_of (m + 1) c dd g1 h1 h2
    have h4 : (dd : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1).factorial : ℝ) := by
      apply A227777.le_sqrt_of_sq _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : ((dd * dd : ℕ) : ℝ) ≤ (((m + 1) * (m + 1) * (m + 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast g4
      push_cast at this ⊢
      nlinarith
    have h5 : (a (m + 1) : ℝ) ≤ (dd : ℝ) := by exact_mod_cast h3
    linarith
  · -- large cases
    have hn66 : 66 ≤ n := by omega
    obtain ⟨c, dd, hdd, g1, g2, g3⟩ :=
      A227777.large_case n _ _ (A227777.setup_holds n hn66)
    have hddr : (0:ℝ) < (dd : ℝ) := by exact_mod_cast hdd
    have h1 : ((s n : ℚ) : ℝ) ≤ (c : ℝ) / (dd : ℝ) := by
      rw [le_div_iff₀ hddr]
      linarith
    have h2 : (c : ℝ) / (dd : ℝ) < ((s (n + 1) : ℚ) : ℝ) := by
      rw [div_lt_iff₀ hddr]
      linarith
    have h3 := A227777.a_le_of n c dd hdd h1 h2
    have h5 : (a n : ℝ) ≤ (dd : ℝ) := by exact_mod_cast h3
    linarith

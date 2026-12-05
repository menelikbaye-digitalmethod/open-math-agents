import OMAStatements.S_mo_394655

namespace OMA394655

open OMA.S_mo_394655

/-! ### Convergent algebra for an arbitrary sequence of partial quotients -/

theorem cf_num_two (b : ℕ → ℤ) (n : ℕ) :
    num b (n + 2) = b (n + 2) * num b (n + 1) + num b n := rfl

theorem cf_den_two (b : ℕ → ℤ) (n : ℕ) :
    den b (n + 2) = b (n + 2) * den b (n + 1) + den b n := rfl

theorem cf_det (b : ℕ → ℤ) : ∀ n, num b (n + 1) * den b n - num b n * den b (n + 1) = (-1) ^ n
  | 0 => by
    show (b 1 * b 0 + 1) * 1 - b 0 * b 1 = (-1) ^ 0
    ring
  | n + 1 => by
    have ih := cf_det b n
    rw [cf_num_two b n, cf_den_two b n, pow_succ]
    linear_combination (-1 : ℤ) * ih

theorem cf_pos (b : ℕ → ℤ) (hb : ∀ n, 1 ≤ b n) : ∀ n,
    1 ≤ num b n ∧ 1 ≤ den b n ∧ num b n ≤ num b (n + 1) ∧ den b n ≤ den b (n + 1)
  | 0 => by
    have h0 := hb 0
    have h1 := hb 1
    refine ⟨h0, le_refl _, ?_, h1⟩
    show b 0 ≤ b 1 * b 0 + 1
    nlinarith
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := cf_pos b hb n
    have h5 := hb (n + 2)
    have e1 : num b (n + 2) = b (n + 2) * num b (n + 1) + num b n := rfl
    have e2 : den b (n + 2) = b (n + 2) * den b (n + 1) + den b n := rfl
    refine ⟨by omega, by omega, ?_, ?_⟩
    · show num b (n + 1) ≤ num b (n + 2)
      have := mul_le_mul_of_nonneg_right h5 (show (0 : ℤ) ≤ num b (n + 1) by omega)
      rw [e1]
      linarith
    · show den b (n + 1) ≤ den b (n + 2)
      have := mul_le_mul_of_nonneg_right h5 (show (0 : ℤ) ≤ den b (n + 1) by omega)
      rw [e2]
      linarith

theorem cf_shift (b c : ℕ → ℤ) (hc : ∀ i, c i = b (i + 1)) : ∀ n,
    num b (n + 1) = b 0 * num c n + den c n ∧ den b (n + 1) = num c n
  | 0 => by
    have e0 : c 0 = b 1 := hc 0
    refine ⟨?_, ?_⟩
    · show b 1 * b 0 + 1 = b 0 * c 0 + 1
      rw [e0]; ring
    · show b 1 = c 0
      rw [e0]
  | 1 => by
    have e0 : c 0 = b 1 := hc 0
    have e1 : c 1 = b 2 := hc 1
    refine ⟨?_, ?_⟩
    · show b 2 * (b 1 * b 0 + 1) + b 0 = b 0 * (c 1 * c 0 + 1) + c 1
      rw [e0, e1]; ring
    · show b 2 * b 1 + 1 = c 1 * c 0 + 1
      rw [e0, e1]
  | n + 2 => by
    obtain ⟨h1, h2⟩ := cf_shift b c hc n
    obtain ⟨h3, h4⟩ := cf_shift b c hc (n + 1)
    have e : c (n + 2) = b (n + 3) := hc (n + 2)
    refine ⟨?_, ?_⟩
    · show b (n + 3) * num b (n + 2) + num b (n + 1) =
        b 0 * (c (n + 2) * num c (n + 1) + num c n) + (c (n + 2) * den c (n + 1) + den c n)
      rw [h3, h1, e]; ring
    · show b (n + 3) * den b (n + 2) + den b (n + 1) = c (n + 2) * num c (n + 1) + num c n
      rw [h4, h2, e]

theorem cf_sub (b b' : ℕ → ℤ) (c : ℤ) (h0 : b' 0 = b 0 - c) (h1 : ∀ i, b' (i + 1) = b (i + 1)) :
    ∀ n, num b' n = num b n - c * den b n ∧ den b' n = den b n
  | 0 => by
    refine ⟨?_, rfl⟩
    show b' 0 = b 0 - c * 1
    rw [h0]; ring
  | 1 => by
    have e : b' 1 = b 1 := h1 0
    refine ⟨?_, ?_⟩
    · show b' 1 * b' 0 + 1 = b 1 * b 0 + 1 - c * b 1
      rw [h0, e]; ring
    · show b' 1 = b 1
      exact e
  | n + 2 => by
    obtain ⟨h2, h3⟩ := cf_sub b b' c h0 h1 n
    obtain ⟨h4, h5⟩ := cf_sub b b' c h0 h1 (n + 1)
    have e : b' (n + 2) = b (n + 2) := h1 (n + 1)
    refine ⟨?_, ?_⟩
    · show b' (n + 2) * num b' (n + 1) + num b' n =
        b (n + 2) * num b (n + 1) + num b n - c * (b (n + 2) * den b (n + 1) + den b n)
      rw [e, h2, h4]; ring
    · show b' (n + 2) * den b' (n + 1) + den b' n = b (n + 2) * den b (n + 1) + den b n
      rw [e, h3, h5]

theorem cf_coprime (b : ℕ → ℤ) (n : ℕ) : IsCoprime (num b n) (den b n) := by
  have h := cf_det b n
  have hsq : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
    rw [← mul_pow]; norm_num
  exact ⟨-(-1) ^ n * den b (n + 1), (-1) ^ n * num b (n + 1),
    by linear_combination (-1 : ℤ) ^ n * h + hsq⟩

theorem cf_alg (z N D : ℤ) (hN : (N : ℚ) ≠ 0) :
    (z : ℚ) + ((N : ℚ) / (D : ℚ))⁻¹ = ((z * N + D : ℤ) : ℚ) / (N : ℚ) := by
  rw [inv_div]
  push_cast
  rw [add_div, mul_div_cancel_right₀ _ hN]

/-! ### Basic facts about `√d` and the complete quotients -/

theorem cf_basic (d : ℕ) (hd : 5 ≤ d) (hns : ¬ IsSquare d) :
    2 ≤ ⌊Real.sqrt d⌋ ∧ (⌊Real.sqrt d⌋ : ℝ) < Real.sqrt d ∧ Real.sqrt d < ⌊Real.sqrt d⌋ + 1 ∧
      Real.sqrt d * Real.sqrt d = d ∧ 2 < Real.sqrt d := by
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 2 < Real.sqrt d := by nlinarith
  have hirr : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hns
  refine ⟨?_, ?_, Int.lt_floor_add_one _, hs, h2⟩
  · rw [Int.le_floor]; push_cast; linarith
  · exact lt_of_le_of_ne (Int.floor_le _) (fun h => hirr.ne_int _ h.symm)

theorem cf_irr (d : ℕ) (hns : ¬ IsSquare d) : ∀ n, Irrational (cq d n)
  | 0 => by
    have h : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr hns
    show Irrational ((⌊Real.sqrt d⌋ : ℝ) + Real.sqrt d)
    exact h.intCast_add _
  | n + 1 => by
    show Irrational (Int.fract (cq d n))⁻¹
    have h := cf_irr d hns n
    rw [← Int.self_sub_floor]
    exact (h.sub_intCast _).inv

theorem cf_fract_pos (d : ℕ) (hns : ¬ IsSquare d) (n : ℕ) : 0 < Int.fract (cq d n) := by
  rw [Int.fract_pos]
  exact (cf_irr d hns n).ne_int _

theorem cf_gt_one (d : ℕ) (hns : ¬ IsSquare d) (n : ℕ) : 1 < cq d (n + 1) := by
  show 1 < (Int.fract (cq d n))⁻¹
  rw [one_lt_inv₀ (cf_fract_pos d hns n)]
  exact Int.fract_lt_one _

theorem cf_pq0 (d : ℕ) : pq d 0 = 2 * ⌊Real.sqrt d⌋ := by
  show ⌊((⌊Real.sqrt d⌋ : ℤ) : ℝ) + Real.sqrt d⌋ = 2 * ⌊Real.sqrt d⌋
  rw [Int.floor_intCast_add]; ring

theorem cf_fract0 (d : ℕ) : Int.fract (cq d 0) = Real.sqrt d - ⌊Real.sqrt d⌋ := by
  show Int.fract (((⌊Real.sqrt d⌋ : ℤ) : ℝ) + Real.sqrt d) = _
  rw [Int.fract_intCast_add, ← Int.self_sub_floor]

theorem cf_pq_pos (d : ℕ) (hd : 5 ≤ d) (hns : ¬ IsSquare d) : ∀ n, 1 ≤ pq d n
  | 0 => by
    rw [cf_pq0]
    have := (cf_basic d hd hns).1
    omega
  | n + 1 => by
    show 1 ≤ ⌊cq d (n + 1)⌋
    rw [Int.le_floor]
    push_cast
    exact (cf_gt_one d hns n).le

theorem cf_step (d : ℕ) (hns : ¬ IsSquare d) (n : ℕ) : (cq d n - pq d n) * cq d (n + 1) = 1 := by
  show (cq d n - ⌊cq d n⌋) * (Int.fract (cq d n))⁻¹ = 1
  rw [Int.self_sub_floor]
  exact mul_inv_cancel₀ (cf_fract_pos d hns n).ne'

/-! ### Error terms `e n = x 0 * q n - p n` -/

theorem cf_err (d : ℕ) (hns : ¬ IsSquare d) : ∀ n,
    (cq d 0 * den (pq d) (n + 1) - num (pq d) (n + 1)) * cq d (n + 2) =
      -(cq d 0 * den (pq d) n - num (pq d) n)
  | 0 => by
    have h0 : (cq d 0 - pq d 0) * cq d 1 = 1 := cf_step d hns 0
    have h1 : (cq d 1 - pq d 1) * cq d 2 = 1 := cf_step d hns 1
    have e1 : ((num (pq d) 1 : ℤ) : ℝ) = (pq d 1 : ℝ) * (pq d 0 : ℝ) + 1 := by
      rw [show num (pq d) 1 = pq d 1 * pq d 0 + 1 from rfl]; push_cast; ring
    have e2 : ((den (pq d) 1 : ℤ) : ℝ) = (pq d 1 : ℝ) := rfl
    have e3 : ((num (pq d) 0 : ℤ) : ℝ) = (pq d 0 : ℝ) := rfl
    have e4 : ((den (pq d) 0 : ℤ) : ℝ) = 1 := by
      rw [show den (pq d) 0 = 1 from rfl]; push_cast; ring
    show (cq d 0 * den (pq d) 1 - num (pq d) 1) * cq d 2 = -(cq d 0 * den (pq d) 0 - num (pq d) 0)
    rw [e1, e2, e3, e4]
    linear_combination (-(cq d 0 - (pq d 0 : ℝ))) * h1 + cq d 2 * h0
  | n + 1 => by
    have ih := cf_err d hns n
    have hst : (cq d (n + 2) - pq d (n + 2)) * cq d (n + 3) = 1 := cf_step d hns (n + 2)
    have e1 : ((num (pq d) (n + 2) : ℤ) : ℝ) =
        (pq d (n + 2) : ℝ) * (num (pq d) (n + 1) : ℝ) + (num (pq d) n : ℝ) := by
      rw [cf_num_two]; push_cast; ring
    have e2 : ((den (pq d) (n + 2) : ℤ) : ℝ) =
        (pq d (n + 2) : ℝ) * (den (pq d) (n + 1) : ℝ) + (den (pq d) n : ℝ) := by
      rw [cf_den_two]; push_cast; ring
    show (cq d 0 * den (pq d) (n + 2) - num (pq d) (n + 2)) * cq d (n + 3) =
      -(cq d 0 * den (pq d) (n + 1) - num (pq d) (n + 1))
    rw [e1, e2]
    linear_combination (-(cq d 0 * den (pq d) (n + 1) - num (pq d) (n + 1))) * hst + cq d (n + 3) * ih

theorem cf_err_sign (d : ℕ) (hns : ¬ IsSquare d) : ∀ n,
    0 < (-1 : ℝ) ^ n * (cq d 0 * den (pq d) n - num (pq d) n)
  | 0 => by
    have h := cf_fract_pos d hns 0
    rw [← Int.self_sub_floor] at h
    have e4 : ((den (pq d) 0 : ℤ) : ℝ) = 1 := by
      rw [show den (pq d) 0 = 1 from rfl]; push_cast; ring
    rw [pow_zero, one_mul, e4, mul_one]
    exact h
  | n + 1 => by
    have ih := cf_err_sign d hns n
    have he := cf_err d hns n
    have hx : 1 < cq d (n + 2) := cf_gt_one d hns (n + 1)
    have key : (-1 : ℝ) ^ (n + 1) * (cq d 0 * den (pq d) (n + 1) - num (pq d) (n + 1)) * cq d (n + 2) =
        (-1) ^ n * (cq d 0 * den (pq d) n - num (pq d) n) := by
      rw [mul_assoc, he, pow_succ]; ring
    have h3 : 0 < (-1 : ℝ) ^ (n + 1) * (cq d 0 * den (pq d) (n + 1) - num (pq d) (n + 1)) *
        cq d (n + 2) := by
      rw [key]; exact ih
    exact (mul_pos_iff_of_pos_right (by linarith)).mp h3

/-! ### Link with Mathlib's `Real.convergent` -/

theorem cf_conv (d : ℕ) (hd : 5 ≤ d) (hns : ¬ IsSquare d) : ∀ n j,
    Real.convergent (cq d j) n =
      (num (fun i => pq d (j + i)) n : ℚ) / (den (fun i => pq d (j + i)) n : ℚ)
  | 0, j => by
    rw [Real.convergent_zero]
    show ((⌊cq d j⌋ : ℤ) : ℚ) = ((⌊cq d (j + 0)⌋ : ℤ) : ℚ) / ((1 : ℤ) : ℚ)
    simp
  | n + 1, j => by
    have ih := cf_conv d hd hns n (j + 1)
    have hc : ∀ i, pq d (j + 1 + i) = pq d (j + (i + 1)) := by
      intro i; rw [show j + 1 + i = j + (i + 1) by omega]
    obtain ⟨h1, h2⟩ := cf_shift (fun i => pq d (j + i)) (fun i => pq d (j + 1 + i)) hc n
    have hpos : 1 ≤ num (fun i => pq d (j + 1 + i)) n :=
      (cf_pos _ (fun i => cf_pq_pos d hd hns _) n).1
    have hN : ((num (fun i => pq d (j + 1 + i)) n : ℤ) : ℚ) ≠ 0 := by
      have : (0 : ℤ) < num (fun i => pq d (j + 1 + i)) n := by omega
      exact_mod_cast this.ne'
    rw [Real.convergent_succ, show (Int.fract (cq d j))⁻¹ = cq d (j + 1) from rfl, ih, h1, h2]
    exact cf_alg _ _ _ hN

theorem cf_tendsto (ξ : ℝ) :
    Filter.Tendsto (fun n => ((ξ.convergent n : ℚ) : ℝ)) Filter.atTop (nhds ξ) := by
  have h := GenContFract.of_convergence ξ
  have e : (GenContFract.of ξ).convs = fun n => ((ξ.convergent n : ℚ) : ℝ) :=
    funext (Real.convs_eq_convergent ξ)
  rw [e] at h
  exact h

theorem cf_period_eq (d : ℕ) (hd : 5 ≤ d) (hns : ¬ IsSquare d) (t : ℕ)
    (ht : ∀ n, pq d (n + t) = pq d n) : cq d t = cq d 0 := by
  have hf : (fun i => pq d (t + i)) = (fun i => pq d (0 + i)) := by
    funext i; rw [Nat.add_comm t i, ht i, Nat.zero_add]
  have e : (fun n => ((Real.convergent (cq d t) n : ℚ) : ℝ)) =
      (fun n => ((Real.convergent (cq d 0) n : ℚ) : ℝ)) := by
    funext n; rw [cf_conv d hd hns n t, cf_conv d hd hns n 0, hf]
  have h1 := cf_tendsto (cq d t)
  rw [e] at h1
  exact tendsto_nhds_unique h1 (cf_tendsto (cq d 0))

/-! ### Quadratic facts and the norm at the period -/

theorem cf_lin (d : ℕ) (hns : ¬ IsSquare d) (A B : ℤ) (h : (A : ℝ) * cq d 0 + B = 0) :
    A = 0 ∧ B = 0 := by
  have hirr := cf_irr d hns 0
  by_cases hA : A = 0
  · subst hA
    refine ⟨rfl, ?_⟩
    simpa using h
  · exfalso
    have h2 : Irrational ((A : ℝ) * cq d 0 + B) := (hirr.intCast_mul hA).add_intCast B
    rw [h] at h2
    exact h2.ne_zero rfl

theorem cf_norm_period (d : ℕ) (hd : 5 ≤ d) (hns : ¬ IsSquare d) (t : ℕ) (ht1 : 0 < t)
    (hx : cq d t = cq d 0) :
    (num (pq d) (t - 1) - ⌊Real.sqrt d⌋ * den (pq d) (t - 1)) ^ 2 -
      d * den (pq d) (t - 1) ^ 2 = (-1) ^ t := by
  obtain ⟨_, _, _, hs, _⟩ := cf_basic d hd hns
  have e0 : cq d 0 = ⌊Real.sqrt d⌋ + Real.sqrt d := rfl
  have hp0 : pq d 0 = 2 * ⌊Real.sqrt d⌋ := cf_pq0 d
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rcases m with _ | m
  · have hstep : (cq d 0 - pq d 0) * cq d 1 = 1 := cf_step d hns 0
    have hx' : cq d 1 = cq d 0 := hx
    rw [hx', hp0, e0] at hstep
    push_cast at hstep
    have hreal : ((d : ℤ) : ℝ) = ((⌊Real.sqrt d⌋ ^ 2 + 1 : ℤ) : ℝ) := by
      push_cast
      linear_combination hstep - hs
    have hint : (d : ℤ) = ⌊Real.sqrt d⌋ ^ 2 + 1 := by exact_mod_cast hreal
    show (num (pq d) 0 - ⌊Real.sqrt d⌋ * den (pq d) 0) ^ 2 - d * den (pq d) 0 ^ 2 = (-1) ^ 1
    rw [show num (pq d) 0 = pq d 0 from rfl, show den (pq d) 0 = 1 from rfl, hp0, hint]
    ring
  · have hx' : cq d (m + 2) = cq d 0 := hx
    have E := cf_err d hns m
    rw [hx'] at E
    have hdet := cf_det (pq d) m
    have hlin := cf_lin d hns
      (2 * ⌊Real.sqrt d⌋ * den (pq d) (m + 1) + den (pq d) m - num (pq d) (m + 1))
      (den (pq d) (m + 1) * (d - ⌊Real.sqrt d⌋ ^ 2) - num (pq d) m) (by
        push_cast
        rw [e0] at E ⊢
        linear_combination E - (den (pq d) (m + 1) : ℝ) * hs)
    obtain ⟨hA, hB⟩ := hlin
    show (num (pq d) (m + 1) - ⌊Real.sqrt d⌋ * den (pq d) (m + 1)) ^ 2 -
      d * den (pq d) (m + 1) ^ 2 = (-1) ^ (m + 2)
    linear_combination hdet - num (pq d) (m + 1) * hA - den (pq d) (m + 1) * hB

/-! ### Converse: a solution at index `n` forces `x (n + 2) = x 1` -/

theorem cf_alg_X (s P Q P' Q' X η ε D : ℝ)
    (H1 : (s * Q - P) * X = P' - s * Q') (H2 : s * s = D) (H3 : P ^ 2 - D * Q ^ 2 = η)
    (H4 : η ^ 2 = 1) (H5 : P' * Q - Q' * P = -ε) (H6 : η * ε = 1) :
    X = -η * (P' * P - D * Q' * Q) + s := by
  linear_combination (-η * (s * Q + P)) * H1 - X * H4 - η * X * H3 +
    (η * X * Q ^ 2 + η * Q' * Q) * H2 + s * H6 - η * s * H5

theorem cf_alg_sign (s P Q η ε E D : ℝ) (hE : E = s * Q - P) (hsign : 0 < -ε * E)
    (hpos : 0 < P + s * Q) (H2 : s * s = D) (H3 : P ^ 2 - D * Q ^ 2 = η)
    (hη : η = 1 ∨ η = -1) (hε : ε = 1 ∨ ε = -1) : η * ε = 1 := by
  have key : η * ε = (-ε * E) * (P + s * Q) := by
    rw [hE, ← H3]; linear_combination ε * Q ^ 2 * H2
  have hp : 0 < η * ε := by rw [key]; exact mul_pos hsign hpos
  rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;> linarith

theorem cf_conv_core (s x0 X ε : ℝ) (a0 p1 q1 p0 q0 D : ℤ)
    (hx0 : x0 = a0 + s) (hs : s * s = D)
    (E : (x0 * q1 - p1) * X = -(x0 * q0 - p0))
    (hsign : 0 < -ε * (x0 * q1 - p1))
    (hdet : (p1 : ℝ) * q0 - p0 * q1 = ε)
    (hε : ε = 1 ∨ ε = -1)
    (hpos : 0 < (p1 : ℝ) - a0 * q1 + s * q1)
    (hη : (p1 - a0 * q1) ^ 2 - D * q1 ^ 2 = 1 ∨ (p1 - a0 * q1) ^ 2 - D * q1 ^ 2 = -1) :
    ∃ M : ℤ, X = M + s := by
  have hηR : ((p1 : ℝ) - a0 * q1) ^ 2 - D * q1 ^ 2 = 1 ∨
      ((p1 : ℝ) - a0 * q1) ^ 2 - D * q1 ^ 2 = -1 := by
    rcases hη with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have H6 := cf_alg_sign s ((p1 : ℝ) - a0 * q1) q1 (((p1 : ℝ) - a0 * q1) ^ 2 - D * q1 ^ 2) ε
    (x0 * q1 - p1) D (by rw [hx0]; ring) hsign hpos hs rfl hηR hε
  have H4 : (((p1 : ℝ) - a0 * q1) ^ 2 - D * q1 ^ 2) ^ 2 = 1 := by
    rcases hηR with h | h <;> rw [h] <;> norm_num
  have H1 : (s * q1 - ((p1 : ℝ) - a0 * q1)) * X = ((p0 : ℝ) - a0 * q0) - s * q0 := by
    rw [hx0] at E; linear_combination E
  have H5 : ((p0 : ℝ) - a0 * q0) * q1 - q0 * ((p1 : ℝ) - a0 * q1) = -ε := by
    linear_combination -hdet
  have hX := cf_alg_X s ((p1 : ℝ) - a0 * q1) q1 ((p0 : ℝ) - a0 * q0) q0 X
    (((p1 : ℝ) - a0 * q1) ^ 2 - D * q1 ^ 2) ε D H1 hs rfl H4 H5 H6
  refine ⟨-((p1 - a0 * q1) ^ 2 - D * q1 ^ 2) * ((p0 - a0 * q0) * (p1 - a0 * q1) - D * q0 * q1), ?_⟩
  push_cast
  linear_combination hX

theorem cf_converse (d : ℕ) (hd : 5 ≤ d) (hns : ¬ IsSquare d) (n : ℕ)
    (h : (num (pq d) n - ⌊Real.sqrt d⌋ * den (pq d) n) ^ 2 - d * den (pq d) n ^ 2 = 1 ∨
      (num (pq d) n - ⌊Real.sqrt d⌋ * den (pq d) n) ^ 2 - d * den (pq d) n ^ 2 = -1) :
    cq d (n + 2) = cq d 1 := by
  obtain ⟨ha2, hlt, hlt2, hs, hs2⟩ := cf_basic d hd hns
  have e0 : cq d 0 = ⌊Real.sqrt d⌋ + Real.sqrt d := rfl
  have hp0 : pq d 0 = 2 * ⌊Real.sqrt d⌋ := cf_pq0 d
  rcases n with _ | m
  · have hn0 : num (pq d) 0 = 2 * ⌊Real.sqrt d⌋ := hp0
    have hd0 : den (pq d) 0 = 1 := rfl
    rw [hn0, hd0] at h
    have h0 : (0 : ℝ) ≤ ⌊Real.sqrt d⌋ := by exact_mod_cast (by omega : (0 : ℤ) ≤ ⌊Real.sqrt d⌋)
    have hsq : (⌊Real.sqrt d⌋ : ℝ) ^ 2 < d := by
      nlinarith [mul_self_lt_mul_self h0 hlt]
    have hsqZ : ⌊Real.sqrt d⌋ ^ 2 < (d : ℤ) := by exact_mod_cast hsq
    have hdd : (d : ℤ) = ⌊Real.sqrt d⌋ ^ 2 + 1 := by
      rcases h with h | h
      · have h' : ⌊Real.sqrt d⌋ ^ 2 - (d : ℤ) = 1 := by linear_combination h
        linarith
      · linear_combination -h
    have hddR : (d : ℝ) = (⌊Real.sqrt d⌋ : ℝ) ^ 2 + 1 := by exact_mod_cast hdd
    have h10 : cq d 1 = cq d 0 := by
      show (Int.fract (cq d 0))⁻¹ = cq d 0
      rw [cf_fract0]
      apply inv_eq_of_mul_eq_one_right
      show (Real.sqrt d - ⌊Real.sqrt d⌋) * (⌊Real.sqrt d⌋ + Real.sqrt d) = 1
      linear_combination hs + hddR
    show (Int.fract (cq d 1))⁻¹ = cq d 1
    rw [h10]
    exact h10
  · have hp := cf_pos (pq d) (cf_pq_pos d hd hns) (m + 1)
    have hp1 : (1 : ℝ) ≤ num (pq d) (m + 1) := by exact_mod_cast hp.1
    have hq1 : (1 : ℝ) ≤ den (pq d) (m + 1) := by exact_mod_cast hp.2.1
    obtain ⟨M, hM⟩ := cf_conv_core (Real.sqrt d) (cq d 0) (cq d (m + 2)) ((-1 : ℝ) ^ m)
      ⌊Real.sqrt d⌋ (num (pq d) (m + 1)) (den (pq d) (m + 1)) (num (pq d) m) (den (pq d) m) d
      rfl (by push_cast; exact hs) (cf_err d hns m)
      (by convert cf_err_sign d hns (m + 1) using 1; ring)
      (by exact_mod_cast cf_det (pq d) m)
      (neg_one_pow_eq_or ℝ m)
      (by
        have := mul_pos (sub_pos.mpr hlt) (show (0 : ℝ) < den (pq d) (m + 1) by linarith)
        nlinarith)
      h
    show (Int.fract (cq d (m + 2)))⁻¹ = (Int.fract (cq d 0))⁻¹
    rw [hM, Int.fract_intCast_add, cf_fract0, ← Int.self_sub_floor]

theorem cf_shift_cq (d n : ℕ) (h : cq d (n + 2) = cq d 1) :
    ∀ j, cq d (n + 1 + (j + 1)) = cq d (j + 1)
  | 0 => h
  | j + 1 => by
    show (Int.fract (cq d (n + 1 + (j + 1))))⁻¹ = (Int.fract (cq d (j + 1)))⁻¹
    rw [cf_shift_cq d n h j]

theorem cf_period_le (d t n : ℕ) (ht : IsLeast {s : ℕ | 0 < s ∧ ∀ n, pq d (n + s) = pq d n} t)
    (h : ∀ j, pq d (n + 1 + (j + 1)) = pq d (j + 1)) : t ≤ n + 1 := by
  obtain ⟨⟨ht0, htp⟩, hmin⟩ := ht
  have hmem : n + 1 ∈ {s : ℕ | 0 < s ∧ ∀ n, pq d (n + s) = pq d n} := by
    show 0 < n + 1 ∧ ∀ k, pq d (k + (n + 1)) = pq d k
    refine ⟨Nat.succ_pos n, fun k => ?_⟩
    rcases k with _ | k
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have e1 : pq d (n + 1 + (t' + 1)) = pq d (n + 1) := htp (n + 1)
      have e2 : pq d (n + 1 + (t' + 1)) = pq d (t' + 1) := h t'
      have e3 : pq d (0 + (t' + 1)) = pq d 0 := htp 0
      rw [Nat.zero_add] at e3 ⊢
      exact e1.symm.trans (e2.trans e3)
    · rw [show k + 1 + (n + 1) = n + 1 + (k + 1) by omega]
      exact h k
  exact hmin hmem

/-! ### Legendre: every solution is a convergent -/

theorem cf_legendre (d : ℕ) (hd : 5 ≤ d) (hns : ¬ IsSquare d) (x y : ℤ) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (h : x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) :
    ∃ n, x + ⌊Real.sqrt d⌋ * y = num (pq d) n ∧ y = den (pq d) n := by
  obtain ⟨ha2, hlt, hlt2, hs, hs2⟩ := cf_basic d hd hns
  have hcop : IsCoprime x y := by
    rcases h with h | h
    · exact ⟨x, -(d * y), by linear_combination h⟩
    · exact ⟨-x, d * y, by linear_combination -h⟩
  have hcop2 : IsCoprime (x + ⌊Real.sqrt d⌋ * y) y := hcop.add_mul_right_left _
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, y = v := ⟨y.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hv : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hy
  have hxr : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hsv : 0 < Real.sqrt d * v := mul_pos (by linarith) (by linarith)
  have hsum : 0 < Real.sqrt d * v + x := by linarith
  have hw : |Real.sqrt d * v - x| * (Real.sqrt d * v + x) = 1 := by
    rw [← abs_of_pos hsum, ← abs_mul]
    have e : (Real.sqrt d * v - x) * (Real.sqrt d * v + x) =
        -(((x ^ 2 - d * (v : ℤ) ^ 2 : ℤ)) : ℝ) := by
      push_cast; linear_combination (v : ℝ) ^ 2 * hs
    rw [e, abs_neg]
    rcases h with h | h <;> rw [h] <;> simp
  have hw1 : |Real.sqrt d * v - x| = 1 / (Real.sqrt d * v + x) := by
    rw [eq_div_iff hsum.ne']; exact hw
  have hv0 : (v : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < v).ne'
  have hdiff : cq d 0 - ((x : ℝ) + ⌊Real.sqrt d⌋ * v) / v = (Real.sqrt d * v - x) / v := by
    show (⌊Real.sqrt d⌋ : ℝ) + Real.sqrt d - _ = _
    field_simp
    ring
  have hAss : Real.ContfracLegendre.Ass (cq d 0) (x + ⌊Real.sqrt d⌋ * v) v := by
    unfold Real.ContfracLegendre.Ass
    refine ⟨hcop2, fun hv1 => ?_, ?_⟩
    · have hv1' : (v : ℝ) = 1 := by exact_mod_cast hv1
      have e : cq d 0 - ((x + ⌊Real.sqrt d⌋ * v : ℤ) : ℝ) = Real.sqrt d * v - x := by
        show (⌊Real.sqrt d⌋ : ℝ) + Real.sqrt d - _ = _
        push_cast; rw [hv1']; ring
      rw [e]
      have h3 : |Real.sqrt d * v - x| < 1 / 2 := by
        rw [hw1]; apply one_div_lt_one_div_of_lt (by norm_num); nlinarith
      have := neg_abs_le (Real.sqrt d * v - x)
      linarith
    · push_cast
      rw [hdiff, abs_div, abs_of_pos (by linarith : (0 : ℝ) < v), hw1, div_div, inv_eq_one_div]
      have h2 : 2 * (v : ℝ) - 1 < Real.sqrt d * v + x := by nlinarith
      apply one_div_lt_one_div_of_lt
      · nlinarith
      · nlinarith [mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < v)]
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent' hAss
  rw [cf_conv d hd hns n 0] at hn
  have hf : (fun i => pq d (0 + i)) = pq d := by funext i; rw [Nat.zero_add]
  rw [hf] at hn
  have hpos := cf_pos (pq d) (cf_pq_pos d hd hns) n
  have hq0 : 0 < den (pq d) n := by have := hpos.2.1; omega
  have key := Rat.div_int_inj (a := x + ⌊Real.sqrt d⌋ * v) (b := (v : ℤ))
    (c := num (pq d) n) (d := den (pq d) n) (by omega) hq0
    (Int.isCoprime_iff_nat_coprime.mp hcop2)
    (Int.isCoprime_iff_nat_coprime.mp (cf_coprime (pq d) n))
    (by rw [Int.cast_natCast]; exact hn)
  exact ⟨n, key.1, key.2⟩

/-- Part A (continued fractions): the pair is a positive solution of `x^2 - d y^2 = ±1`
and is the smallest positive one in both coordinates. -/
theorem partA (d t : ℕ) (hd : 1 < d) (hsq : Squarefree d) (h4 : d % 4 = 1)
    (ht : IsLeast {s : ℕ | 0 < s ∧ ∀ n, pq d (n + s) = pq d n} t) :
    ∃ P Q : ℤ, P = num (pq d) (t - 1) - den (pq d) (t - 1) * ⌊Real.sqrt d⌋ ∧
      Q = den (pq d) (t - 1) ∧ 1 ≤ P ∧ 1 ≤ Q ∧
      (P ^ 2 - d * Q ^ 2 = 1 ∨ P ^ 2 - d * Q ^ 2 = -1) ∧
      ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) →
        P ≤ x ∧ Q ≤ y := by
  have hd5 : 5 ≤ d := by omega
  have hns : ¬ IsSquare d := by
    rintro ⟨r, hr⟩
    have h1 : IsUnit r := hsq r ⟨1, by rw [mul_one]; exact hr⟩
    rw [Nat.isUnit_iff] at h1
    subst h1
    omega
  have ht0 : 0 < t := ht.1.1
  have htp : ∀ n, pq d (n + t) = pq d n := ht.1.2
  have hx : cq d t = cq d 0 := cf_period_eq d hd5 hns t htp
  have hnorm := cf_norm_period d hd5 hns t ht0 hx
  have hapos := cf_pq_pos d hd5 hns
  have ha2 := (cf_basic d hd5 hns).1
  have hsub := cf_sub (pq d) (fun i => if i = 0 then ⌊Real.sqrt d⌋ else pq d i) ⌊Real.sqrt d⌋
    (by
      show (if (0 : ℕ) = 0 then ⌊Real.sqrt d⌋ else pq d 0) = pq d 0 - ⌊Real.sqrt d⌋
      rw [if_pos rfl, cf_pq0]; ring)
    (fun i => by simp)
  have hb'pos : ∀ i, 1 ≤ (fun i => if i = 0 then ⌊Real.sqrt d⌋ else pq d i) i := by
    intro i
    by_cases hi : i = 0
    · simp only [hi, if_pos]; omega
    · simp only [hi, if_neg, not_false_eq_true]; exact hapos i
  have hmono_r : Monotone (num (fun i => if i = 0 then ⌊Real.sqrt d⌋ else pq d i)) :=
    monotone_nat_of_le_succ (fun n => (cf_pos _ hb'pos n).2.2.1)
  have hmono_q : Monotone (den (pq d)) :=
    monotone_nat_of_le_succ (fun n => (cf_pos _ hapos n).2.2.2)
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have := (cf_pos _ hb'pos (t - 1)).1
    rw [(hsub (t - 1)).1] at this
    linarith
  · exact (cf_pos _ hapos (t - 1)).2.1
  · have e : num (pq d) (t - 1) - den (pq d) (t - 1) * ⌊Real.sqrt d⌋ =
        num (pq d) (t - 1) - ⌊Real.sqrt d⌋ * den (pq d) (t - 1) := by ring
    rw [e, hnorm]
    exact neg_one_pow_eq_or ℤ t
  · intro x y hx1 hy1 hxy
    obtain ⟨n, hn1, hn2⟩ := cf_legendre d hd5 hns x y hx1 hy1 hxy
    have hxn : x = num (pq d) n - ⌊Real.sqrt d⌋ * den (pq d) n := by rw [← hn2]; linarith
    have hconv := cf_converse d hd5 hns n (by rw [← hxn, ← hn2]; exact hxy)
    have hle : t ≤ n + 1 := cf_period_le d t n ht (fun j => by
      show ⌊cq d (n + 1 + (j + 1))⌋ = ⌊cq d (j + 1)⌋
      rw [cf_shift_cq d n hconv j])
    have hle' : t - 1 ≤ n := by omega
    constructor
    · have h1 := hmono_r hle'
      rw [(hsub (t - 1)).1, (hsub n).1] at h1
      linarith
    · rw [hn2]; exact hmono_q hle'


open Zsqrtd

lemma un_h0 (d : ℕ) : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d

lemma un_nonsq (d : ℕ) (hd : ¬ IsSquare d) : ∀ n : ℤ, (d : ℤ) ≠ n * n := by
  intro n h
  apply hd
  refine ⟨n.natAbs, ?_⟩
  zify
  rw [h, abs_mul_abs_self]

lemma un_two_le (d : ℕ) (hd : ¬ IsSquare d) : 2 ≤ d := by
  rcases Nat.lt_or_ge d 2 with h | h
  · exfalso
    interval_cases d
    · exact hd ⟨0, rfl⟩
    · exact hd ⟨1, rfl⟩
  · exact h

lemma un_ss (d : ℕ) : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)

lemma un_s_gt (d : ℕ) (hd : ¬ IsSquare d) : 1 < Real.sqrt d := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast un_two_le d hd
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

noncomputable def un_rho (d : ℕ) : ℤ√(d : ℤ) →+* ℝ := Zsqrtd.toReal (un_h0 d)

lemma un_rho_apply (d : ℕ) (z : ℤ√(d : ℤ)) :
    un_rho d z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt d := by
  simp [un_rho]

lemma un_rho_inj (d : ℕ) (hd : ¬ IsSquare d) : Function.Injective (un_rho d) :=
  Zsqrtd.toReal_injective (un_h0 d) (un_nonsq d hd)

lemma un_norm_unit (d : ℕ) (w : (ℤ√(d : ℤ))ˣ) :
    (w : ℤ√(d : ℤ)).re ^ 2 - d * (w : ℤ√(d : ℤ)).im ^ 2 = 1 ∨
      (w : ℤ√(d : ℤ)).re ^ 2 - d * (w : ℤ√(d : ℤ)).im ^ 2 = -1 := by
  have h := (Zsqrtd.norm_eq_one_iff (x := (w : ℤ√(d : ℤ)))).mpr w.isUnit
  rw [Int.natAbs_eq_iff, Zsqrtd.norm_def] at h
  rcases h with h | h
  · left; push_cast at h; linear_combination h
  · right; push_cast at h; linear_combination h

lemma un_key0 (d : ℕ) (hd : ¬ IsSquare d) (x y : ℤ)
    (hN : x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1)
    (hw : 1 < (x : ℝ) + y * Real.sqrt d) : 1 ≤ x ∧ 1 ≤ y := by
  have hs := un_ss d
  have hs1 := un_s_gt d hd
  have hb : -1 < (x : ℝ) - y * Real.sqrt d ∧ (x : ℝ) - y * Real.sqrt d < 1 := by
    rcases hN with h | h
    · have h1 : ((x ^ 2 - d * y ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast h
      push_cast at h1
      have h' : ((x : ℝ) + y * Real.sqrt d) * (x - y * Real.sqrt d) = 1 := by
        linear_combination h1 - (y : ℝ) ^ 2 * hs
      constructor <;> nlinarith
    · have h1 : ((x ^ 2 - d * y ^ 2 : ℤ) : ℝ) = -1 := by exact_mod_cast h
      push_cast at h1
      have h' : ((x : ℝ) + y * Real.sqrt d) * (x - y * Real.sqrt d) = -1 := by
        linear_combination h1 - (y : ℝ) ^ 2 * hs
      constructor <;> nlinarith
  obtain ⟨hb1, hb2⟩ := hb
  have hx : (0 : ℝ) < x := by linarith
  have hy : (0 : ℝ) < y := by
    by_contra hne
    have hne' := not_lt.mp hne
    nlinarith
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have hy' : (0 : ℤ) < y := by exact_mod_cast hy
  omega

lemma un_key (d : ℕ) (hd : ¬ IsSquare d) (P Q : ℤ)
    (hmin : ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) →
      P ≤ x ∧ Q ≤ y)
    (w : (ℤ√(d : ℤ))ˣ) (hw : 1 < un_rho d w) :
    (P : ℝ) + Q * Real.sqrt d ≤ un_rho d w := by
  have hN := un_norm_unit d w
  rw [un_rho_apply] at hw ⊢
  obtain ⟨hx, hy⟩ := un_key0 d hd _ _ hN hw
  obtain ⟨h1, h2⟩ := hmin _ _ hx hy hN
  have h1' : (P : ℝ) ≤ (w : ℤ√(d : ℤ)).re := by exact_mod_cast h1
  have h2' : (Q : ℝ) ≤ (w : ℤ√(d : ℤ)).im := by exact_mod_cast h2
  have hs1 := un_s_gt d hd
  nlinarith

lemma un_rho_ne (d : ℕ) (v : (ℤ√(d : ℤ))ˣ) : un_rho d v ≠ 0 := by
  intro h
  have : un_rho d v * un_rho d ((v⁻¹ : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma un_rho_zpow (d : ℕ) (E : (ℤ√(d : ℤ))ˣ) (n : ℤ) :
    un_rho d ((E ^ n : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = (un_rho d E) ^ n := by
  have hφ : ∀ z : (ℤ√(d : ℤ))ˣ,
      ((Units.map (un_rho d).toMonoidHom z : ℝˣ) : ℝ) = un_rho d z := fun z => rfl
  rw [← hφ, map_zpow, Units.val_zpow_eq_zpow_val, hφ]

lemma un_descent_pos (d : ℕ) (hd : ¬ IsSquare d) (P Q : ℤ) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hmin : ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) →
      P ≤ x ∧ Q ≤ y)
    (E : (ℤ√(d : ℤ))ˣ) (hE : (E : ℤ√(d : ℤ)) = ⟨P, Q⟩)
    (v : (ℤ√(d : ℤ))ˣ) (hv : 0 < un_rho d v) : ∃ k : ℤ, v = E ^ k := by
  have hεv : un_rho d E = P + Q * Real.sqrt d := by rw [hE, un_rho_apply]
  have hs1 := un_s_gt d hd
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hε1 : 1 < un_rho d E := by rw [hεv]; nlinarith
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hv hε1
  have ht : 0 < (un_rho d E) ^ k := zpow_pos (by linarith) k
  have hw : un_rho d ((v * E ^ (-k) : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) =
      un_rho d v / (un_rho d E) ^ k := by
    rw [Units.val_mul, map_mul, un_rho_zpow, zpow_neg, div_eq_mul_inv]
  have hw1 : 1 ≤ un_rho d ((v * E ^ (-k) : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) := by
    rw [hw, le_div_iff₀ ht]; linarith
  have hw2 : un_rho d ((v * E ^ (-k) : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) < un_rho d E := by
    rw [hw, div_lt_iff₀ ht, ← zpow_one_add₀ (by linarith), add_comm]; exact hk2
  have hw3 : un_rho d ((v * E ^ (-k) : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = 1 := by
    by_contra hne
    have := un_key d hd P Q hmin _ (lt_of_le_of_ne hw1 (Ne.symm hne))
    rw [← hεv] at this
    linarith
  have h1 : v * E ^ (-k) = 1 := by
    apply Units.ext
    apply un_rho_inj d hd
    rw [hw3, Units.val_one, map_one]
  refine ⟨k, ?_⟩
  rw [zpow_neg, mul_inv_eq_one] at h1
  exact h1

lemma un_descent (d : ℕ) (hd : ¬ IsSquare d) (P Q : ℤ) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hmin : ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) →
      P ≤ x ∧ Q ≤ y)
    (E : (ℤ√(d : ℤ))ˣ) (hE : (E : ℤ√(d : ℤ)) = ⟨P, Q⟩)
    (v : (ℤ√(d : ℤ))ˣ) : ∃ k : ℤ, v = E ^ k ∨ v = -E ^ k := by
  rcases lt_or_gt_of_ne (un_rho_ne d v) with h | h
  · have h' : 0 < un_rho d ((-v : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) := by
      rw [Units.val_neg, map_neg]; linarith
    obtain ⟨k, hk⟩ := un_descent_pos d hd P Q hP hQ hmin E hE (-v) h'
    exact ⟨k, Or.inr (neg_eq_iff_eq_neg.mp hk)⟩
  · obtain ⟨k, hk⟩ := un_descent_pos d hd P Q hP hQ hmin E hE v h
    exact ⟨k, Or.inl hk⟩

lemma un_prod (d : ℕ) (P Q : ℤ) :
    (⟨P, -Q⟩ : ℤ√(d : ℤ)) * ⟨P, Q⟩ = ((P ^ 2 - d * Q ^ 2 : ℤ) : ℤ√(d : ℤ)) := by
  ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring

theorem partB (d : ℕ) (hd : ¬ IsSquare d) (P Q : ℤ) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hN : P ^ 2 - d * Q ^ 2 = 1 ∨ P ^ 2 - d * Q ^ 2 = -1)
    (hmin : ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → (x ^ 2 - d * y ^ 2 = 1 ∨ x ^ 2 - d * y ^ 2 = -1) →
      P ≤ x ∧ Q ≤ y) :
    ∃ u : (ℤ√(d : ℤ))ˣ, (u : ℤ√(d : ℤ)) = ⟨P, -Q⟩ ∧
      ∀ v : (ℤ√(d : ℤ))ˣ, ∃ k : ℤ, v = u ^ k ∨ v = -u ^ k := by
  have h0 := un_prod d P Q
  rcases hN with h | h
  · rw [h, Int.cast_one] at h0
    let u : (ℤ√(d : ℤ))ˣ := ⟨⟨P, -Q⟩, ⟨P, Q⟩, h0, by rw [mul_comm]; exact h0⟩
    refine ⟨u, rfl, fun v => ?_⟩
    obtain ⟨k, hk⟩ := un_descent d hd P Q hP hQ hmin u⁻¹ rfl v
    refine ⟨-k, ?_⟩
    rw [inv_zpow'] at hk
    exact hk
  · rw [h, Int.cast_neg, Int.cast_one] at h0
    let u : (ℤ√(d : ℤ))ˣ := ⟨⟨P, -Q⟩, -⟨P, Q⟩, by rw [mul_neg, h0, neg_neg],
      by rw [neg_mul, mul_comm, h0, neg_neg]⟩
    refine ⟨u, rfl, fun v => ?_⟩
    have hE : ((-u⁻¹ : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = ⟨P, Q⟩ := by
      rw [Units.val_neg]
      exact neg_neg _
    obtain ⟨k, hk⟩ := un_descent d hd P Q hP hQ hmin (-u⁻¹) hE v
    refine ⟨-k, ?_⟩
    rcases Int.even_or_odd k with he | ho
    · rw [Even.neg_zpow he, inv_zpow'] at hk
      exact hk
    · rw [Odd.neg_zpow ho, inv_zpow', neg_neg] at hk
      exact hk.symm

end OMA394655

theorem OMA.solution : type_of% @OMA.S_mo_394655.main := by
  intro d t hd hsq h4 ht
  obtain ⟨P, Q, hP, hQ, hP1, hQ1, hN, hmin⟩ := OMA394655.partA d t hd hsq h4 ht
  have hns : ¬ IsSquare d := by
    rintro ⟨r, hr⟩
    have h1 : IsUnit r := hsq r ⟨1, by rw [mul_one]; exact hr⟩
    rw [Nat.isUnit_iff] at h1
    subst h1
    omega
  obtain ⟨u, hu, hall⟩ := OMA394655.partB d hns P Q hP1 hQ1 hN hmin
  refine ⟨u, ?_, hall⟩
  rw [hu, hP, hQ]

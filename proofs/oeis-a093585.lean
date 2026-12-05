import OMAStatements.S_oeis_a093585

-- Problem: A093585: Numerators of even raw moments in the distribution of a triangle picked at random from points on the circumference of a unit circl
-- Upstream: formal-conjectures statements/oeis-a093585.lean:0 (declaration OMA.S_oeis_a093585.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.



namespace OMA.A093585

open OMA.S_oeis_a093585

/-! ### Dixon's identity -/

noncomputable def P (n j : ℝ) : ℝ :=
  -2*(n + 1)^2*(2*n + 1)*(56*n^2 + 80*n + 29) + 3*(n + 1)*(4*n + 3)*(52*n^2 + 70*n + 23)/2 * j
  + (-3*(116*n^3 + 264*n^2 + 198*n + 49)/2) * j^2 + 3*(3*n + 2)*(5*n + 4) * j^3
  + (-3*(3*n + 2)/2) * j^4

noncomputable def U (n j : ℕ) : ℝ := if j = 0 then 0 else ((2 * n + 1).choose (j - 1) : ℝ)

noncomputable def G (n j : ℕ) : ℝ := (-1) ^ j * U n j ^ 3 * P n j

lemma wz (n j : ℕ) :
    ((n : ℝ) + 1) ^ 2 * (2 * n + 1) ^ 3 * ((-1) ^ j * ((2 * (n + 1)).choose j : ℝ) ^ 3)
      + 3 * (3 * n + 1) * (3 * n + 2) * (2 * n + 1) ^ 3 * ((-1) ^ j * ((2 * n).choose j : ℝ) ^ 3)
      = G n (j + 1) - G n j := by
  cases j with
  | zero =>
    simp only [G, U, P, Nat.choose_zero_right]
    norm_num
    ring
  | succ m =>
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((2 * n + 1).choose m : ℝ) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ((2 * n + 1).choose (m + 1) : ℝ) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((2 * n).choose (m + 1) : ℝ) := ⟨_, rfl⟩
    have h1 : ((2 * (n + 1)).choose (m + 1) : ℝ) = u + v := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.choose_succ_succ, hu, hv]
      push_cast; rfl
    have h2 : ((m : ℝ) + 1) * v = (2 * n + 1 - m) * u := by
      have h := Nat.choose_succ_right_eq (2 * n + 1) m
      rcases Nat.lt_or_ge (2 * n + 1) m with hc | hc
      · rw [hu, hv, Nat.choose_eq_zero_of_lt hc, Nat.choose_eq_zero_of_lt (by omega)]; simp
      · have h' : (((2 * n + 1).choose (m + 1) * (m + 1) : ℕ) : ℝ)
            = (((2 * n + 1).choose m * (2 * n + 1 - m) : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc] at h'
        push_cast at h'
        rw [hu, hv]; linarith
    have h3 : (2 * (n : ℝ) + 1) * w = (2 * n - m) * v := by
      rcases Nat.lt_or_ge (2 * n) m with hc | hc
      · rw [hw, hv, Nat.choose_eq_zero_of_lt (by omega : 2 * n < m + 1),
          Nat.choose_eq_zero_of_lt (by omega)]; simp
      · have h := Nat.choose_mul_succ_eq (2 * n) (m + 1)
        have h' : (((2 * n).choose (m + 1) * (2 * n + 1) : ℕ) : ℝ)
            = (((2 * n + 1).choose (m + 1) * (2 * n + 1 - (m + 1)) : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h'
        push_cast at h'
        rw [hw, hv]; linarith
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hv' : v = (2 * n + 1 - m) * u / (m + 1) := by
      field_simp; linarith
    have hG1 : G n (m + 1 + 1) = (-1) ^ (m + 1 + 1) * v ^ 3 * P n ((m : ℝ) + 1 + 1) := by
      simp [G, U, hv]
    have hG2 : G n (m + 1) = (-1) ^ (m + 1) * u ^ 3 * P n ((m : ℝ) + 1) := by
      simp [G, U, hu]
    rw [h1, hG1, hG2, ← hw]
    have e1 : (2 * (n : ℝ) + 1) ^ 3 * ((-1) ^ (m + 1) * w ^ 3)
        = (-1) ^ (m + 1) * ((2 * n - m) * v) ^ 3 := by rw [← h3]; ring
    have e2 : 3 * (3 * (n : ℝ) + 1) * (3 * n + 2) * (2 * n + 1) ^ 3 * ((-1) ^ (m + 1) * w ^ 3)
        = 3 * (3 * n + 1) * (3 * n + 2) * ((-1) ^ (m + 1) * ((2 * n - m) * v) ^ 3) := by
      rw [← e1]; ring
    rw [e2, pow_succ (-1 : ℝ) (m + 1)]
    have key : ((n : ℝ) + 1) ^ 2 * (2 * n + 1) ^ 3 * (u + v) ^ 3
        + 3 * (3 * n + 1) * (3 * n + 2) * ((2 * n - m) * v) ^ 3
        + v ^ 3 * P n ((m : ℝ) + 1 + 1) + u ^ 3 * P n ((m : ℝ) + 1) = 0 := by
      rw [hv']
      unfold P
      field_simp
      ring
    linear_combination (-1) ^ (m + 1) * key

noncomputable def D (n : ℕ) : ℝ := ∑ j ∈ Finset.range (2 * n + 1), (-1) ^ j * ((2 * n).choose j : ℝ) ^ 3

lemma D_rec (n : ℕ) : ((n : ℝ) + 1) ^ 2 * D (n + 1) = -(3 * (3 * n + 1) * (3 * n + 2)) * D n := by
  have hD : D n = ∑ j ∈ Finset.range (2 * n + 3), (-1) ^ j * ((2 * n).choose j : ℝ) ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : 2 * n < 2 * n + 2),
      Nat.choose_eq_zero_of_lt (by omega : 2 * n < 2 * n + 1)]
    simp [D]
  have hs := Finset.sum_congr (rfl : Finset.range (2 * n + 3) = Finset.range (2 * n + 3))
    (fun j _ => wz n j)
  rw [Finset.sum_range_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hD] at hs
  have hD' : D (n + 1) = ∑ j ∈ Finset.range (2 * n + 3), (-1) ^ j * ((2 * (n + 1)).choose j : ℝ) ^ 3 := by
    unfold D; rfl
  rw [← hD'] at hs
  have g0 : G n 0 = 0 := by simp [G, U]
  have g1 : G n (2 * n + 3) = 0 := by
    simp [G, U, Nat.choose_eq_zero_of_lt (by omega : 2 * n + 1 < 2 * n + 2)]
  rw [g0, g1] at hs
  have hpos : (2 * (n : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  linear_combination hs

lemma dixon (n : ℕ) : D n = (-1) ^ n * ((3 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 3 := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    have h := D_rec n
    rw [ih] at h
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, Nat.factorial_succ (3 * n + 2),
      Nat.factorial_succ (3 * n + 1), Nat.factorial_succ (3 * n), Nat.factorial_succ n]
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [h]
    field_simp
    ring

/-! ### The Gamma side -/

lemma gamma_side (n : ℕ) :
    Real.sqrt 3 * Real.Gamma (n + 2 / 3) * Real.Gamma (n + 1 / 3) * (27 / 16 : ℝ) ^ n /
      (2 * Real.pi * ((n.factorial : ℝ)) ^ 2) =
    ((3 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 3 / 16 ^ n := by
  induction n with
  | zero =>
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
      Real.sin_pi_div_three] at h
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hp := Real.pi_ne_zero
    have h' : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.sqrt 3 = 2 * Real.pi := by
      rw [h]; field_simp
    simp only [Nat.cast_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_zero,
      one_pow, mul_one, div_one]
    rw [div_eq_one_iff_eq (by positivity)]
    linarith
  | succ n ih =>
    have g1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 2 / 3) = (n + 2 / 3) * Real.Gamma (n + 2 / 3) := by
      rw [← Real.Gamma_add_one (by positivity)]; push_cast; ring_nf
    have g2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 3) = (n + 1 / 3) * Real.Gamma (n + 1 / 3) := by
      rw [← Real.Gamma_add_one (by positivity)]; push_cast; ring_nf
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hp := Real.pi_ne_zero
    rw [g1, g2]
    have e : Real.sqrt 3 * ((n + 2 / 3) * Real.Gamma (n + 2 / 3)) * ((n + 1 / 3) * Real.Gamma (n + 1 / 3)) *
        (27 / 16 : ℝ) ^ (n + 1) / (2 * Real.pi * (((n + 1).factorial : ℝ)) ^ 2) =
        (Real.sqrt 3 * Real.Gamma (n + 2 / 3) * Real.Gamma (n + 1 / 3) * (27 / 16 : ℝ) ^ n /
      (2 * Real.pi * ((n.factorial : ℝ)) ^ 2)) * ((n + 2 / 3) * (n + 1 / 3) * (27 / 16) / (n + 1) ^ 2) := by
      rw [Nat.factorial_succ n, pow_succ]; push_cast; field_simp
    rw [e, ih]
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, Nat.factorial_succ (3 * n + 2),
      Nat.factorial_succ (3 * n + 1), Nat.factorial_succ (3 * n), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

end OMA.A093585

namespace OMA.A093585

/-! ### The integral side -/

noncomputable def E (m : ℤ) (x : ℝ) : ℂ := Complex.exp ((m : ℂ) * Complex.I * x)

lemma E_cont (m : ℤ) : Continuous (E m) := by unfold E; fun_prop

lemma E_int (m : ℤ) : ∫ x in (0 : ℝ)..2 * Real.pi, E m x = if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [E]
  · have hc : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    unfold E
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨m, by push_cast; ring⟩
    rw [h1]; simp

lemma trip {ι : Type} (T : Finset ι) (w : ι → ℂ) (α β γ : ι → ℤ) :
    ∫ a in (0 : ℝ)..2 * Real.pi, ∫ b in (0 : ℝ)..2 * Real.pi, ∫ c in (0 : ℝ)..2 * Real.pi,
      ∑ p ∈ T, w p * (E (α p) a * (E (β p) b * E (γ p) c)) =
    ∑ p ∈ T, w p * ((if α p = 0 then 2 * (Real.pi : ℂ) else 0) *
      ((if β p = 0 then 2 * (Real.pi : ℂ) else 0) * (if γ p = 0 then 2 * (Real.pi : ℂ) else 0))) := by
  have h1 : ∀ a b : ℝ, ∫ c in (0 : ℝ)..2 * Real.pi,
      ∑ p ∈ T, w p * (E (α p) a * (E (β p) b * E (γ p) c)) =
      ∑ p ∈ T, w p * (E (α p) a * (E (β p) b * (if γ p = 0 then 2 * (Real.pi : ℂ) else 0))) := by
    intro a b
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, E_int]
    · intro p _
      have := E_cont (γ p)
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : ∀ a : ℝ, ∫ b in (0 : ℝ)..2 * Real.pi,
      ∑ p ∈ T, w p * (E (α p) a * (E (β p) b * (if γ p = 0 then 2 * (Real.pi : ℂ) else 0))) =
      ∑ p ∈ T, w p * (E (α p) a * ((if β p = 0 then 2 * (Real.pi : ℂ) else 0) *
        (if γ p = 0 then 2 * (Real.pi : ℂ) else 0))) := by
    intro a
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, E_int]
    · intro p _
      have := E_cont (β p)
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [h1, h2]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, E_int]
  · intro p _
    have := E_cont (α p)
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma sin_pow (n : ℕ) (x : ℝ) : (((2 * Real.sin (x / 2)) ^ (2 * n) : ℝ) : ℂ) =
    (-1) ^ n * ∑ j ∈ Finset.range (2 * n + 1), (-1) ^ j * ((2 * n).choose j : ℂ) * E ((j : ℤ) - n) x := by
  have hs : ((2 * Real.sin (x / 2) : ℝ) : ℂ) * Complex.I =
      Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) + - Complex.exp (-((x / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [Complex.sin]
    ring_nf
    rw [Complex.I_sq]; ring
  have h := congrArg (fun z => z ^ (2 * n)) hs
  simp only [add_pow] at h
  rw [mul_pow, pow_mul Complex.I, Complex.I_sq] at h
  have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h' : (((2 * Real.sin (x / 2)) ^ (2 * n) : ℝ) : ℂ) =
      (-1) ^ n * (((2 * Real.sin (x / 2) : ℝ) : ℂ) ^ (2 * n) * (-1) ^ n) := by
    rw [Complex.ofReal_pow]
    linear_combination (-(((2 * Real.sin (x / 2) : ℝ) : ℂ) ^ (2 * n))) * hsq
  rw [h', h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * n := by simpa [Nat.lt_succ_iff] using hj
  rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hpar : (-1 : ℂ) ^ (2 * n - j) = (-1) ^ j := by
    have : (-1 : ℂ) ^ (2 * n - j) * (-1) ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hj', pow_mul]; norm_num
    have hjj : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((-1) ^ j) * this - (-1) ^ (2 * n - j) * hjj
  rw [hpar]
  have hexp : Complex.exp ((j : ℂ) * (((x / 2 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((2 * n - j : ℕ) : ℂ) * (-((x / 2 : ℝ) : ℂ) * Complex.I)) = E ((j : ℤ) - n) x := by
    rw [← Complex.exp_add, E, Nat.cast_sub hj']
    congr 1
    push_cast; ring
  rw [← hexp]; ring

open OMA.S_oeis_a093585

lemma area_pow (n : ℕ) (a b c : ℝ) : area a b c ^ (2 * n) =
    (1 / 16) ^ n * ((2 * Real.sin ((b - a) / 2)) ^ (2 * n) * (2 * Real.sin ((c - b) / 2)) ^ (2 * n) *
      (2 * Real.sin ((a - c) / 2)) ^ (2 * n)) := by
  have hid : Real.sin (b - a) + Real.sin (c - b) + Real.sin (a - c) =
      -4 * (Real.sin ((b - a) / 2) * Real.sin ((c - b) / 2) * Real.sin ((a - c) / 2)) := by
    obtain ⟨x, hx⟩ : ∃ x, x = (b - a) / 2 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = (c - b) / 2 := ⟨_, rfl⟩
    rw [← hx, ← hy, show b - a = 2 * x by rw [hx]; ring, show c - b = 2 * y by rw [hy]; ring,
      show (a - c) / 2 = -(x + y) by rw [hx, hy]; ring,
      show a - c = -(2 * (x + y)) by rw [hx, hy]; ring]
    rw [Real.sin_neg, Real.sin_neg, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
      Real.sin_add, Real.cos_add]
    have h1 := Real.sin_sq_add_cos_sq x
    have h2 := Real.sin_sq_add_cos_sq y
    linear_combination (-2 * Real.sin y * Real.cos y) * h1 + (-2 * Real.sin x * Real.cos x) * h2
  unfold area
  rw [hid, div_pow, pow_mul, sq_abs, pow_mul, pow_mul, pow_mul, pow_mul, ← div_pow, ← mul_pow,
    ← mul_pow, ← mul_pow]
  congr 1
  ring

lemma E_mul3 (k l m : ℤ) (a b c : ℝ) :
    E k (b - a) * E l (c - b) * E m (a - c) = E (m - k) a * (E (k - l) b * E (l - m) c) := by
  unfold E
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast; ring

lemma moment_eq (n : ℕ) : moment (2 * n) = (1 / 16) ^ n * ((-1) ^ n * D n) := by
  set R := Finset.range (2 * n + 1) with hR
  have hpt : ∀ a b c : ℝ, ((area a b c ^ (2 * n) : ℝ) : ℂ) =
      ∑ p ∈ R ×ˢ (R ×ˢ R), ((1 / 16) ^ n * (-1) ^ n * ((-1) ^ p.1 * ((2 * n).choose p.1 : ℂ)) *
        ((-1) ^ p.2.1 * ((2 * n).choose p.2.1 : ℂ)) * ((-1) ^ p.2.2 * ((2 * n).choose p.2.2 : ℂ))) *
        (E ((p.2.2 : ℤ) - p.1) a * (E ((p.1 : ℤ) - p.2.1) b * E ((p.2.1 : ℤ) - p.2.2) c)) := by
    intro a b c
    rw [area_pow, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, sin_pow, sin_pow, sin_pow]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [show ∀ X Y Z W : ℂ, W * ((-1) ^ n * X * ((-1) ^ n * Y) * ((-1) ^ n * Z)) =
      W * (-1) ^ n * (X * Y * Z) from fun X Y Z W => by linear_combination (W * (-1) ^ n * X * Y * Z) * hsq]
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 := E_mul3 ((i : ℤ) - n) ((j : ℤ) - n) ((k : ℤ) - n) a b c
    rw [show (k : ℤ) - n - (i - n) = k - i by ring, show (i : ℤ) - n - (j - n) = i - j by ring,
      show (j : ℤ) - n - (k - n) = j - k by ring] at h3
    simp only [← h3]
    push_cast
    ring
  have hC : ((moment (2 * n) : ℝ) : ℂ) = (((1 / 16) ^ n * ((-1) ^ n * D n) : ℝ) : ℂ) := by
    unfold moment
    rw [Complex.ofReal_mul]
    simp only [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [trip]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hin : ∀ i ∈ R, (∑ j ∈ R, ∑ k ∈ R,
        ((1 / 16) ^ n * (-1) ^ n * ((-1) ^ i * ((2 * n).choose i : ℂ)) *
        ((-1) ^ j * ((2 * n).choose j : ℂ)) * ((-1) ^ k * ((2 * n).choose k : ℂ))) *
        ((if (k : ℤ) - i = 0 then 2 * (Real.pi : ℂ) else 0) *
        ((if (i : ℤ) - j = 0 then 2 * (Real.pi : ℂ) else 0) *
          (if (j : ℤ) - k = 0 then 2 * (Real.pi : ℂ) else 0)))) =
        (2 * (Real.pi : ℂ)) ^ 3 * ((1 / 16) ^ n * (-1) ^ n) * ((-1) ^ i * ((2 * n).choose i : ℂ) ^ 3) := by
      intro i hi
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · have hii : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
        simp only [sub_self, if_true]
        linear_combination ((2 * (Real.pi : ℂ)) ^ 3 * ((1 / 16) ^ n * (-1) ^ n) *
          ((-1) ^ i * ((2 * n).choose i : ℂ) ^ 3)) * hii
      · intro k _ hk
        rw [if_neg (by omega : ¬ ((k : ℤ) - i = 0))]; simp
      · intro h; exact absurd hi h
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg (by omega : ¬ ((i : ℤ) - j = 0))]; simp
      · intro h; exact absurd hi h
    rw [Finset.sum_congr rfl hin, ← Finset.mul_sum]
    unfold D
    push_cast
    rw [← hR]
    field_simp
  exact_mod_cast hC

end OMA.A093585

theorem OMA.solution : type_of% @OMA.S_oeis_a093585.main := by
  intro n
  rw [OMA.A093585.gamma_side, OMA.A093585.moment_eq, OMA.A093585.dixon]
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [div_pow, one_pow]
  field_simp
  linear_combination hsq

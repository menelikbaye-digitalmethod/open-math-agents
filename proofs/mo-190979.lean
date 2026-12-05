import OMAStatements.S_mo_190979

open Real OMA.S_mo_190979 intervalIntegral

/-- The family `1 + a cos(2πx) + (1/2 - a) cos(4πx)`. -/
private noncomputable def F (a x : ℝ) : ℝ :=
  1 + a * Real.cos (2 * π * x) + (1 / 2 - a) * Real.cos (4 * π * x)

private theorem F_pos {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) (x : ℝ) : 0 < F a x := by
  have := mul_nonneg h0 (by linarith [neg_one_le_cos (2 * π * x)] : 0 ≤ Real.cos (2 * π * x) + 1)
  have := mul_nonneg (by linarith : 0 ≤ 1 / 2 - a)
    (by linarith [neg_one_le_cos (4 * π * x)] : 0 ≤ Real.cos (4 * π * x) + 1)
  unfold F; nlinarith

private theorem hci {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable g MeasureTheory.volume (-1 / 2) (1 / 2) := hg.intervalIntegrable _ _

private theorem int_cos {c : ℝ} (hc : c ≠ 0) (hs : Real.sin (c / 2) = 0) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.cos (c * x) = 0 := by
  rw [integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
  rw [show c * (1 / 2) = c / 2 by ring, show c * (-1 / 2) = -(c / 2) by ring, sin_neg, hs]
  simp

private theorem int_c1 : ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.cos (2 * π * x) = 0 :=
  int_cos (by positivity) (by rw [show 2 * π / 2 = π by ring, sin_pi])

private theorem int_c2 : ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.cos (4 * π * x) = 0 :=
  int_cos (by positivity) (by rw [show 4 * π / 2 = 2 * π by ring, sin_two_pi])

private theorem int_odd {h : ℝ → ℝ} (hh : ∀ x, h (-x) = -h x) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), h x = 0 := by
  have := integral_comp_neg (a := (-1 / 2 : ℝ)) (b := 1 / 2) h
  simp only [hh, integral_neg] at this
  norm_num at this
  linarith

private theorem F_per (a : ℝ) : Function.Periodic (F a) 1 := fun x => by
  simp only [F]
  rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring,
    show 4 * π * (x + 1) = 4 * π * x + 2 * π + 2 * π by ring]
  simp only [cos_add_two_pi]

private theorem F_cont (a : ℝ) : Continuous (F a) := by unfold F; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_190979.main := by
  intro H
  -- Step 1: a parameter `t ∈ (0, 1/2)` killing the `cos(4πx)` mode of `log (F t)`.
  let p : ℝ → ℝ := fun t => max 0 (min t (1 / 2))
  have hp0 : ∀ t, 0 ≤ p t := fun t => le_max_left _ _
  have hp1 : ∀ t, p t ≤ 1 / 2 := fun t => max_le (by norm_num) (min_le_right _ _)
  let G : ℝ → ℝ := fun t =>
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.log (F (p t) x) * Real.cos (4 * π * x)
  have hG : Continuous G := continuous_parametric_intervalIntegral_of_continuous' (by
    have : Continuous fun q : ℝ × ℝ => F (p q.1) q.2 := by simp only [F, p]; fun_prop
    exact (this.log fun q => (F_pos (hp0 q.1) (hp1 q.1) q.2).ne').mul (by fun_prop)) _ _
  have hLc : ∀ a, 0 ≤ a → a ≤ 1 / 2 → Continuous fun x => Real.log (F a x) := fun a h0 h1 =>
    (F_cont a).log fun x => (F_pos h0 h1 x).ne'
  have hG0 : 0 < G 0 := by
    have hp : p 0 = 0 := by simp [p]
    show 0 < ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.log (F (p 0) x) * Real.cos (4 * π * x)
    rw [hp]
    have := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := -1 / 2) (b := 1 / 2)
      (f := fun _ => (0 : ℝ))
      (g := fun x => Real.log (F 0 x) * Real.cos (4 * π * x)) (by norm_num) continuousOn_const
      (((hLc 0 le_rfl (by norm_num)).mul (by fun_prop)).continuousOn) (fun x _ => by
        show 0 ≤ Real.log (F 0 x) * Real.cos (4 * π * x)
        rcases le_total 0 (Real.cos (4 * π * x)) with hs | hs
        · exact mul_nonneg (Real.log_nonneg (by unfold F; linarith)) hs
        · exact mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos (F_pos le_rfl (by norm_num) x).le
            (by unfold F; linarith)) hs)
      ⟨0, by norm_num, by
        show 0 < Real.log (F 0 0) * Real.cos (4 * π * 0)
        simp only [F, mul_zero, cos_zero]; norm_num; exact Real.log_pos (by norm_num)⟩
    simpa using this
  have hG1 : G (1 / 2) < 0 := by
    have hp : p (1 / 2) = 1 / 2 := by norm_num [p]
    show ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.log (F (p (1 / 2)) x) * Real.cos (4 * π * x) < 0
    rw [hp]
    set K : ℝ → ℝ := fun x => Real.log (F (1 / 2) x) * Real.cos (4 * π * x) with hK
    have hKc : Continuous K := (hLc _ (by norm_num) le_rfl).mul (by fun_prop)
    have hKp : Function.Periodic K 1 := fun x => by
      simp only [hK, F_per (1 / 2) x]
      rw [show 4 * π * (x + 1) = 4 * π * x + 2 * π + 2 * π by ring]; simp only [cos_add_two_pi]
    have hshift : ∫ x in (-1 / 2 : ℝ)..(1 / 2), K (x + 1 / 2) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), K x := by
      rw [integral_comp_add_right, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by norm_num, hKp.intervalIntegral_add_eq 0 (-1 / 2),
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have hsum : ∀ x, K x + K (x + 1 / 2) =
        Real.log ((7 - Real.cos (4 * π * x)) / 8) * Real.cos (4 * π * x) := fun x => by
      simp only [hK, F]
      rw [show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring,
        show 4 * π * (x + 1 / 2) = 4 * π * x + 2 * π by ring, cos_add_pi, cos_add_two_pi]
      have h1 := neg_one_le_cos (2 * π * x)
      have h2 := cos_le_one (2 * π * x)
      rw [← add_mul, ← Real.log_mul (by nlinarith) (by nlinarith)]
      congr 2
      have := cos_sq (2 * π * x)
      rw [show 2 * (2 * π * x) = 4 * π * x by ring] at this
      nlinarith
    have hlt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := -1 / 2) (b := 1 / 2)
      (f := fun x => Real.log ((7 - Real.cos (4 * π * x)) / 8) * Real.cos (4 * π * x))
      (g := fun x => Real.log (7 / 8) * Real.cos (4 * π * x)) (by norm_num)
      (Continuous.continuousOn (((Continuous.log (f := fun x => (7 - Real.cos (4 * π * x)) / 8)
        (by fun_prop) fun x => (div_pos (by linarith [cos_le_one (4 * π * x)])
          (by norm_num)).ne')).mul (by fun_prop)))
      (by fun_prop) (fun x _ => by
        have h1 := neg_one_le_cos (4 * π * x)
        have h2 := cos_le_one (4 * π * x)
        rcases le_total 0 (Real.cos (4 * π * x)) with hs | hs
        · exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hs
        · exact mul_le_mul_of_nonpos_right (Real.log_le_log (by norm_num) (by linarith)) hs)
      ⟨0, by norm_num, by
        simp only [mul_zero, cos_zero, mul_one]; exact Real.log_lt_log (by norm_num) (by norm_num)⟩
    rw [integral_const_mul, int_c2, mul_zero, ← integral_congr (fun x _ => hsum x),
      integral_add (f := K) (g := fun x => K (x + 1 / 2)) (hKc.intervalIntegrable _ _)
        ((hKc.comp (continuous_add_const _)).intervalIntegrable _ _),
      hshift] at hlt
    linarith
  obtain ⟨t, ht, hGt⟩ : (0 : ℝ) ∈ G '' Set.Icc 0 (1 / 2) :=
    intermediate_value_Icc' (by norm_num) hG.continuousOn ⟨hG1.le, hG0.le⟩
  have hpt : p t = t := by simp only [p]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  have ht1 : t < 1 / 2 := lt_of_le_of_ne ht.2 (by rintro rfl; linarith)
  simp only [G, hpt] at hGt
  -- Step 2: `f = F t` solves the equation.
  set L : ℝ → ℝ := fun y => Real.log (F t y) with hL
  have hLc' : Continuous L := hLc t ht0.le ht1.le
  have hLe : ∀ y, L (-y) = L y := fun y => by simp only [hL, F, mul_neg, cos_neg]
  have hFt := F_cont t
  obtain ⟨α₀, hα⟩ : ∃ a, (∫ y in (-1 / 2 : ℝ)..(1 / 2), L y) = a := ⟨_, rfl⟩
  obtain ⟨C₁, hC⟩ : ∃ a, (∫ y in (-1 / 2 : ℝ)..(1 / 2), L y * Real.cos (2 * π * y)) = a :=
    ⟨_, rfl⟩
  have hα₀ : α₀ < 0 := by
    rw [← hα]
    have hlt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := -1 / 2) (b := 1 / 2)
      (f := L)
      (g := fun x => t * Real.cos (2 * π * x) + (1 / 2 - t) * Real.cos (4 * π * x)) (by norm_num)
      hLc'.continuousOn (by fun_prop)
      (fun x _ => by
        have := Real.log_le_sub_one_of_pos (F_pos ht0.le ht1.le x)
        simp only [hL, F] at this ⊢; linarith)
      ⟨0, by norm_num, by
        have := Real.log_lt_sub_one_of_pos (F_pos ht0.le ht1.le 0)
          (by simp only [F, mul_zero, cos_zero]; ring_nf; norm_num)
        simp only [hL, F] at this ⊢; linarith⟩
    rw [integral_add (hci (by fun_prop)) (hci (by fun_prop)), integral_const_mul,
      integral_const_mul, int_c1, int_c2, mul_zero, mul_zero, add_zero] at hlt
    exact hlt
  have hodd : ∀ c : ℝ, ∫ y in (-1 / 2 : ℝ)..(1 / 2), L y * Real.sin (c * y) = 0 := fun c =>
    int_odd fun y => by rw [hLe, mul_neg, sin_neg, mul_neg]
  have hconv : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      circConv (F t) L x = α₀ + t * C₁ / √2 * φ₁ x := fun x _ => by
    have hexp : ∀ y, F t (x - y) * L y = L y + t * Real.cos (2 * π * x) *
        (L y * Real.cos (2 * π * y)) + t * Real.sin (2 * π * x) * (L y * Real.sin (2 * π * y)) +
        (1 / 2 - t) * Real.cos (4 * π * x) * (L y * Real.cos (4 * π * y)) +
        (1 / 2 - t) * Real.sin (4 * π * x) * (L y * Real.sin (4 * π * y)) := fun y => by
      simp only [F]; rw [mul_sub, mul_sub, cos_sub, cos_sub]; ring
    simp only [circConv, φ₁, hexp]
    rw [integral_add (hci (by fun_prop)) (hci (by fun_prop)),
      integral_add (hci (by fun_prop)) (hci (by fun_prop)),
      integral_add (hci (by fun_prop)) (hci (by fun_prop)),
      integral_add (hci (by fun_prop)) (hci (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hodd, hodd, hGt, hα, hC]
    field_simp
    ring
  -- Step 3: `F t` has neither of the two conjectured forms.
  have hc3 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have hc4 : Real.cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; norm_num
  have m : ∀ x : ℝ, -1 / 2 ≤ x → x ≤ 1 / 2 → x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    fun x h1 h2 => ⟨h1, h2⟩
  rcases H α₀ _ hα₀.ne (F t) hFt (F_per t) (fun x => by simp only [F, mul_neg, cos_neg])
    (F_pos ht0.le ht1.le) hconv with ⟨β₀, β₁, hb⟩ | ⟨γ₀, γ₁, hg⟩
  · have e0 := hb 0 (m _ (by norm_num) (by norm_num))
    have e1 := hb (1 / 2) (m _ (by norm_num) (by norm_num))
    have e2 := hb (1 / 4) (m _ (by norm_num) (by norm_num))
    simp only [F, φ₁, mul_zero, cos_zero] at e0
    simp only [F, φ₁, show 2 * π * (1 / 2) = π by ring, show 4 * π * (1 / 2) = 2 * π by ring,
      cos_pi, cos_two_pi] at e1
    simp only [F, φ₁, show 2 * π * (1 / 4) = π / 2 by ring, show 4 * π * (1 / 4) = π by ring,
      cos_pi, cos_pi_div_two] at e2
    linarith
  · have e0 := hg 0 (m _ (by norm_num) (by norm_num))
    have e1 := hg (1 / 6) (m _ (by norm_num) (by norm_num))
    have e2 := hg (1 / 4) (m _ (by norm_num) (by norm_num))
    have e3 := hg (1 / 3) (m _ (by norm_num) (by norm_num))
    set u := γ₁ * √2 / 2
    simp only [F, φ₁, mul_zero, cos_zero, show γ₁ * (√2 * 1) = u + u by ring, exp_add] at e0
    simp only [F, φ₁, show 2 * π * (1 / 6) = π / 3 by ring,
      show 4 * π * (1 / 6) = 2 * π / 3 by ring,
      cos_pi_div_three, hc3, show γ₁ * (√2 * (1 / 2)) = u by ring] at e1
    simp only [F, φ₁, show 2 * π * (1 / 4) = π / 2 by ring, show 4 * π * (1 / 4) = π by ring,
      cos_pi, cos_pi_div_two, mul_zero, exp_zero] at e2
    simp only [F, φ₁, show 2 * π * (1 / 3) = 2 * π / 3 by ring,
      show 4 * π * (1 / 3) = 4 * π / 3 by ring,
      hc3, hc4, show γ₁ * (√2 * (-1 / 2)) = -u by ring, exp_neg] at e3
    set r := Real.exp u
    have hr : 0 < r := Real.exp_pos u
    have e3' : (1 + t * (-1 / 2) + (1 / 2 - t) * (-1 / 2)) * r = γ₀ := by
      rw [e3]; field_simp
    have key : γ₀ * (r - 1) ^ 3 = 0 := by
      linear_combination (-r) * e0 + 3 * r * e1 - 3 * r * e2 + e3'
    have hγ : γ₀ ≠ 0 := by intro h; rw [h] at e2; linarith
    have hr1 : r = 1 := by
      have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((mul_eq_zero.1 key).resolve_left hγ)
      linarith
    rw [hr1] at e0
    linarith

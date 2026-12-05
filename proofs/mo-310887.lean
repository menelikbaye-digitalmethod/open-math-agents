import OMAStatements.S_mo_310887

-- Problem: Level sets of strongly convex and smooth functions (MathOverflow 310887)
-- Idea: along a ray from the minimizer, the square root of f - f 0 grows at a rate between
-- sqrt(alpha / 2) and sqrt(beta / 2) times the norm of y. Comparing two rays gives the factor beta / alpha.

theorem OMA.solution : type_of% @OMA.S_mo_310887.main := by
  intro E _ _ f p α β hα hαβ hmin _hder hquad y₁ y₂ r₁ r₂ hy₁ hy₂ hr₁ hr₂ hfr hfy
  show ‖y₁ - r₁ • y₁‖ / ‖y₁‖ ≤ (β / α) * (‖y₂ - r₂ • y₂‖ / ‖y₂‖) ∧
      ‖y₂ - r₂ • y₂‖ / ‖y₂‖ ≤ (β / α) * (‖y₁ - r₁ • y₁‖ / ‖y₁‖)
  -- Step 0: the relative gap is just 1 - r.
  have N : ∀ (y : E) (r : ℝ), y ≠ 0 → 0 ≤ r → r ≤ 1 → ‖y - r • y‖ / ‖y‖ = 1 - r := by
    intro y r hy h0 h1
    have hL : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have e : y - r • y = (1 - r) • y := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_div_assoc,
      div_self hL.ne', mul_one]
  rw [N y₁ r₁ hy₁ hr₁.1 hr₁.2, N y₂ r₂ hy₂ hr₂.1 hr₂.2]
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hsα : 0 < Real.sqrt (α / 2) := Real.sqrt_pos.mpr (half_pos hα)
  have hsβ : 0 < Real.sqrt (β / 2) := Real.sqrt_pos.mpr (half_pos hβ)
  have hsα2 : Real.sqrt (α / 2) ^ 2 = α / 2 := Real.sq_sqrt (half_pos hα).le
  have hsβ2 : Real.sqrt (β / 2) ^ 2 = β / 2 := Real.sq_sqrt (half_pos hβ).le
  -- Step 1: the two quadratic bounds restricted to the line through 0 and y.
  have G : ∀ (y : E) (r t : ℝ),
      f (r • y) + t * p (r • y) y + α / 2 * (t ^ 2 * ‖y‖ ^ 2) ≤ f ((r + t) • y) ∧
      f ((r + t) • y) ≤ f (r • y) + t * p (r • y) y + β / 2 * (t ^ 2 * ‖y‖ ^ 2) := by
    intro y r t
    have h := hquad (r • y) ((r + t) • y)
    have e1 : (r + t) • y - r • y = t • y := by rw [add_smul, add_sub_cancel_left]
    have e2 : p (r • y) (t • y) = t * p (r • y) y := by rw [map_smul, smul_eq_mul]
    have e3 : ‖t • y‖ ^ 2 = t ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e1, e2, e3] at h
    exact h
  -- Step 2: a statement about real numbers only. With a = sa^2 and b = sb^2 the bounds say that
  -- the square root of the excess value grows at a rate between L * sα and L * sβ.
  have R : ∀ (L r a b d sα sβ sa sb : ℝ), 0 < L → 0 ≤ r → r ≤ 1 → 0 < sα → 0 < sβ →
      0 ≤ sa → 0 ≤ sb → a = sa ^ 2 → b = sb ^ 2 →
      a + (1 - r) * d + sα ^ 2 * ((1 - r) ^ 2 * L ^ 2) ≤ b →
      b ≤ a + (1 - r) * d + sβ ^ 2 * ((1 - r) ^ 2 * L ^ 2) →
      a + -r * d + sα ^ 2 * ((-r) ^ 2 * L ^ 2) ≤ 0 →
      d ^ 2 ≤ 4 * sβ ^ 2 * L ^ 2 * a →
      L * sα * (1 - r) ≤ sb - sa ∧ sb - sa ≤ L * sβ * (1 - r) := by
    intro L r a b d sα sβ sa sb hL hr0 hr1 hsα hsβ hsa hsb ha hb C1 S1 C2 D
    subst ha
    subst hb
    have hg : 0 ≤ 1 - r := by linarith
    have D1 : d ≤ 2 * sβ * L * sa := by
      have h0 : 0 ≤ 2 * sβ * L * sa :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hsβ.le) hL.le) hsa
      have h1 : d ^ 2 ≤ (2 * sβ * L * sa) ^ 2 := by
        have e : (2 * sβ * L * sa) ^ 2 = 4 * sβ ^ 2 * L ^ 2 * sa ^ 2 := by ring
        rw [e]
        exact D
      exact (abs_le_of_sq_le_sq' h1 h0).2
    have D2 : 2 * sα * L * sa ≤ d := by
      rcases eq_or_lt_of_le hr0 with h | h
      · subst h
        have hsa2 : sa ^ 2 ≤ 0 := by linarith
        have hsa' : sa = 0 :=
          (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsa2 (sq_nonneg sa))
        subst hsa'
        have hd2 : d ^ 2 ≤ 0 := by linarith
        have hd : d = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hd2 (sq_nonneg d))
        rw [hd, mul_zero]
      · have h1 : 2 * sα * L * sa * r ≤ d * r := by
          nlinarith [sq_nonneg (sa - sα * r * L)]
        exact le_of_mul_le_mul_right h1 h
    constructor
    · have h1 : (sa + L * sα * (1 - r)) ^ 2 ≤ sb ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left D2 hg]
      have h2 := (abs_le_of_sq_le_sq' h1 hsb).2
      linarith
    · have h0 : 0 ≤ sa + L * sβ * (1 - r) :=
        add_nonneg hsa (mul_nonneg (mul_nonneg hL.le hsβ.le) hg)
      have h1 : sb ^ 2 ≤ (sa + L * sβ * (1 - r)) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left D1 hg]
      have h2 := (abs_le_of_sq_le_sq' h1 h0).2
      linarith
  -- Step 3: apply Step 2 along one ray.
  have key : ∀ (y : E) (r : ℝ), y ≠ 0 → 0 ≤ r → r ≤ 1 →
      ‖y‖ * Real.sqrt (α / 2) * (1 - r)
          ≤ Real.sqrt (f y - f 0) - Real.sqrt (f (r • y) - f 0) ∧
      Real.sqrt (f y - f 0) - Real.sqrt (f (r • y) - f 0)
          ≤ ‖y‖ * Real.sqrt (β / 2) * (1 - r) := by
    intro y r hy h0 h1
    have hL : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have ha : 0 ≤ f (r • y) - f 0 := sub_nonneg.mpr (hmin _)
    have hb : 0 ≤ f y - f 0 := sub_nonneg.mpr (hmin _)
    have e1 : (r + (1 - r)) • y = y := by
      rw [show r + (1 - r) = 1 by ring, one_smul]
    have e2 : (r + -r) • y = 0 := by
      rw [show r + -r = 0 by ring, zero_smul]
    have hG1 := G y r (1 - r)
    have hG2 := G y r (-r)
    rw [e1] at hG1
    rw [e2] at hG2
    have hD : (p (r • y) y) ^ 2
        ≤ 4 * Real.sqrt (β / 2) ^ 2 * ‖y‖ ^ 2 * (f (r • y) - f 0) := by
      have hq : ∀ t : ℝ,
          0 ≤ (β / 2 * ‖y‖ ^ 2) * (t * t) + p (r • y) y * t + (f (r • y) - f 0) := by
        intro t
        have h := (G y r t).2
        have h' := hmin ((r + t) • y)
        nlinarith
      have hdis := discrim_le_zero hq
      rw [discrim] at hdis
      rw [hsβ2]
      linarith
    refine R ‖y‖ r (f (r • y) - f 0) (f y - f 0) (p (r • y) y) (Real.sqrt (α / 2))
      (Real.sqrt (β / 2)) (Real.sqrt (f (r • y) - f 0)) (Real.sqrt (f y - f 0)) hL h0 h1 hsα hsβ
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sq_sqrt ha).symm (Real.sq_sqrt hb).symm
      ?_ ?_ ?_ hD
    · rw [hsα2]; linarith [hG1.1]
    · rw [hsβ2]; linarith [hG1.2]
    · rw [hsα2]; linarith [hG2.1]
  -- Step 4: compare the two rays.
  obtain ⟨k1l, k1u⟩ := key y₁ r₁ hy₁ hr₁.1 hr₁.2
  obtain ⟨k2l, k2u⟩ := key y₂ r₂ hy₂ hr₂.1 hr₂.2
  obtain ⟨z1l, z1u⟩ := key y₁ 0 hy₁ le_rfl zero_le_one
  obtain ⟨z2l, z2u⟩ := key y₂ 0 hy₂ le_rfl zero_le_one
  simp only [zero_smul, sub_self, Real.sqrt_zero, sub_zero, mul_one] at z1l z1u z2l z2u
  rw [← hfy] at k2l k2u z2l z2u
  rw [← hfr] at k2l k2u
  have hL₁ : 0 < ‖y₁‖ := norm_pos_iff.mpr hy₁
  have hL₂ : 0 < ‖y₂‖ := norm_pos_iff.mpr hy₂
  have hg₁ : 0 ≤ 1 - r₁ := by linarith [hr₁.2]
  have hg₂ : 0 ≤ 1 - r₂ := by linarith [hr₂.2]
  have T : ∀ (L₁ L₂ g₁ g₂ sα sβ : ℝ), 0 < L₁ → 0 ≤ g₂ → 0 < sα → 0 < sβ →
      sα ^ 2 = α / 2 → sβ ^ 2 = β / 2 →
      L₁ * sα * g₁ ≤ L₂ * sβ * g₂ → L₂ * sα ≤ L₁ * sβ → g₁ ≤ β / α * g₂ := by
    intro L₁ L₂ g₁ g₂ sα sβ hL hg hα' hβ' eα eβ h1 h2
    have h3 : L₁ * (sα ^ 2 * g₁) ≤ L₁ * (sβ ^ 2 * g₂) := by
      have a1 := mul_le_mul_of_nonneg_left h1 hα'.le
      have a2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hβ'.le hg)
      nlinarith
    have h4 : sα ^ 2 * g₁ ≤ sβ ^ 2 * g₂ := le_of_mul_le_mul_left h3 hL
    rw [eα, eβ] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  exact ⟨T _ _ _ _ _ _ hL₁ hg₂ hsα hsβ hsα2 hsβ2 (le_trans k1l k2u) (le_trans z2l z1u),
    T _ _ _ _ _ _ hL₂ hg₁ hsα hsβ hsα2 hsβ2 (le_trans k2l k1u) (le_trans z1l z2u)⟩

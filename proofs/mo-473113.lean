import OMAStatements.S_mo_473113

/-!
# Disproof of MathOverflow 473113

Counterexample:
`f (x, y, z) = x ^ 9 / (x ^ 8 + (y - x ^ 2) ^ 2 + (z - x ^ 3) ^ 2)` (with `f 0 = 0`).

- `f` is rational (`p / q` with `q ≠ 0` and `q(v) = 0 ↔ v = 0`) and continuous everywhere since
  `|f (x, y, z)| ≤ |x|`.
- For every linear map `φ : ℝ² → ℝ³`, the restriction `f ∘ φ` has denominator bounded below by
  `c * (φ u 0) ^ 6` near `u = 0`, so `|f (φ u)| = O(‖u‖ ^ 3)` and `DifferentiableAt ℝ (f ∘ φ) 0`.
- Along `(t, 0, 0)` we have `|f (t, 0, 0)| ≤ |t| ^ 5` so `∂f/∂x (0) = 0`, whereas along the
  twisted cubic `(t, t ^ 2, t ^ 3)` we have `f (t, t ^ 2, t ^ 3) = t`, contradicting total
  differentiability of `f` at `0`.
-/

namespace OMA.P_mo_473113

noncomputable def den (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 8 + (x 1 - (x 0) ^ 2) ^ 2 + (x 2 - (x 0) ^ 3) ^ 2

noncomputable def f (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 9 / den x

private noncomputable def pPoly : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 0) ^ 9

private noncomputable def qPoly : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 0) ^ 8 + (MvPolynomial.X 1 - (MvPolynomial.X 0) ^ 2) ^ 2 +
    (MvPolynomial.X 2 - (MvPolynomial.X 0) ^ 3) ^ 2

private lemma qPoly_ne_zero : qPoly ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![1, 0, 0]) h
  simp [qPoly] at h1
  norm_num at h1

private lemma f_zero : f 0 = 0 := by
  simp [f]

private lemma den_nonneg (x : Fin 3 → ℝ) : 0 ≤ den x := by
  unfold den
  positivity

private lemma den_pos_of_ne {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < den x := by
  refine lt_of_le_of_ne (den_nonneg x) ?_
  intro hden
  symm at hden
  unfold den at hden
  have h8 : (x 0) ^ 8 = 0 := by
    nlinarith [pow_two_nonneg ((x 0) ^ 4), sq_nonneg (x 1 - (x 0) ^ 2),
      sq_nonneg (x 2 - (x 0) ^ 3)]
  have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero h8
  have h12 : (x 1 - (x 0) ^ 2) ^ 2 = 0 := by
    nlinarith [pow_two_nonneg ((x 0) ^ 4), sq_nonneg (x 2 - (x 0) ^ 3)]
  have hx1 : x 1 = 0 := by
    have := eq_zero_of_pow_eq_zero h12
    rw [hx0] at this
    linarith
  have h23 : (x 2 - (x 0) ^ 3) ^ 2 = 0 := by
    nlinarith [pow_two_nonneg ((x 0) ^ 4), sq_nonneg (x 1 - (x 0) ^ 2)]
  have hx2 : x 2 = 0 := by
    have := eq_zero_of_pow_eq_zero h23
    rw [hx0] at this
    linarith
  apply hx
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2]

private lemma abs_f_le (x : Fin 3 → ℝ) : |f x| ≤ |x 0| := by
  by_cases hx0 : x 0 = 0
  · simp [f, hx0]
  · have hpow : (x 0) ^ 8 = |x 0| ^ 8 := by
      have h8 : (x 0) ^ 8 = ((x 0) ^ 2) ^ 4 := by ring
      rw [h8, ← sq_abs]
      ring
    have hpos : 0 < |x 0| ^ 8 := by positivity
    have hle : |x 0| ^ 8 ≤ den x := by
      unfold den
      rw [← hpow]
      linarith [sq_nonneg (x 1 - (x 0) ^ 2), sq_nonneg (x 2 - (x 0) ^ 3)]
    have hden : 0 < den x := lt_of_lt_of_le hpos hle
    rw [f, abs_div, abs_of_pos hden, abs_pow]
    calc
      |x 0| ^ 9 / den x ≤ |x 0| ^ 9 / |x 0| ^ 8 :=
        div_le_div_of_nonneg_left (by positivity) hpos hle
      _ = |x 0| := by
        have ha : |x 0| ≠ 0 := abs_ne_zero.mpr hx0
        field_simp

private lemma continuous_f : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy => ?_⟩
    rw [f_zero, Real.dist_eq, sub_zero]
    rw [dist_zero_right] at hy
    calc
      |f y| ≤ |y 0| := abs_f_le y
      _ = ‖y 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y‖ := norm_le_pi_norm y 0
      _ < ε := hy
  · have hden : den x ≠ 0 := (den_pos_of_ne hx).ne'
    unfold f
    refine ContinuousAt.div ?_ ?_ hden
    · exact ((continuous_apply 0).pow 9).continuousAt
    · have hcont : Continuous den := by
        unfold den
        exact (((continuous_apply 0).pow 8).add
          (((continuous_apply 1).sub ((continuous_apply 0).pow 2)).pow 2)).add
          (((continuous_apply 2).sub ((continuous_apply 0).pow 3)).pow 2)
      exact hcont.continuousAt

private lemma f_rational :
    ∃ p q : MvPolynomial (Fin 3) ℝ, q ≠ 0 ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x q ≠ 0 →
        f x = MvPolynomial.eval x p / MvPolynomial.eval x q := by
  refine ⟨pPoly, qPoly, qPoly_ne_zero, fun x _ => ?_⟩
  simp [f, pPoly, qPoly, den]

private lemma fin2_decomp (u : Fin 2 → ℝ) :
    u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
  ext i
  fin_cases i <;> simp

private lemma linear_fin2_apply (φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (i : Fin 3) (u : Fin 2 → ℝ) :
    φ u i = φ ![1, 0] i * u 0 + φ ![0, 1] i * u 1 := by
  have hdec := congrArg (fun v => φ v i) (fin2_decomp u)
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdec
  linarith

private lemma linear_den_lower (φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (h0 : φ ![1, 0] 0 ≠ 0 ∨ φ ![0, 1] 0 ≠ 0) :
    ∃ c > 0, ∃ δ > 0, ∀ u : Fin 2 → ℝ, |φ u 0| < δ → c * (φ u 0) ^ 6 ≤ den (φ u) := by
  set a₀ := φ ![1, 0] 0
  set a₁ := φ ![0, 1] 0
  set b₀ := φ ![1, 0] 1
  set b₁ := φ ![0, 1] 1
  set c₀ := φ ![1, 0] 2
  set c₁ := φ ![0, 1] 2
  have hx_eq : ∀ u : Fin 2 → ℝ, φ u 0 = a₀ * u 0 + a₁ * u 1 := linear_fin2_apply φ 0
  have hy_eq : ∀ u : Fin 2 → ℝ, φ u 1 = b₀ * u 0 + b₁ * u 1 := linear_fin2_apply φ 1
  have hz_eq : ∀ u : Fin 2 → ℝ, φ u 2 = c₀ * u 0 + c₁ * u 1 := linear_fin2_apply φ 2
  by_cases hd : a₀ * b₁ - a₁ * b₀ = 0
  · have hγ : ∃ γ : ℝ, ∀ u : Fin 2 → ℝ, φ u 1 = γ * φ u 0 := by
      rcases h0 with ha0 | ha1
      · refine ⟨b₀ / a₀, fun u => ?_⟩
        rw [hx_eq u, hy_eq u]
        field_simp
        linear_combination u 1 * hd
      · refine ⟨b₁ / a₁, fun u => ?_⟩
        rw [hx_eq u, hy_eq u]
        field_simp
        linear_combination -u 0 * hd
    rcases hγ with ⟨γ, hγ⟩
    by_cases hγ0 : γ = 0
    · refine ⟨1, one_pos, 1, one_pos, fun u hu => ?_⟩
      set x := φ u 0
      have hy0 : φ u 1 = 0 := by rw [hγ u, hγ0, zero_mul]
      have hden_ge : x ^ 4 ≤ den (φ u) := by
        unfold den
        rw [hy0]
        have hcalc : (0 - x ^ 2) ^ 2 = x ^ 4 := by ring
        nlinarith [pow_two_nonneg (x ^ 4), sq_nonneg (φ u 2 - x ^ 3)]
      have hx6 : x ^ 6 ≤ x ^ 4 := by
        have hx1 : x ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hu]
        nlinarith [pow_two_nonneg (x ^ 2)]
      linarith
    · refine ⟨γ ^ 2 / 4, by positivity, min 1 (|γ| / 2), by positivity, fun u hu => ?_⟩
      set x := φ u 0
      have hx1 : |x| < 1 := lt_of_lt_of_le hu (min_le_left _ _)
      have hxg : |x| < |γ| / 2 := lt_of_lt_of_le hu (min_le_right _ _)
      have hdiff : |γ| / 2 ≤ |γ - x| := by
        have htri := abs_sub_abs_le_abs_sub γ x
        linarith
      have hsq : γ ^ 2 / 4 ≤ (γ - x) ^ 2 := by
        have h1 : (|γ| / 2) ^ 2 ≤ |γ - x| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg γ, abs_nonneg (γ - x)]) hdiff
        rw [sq_abs, div_pow, sq_abs] at h1
        linarith
      have hx26 : x ^ 6 ≤ x ^ 2 := by
        have hxsq : x ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hx1]
        nlinarith [sq_nonneg x, pow_two_nonneg (x ^ 2)]
      have hden_ge : x ^ 2 * (γ - x) ^ 2 ≤ den (φ u) := by
        unfold den
        rw [hγ u]
        have hcalc : (γ * x - x ^ 2) ^ 2 = x ^ 2 * (γ - x) ^ 2 := by ring
        nlinarith [pow_two_nonneg (x ^ 4), sq_nonneg (φ u 2 - x ^ 3)]
      nlinarith [sq_nonneg x]
  · set d := a₀ * b₁ - a₁ * b₀
    set α := (c₀ * b₁ - c₁ * b₀) / d
    set β := (a₀ * c₁ - a₁ * c₀) / d
    have hz_lin : ∀ u : Fin 2 → ℝ, φ u 2 = α * φ u 0 + β * φ u 1 := fun u => by
      rw [hx_eq u, hy_eq u, hz_eq u]
      have hd' : d ≠ 0 := hd
      dsimp only [α, β]
      field_simp [hd']
      dsimp only [d]
      ring
    have hcs : ∀ u : Fin 2 → ℝ,
        (φ u 0 * (α + β * φ u 0 - (φ u 0) ^ 2)) ^ 2 ≤ (1 + β ^ 2) * den (φ u) := by
      intro u
      set x := φ u 0
      set A := φ u 2 - x ^ 3
      set B := φ u 1 - x ^ 2
      have hAB : x * (α + β * x - x ^ 2) = A - β * B := by
        dsimp only [A, B]
        rw [hz_lin u]
        ring
      have h1 : (A - β * B) ^ 2 ≤ (1 + β ^ 2) * (A ^ 2 + B ^ 2) := by
        nlinarith [sq_nonneg (β * A + B)]
      have h2 : A ^ 2 + B ^ 2 ≤ den (φ u) := by
        unfold den
        dsimp only [A, B, x]
        linarith [pow_two_nonneg ((φ u 0) ^ 4)]
      rw [hAB]
      nlinarith [sq_nonneg β]
    have hpoly : ∃ c₁' > 0, ∃ δ > 0, ∀ x : ℝ, |x| < δ →
        c₁' * x ^ 6 ≤ (x * (α + β * x - x ^ 2)) ^ 2 := by
      by_cases hα : α = 0
      · by_cases hβ : β = 0
        · refine ⟨1, one_pos, 1, one_pos, fun x _ => ?_⟩
          rw [hα, hβ]
          nlinarith [show (x * (0 + 0 * x - x ^ 2)) ^ 2 = x ^ 6 by ring]
        · refine ⟨β ^ 2 / 4, by positivity, min 1 (|β| / 2), by positivity, fun x hx => ?_⟩
          have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
          have hxb : |x| < |β| / 2 := lt_of_lt_of_le hx (min_le_right _ _)
          have hdiff : |β| / 2 ≤ |β - x| := by
            have htri := abs_sub_abs_le_abs_sub β x
            linarith
          have hsq : β ^ 2 / 4 ≤ (β - x) ^ 2 := by
            have h1 : (|β| / 2) ^ 2 ≤ |β - x| ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg β, abs_nonneg (β - x)]) hdiff
            rw [sq_abs, div_pow, sq_abs] at h1
            linarith
          have hx46 : x ^ 6 ≤ x ^ 4 := by
            have hxsq : x ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hx1]
            nlinarith [pow_two_nonneg (x ^ 2)]
          have hcalc : (x * (α + β * x - x ^ 2)) ^ 2 = x ^ 4 * (β - x) ^ 2 := by
            rw [hα]
            ring
          rw [hcalc]
          nlinarith [pow_two_nonneg (x ^ 2)]
      · refine ⟨α ^ 2 / 4, by positivity, min 1 (|α| / (2 * (|β| + 1))), by positivity,
          fun x hx => ?_⟩
        have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
        have hxa : |x| < |α| / (2 * (|β| + 1)) := lt_of_lt_of_le hx (min_le_right _ _)
        have hbound : |β * x - x ^ 2| ≤ |α| / 2 := by
          calc
            |β * x - x ^ 2| ≤ |β * x| + |x ^ 2| := abs_sub _ _
            _ = |β| * |x| + |x| * |x| := by rw [abs_mul, sq, abs_mul]
            _ ≤ |β| * |x| + 1 * |x| := by gcongr
            _ = (|β| + 1) * |x| := by ring
            _ ≤ (|β| + 1) * (|α| / (2 * (|β| + 1))) := by gcongr
            _ = |α| / 2 := by
              have hb : |β| + 1 ≠ 0 := by positivity
              field_simp [hb]
        have hdiff : |α| / 2 ≤ |α + β * x - x ^ 2| := by
          have htri := abs_sub_abs_le_abs_sub α (-(β * x - x ^ 2))
          rw [abs_neg, sub_neg_eq_add] at htri
          have heq : α + (β * x - x ^ 2) = α + β * x - x ^ 2 := by ring
          rw [heq] at htri
          linarith
        have hsq : α ^ 2 / 4 ≤ (α + β * x - x ^ 2) ^ 2 := by
          have h1 : (|α| / 2) ^ 2 ≤ |α + β * x - x ^ 2| ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg α, abs_nonneg (α + β * x - x ^ 2)]) hdiff
          rw [sq_abs, div_pow, sq_abs] at h1
          linarith
        have hx26 : x ^ 6 ≤ x ^ 2 := by
          have hxsq : x ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hx1]
          nlinarith [sq_nonneg x, pow_two_nonneg (x ^ 2)]
        have hcalc : (x * (α + β * x - x ^ 2)) ^ 2 = x ^ 2 * (α + β * x - x ^ 2) ^ 2 := by ring
        rw [hcalc]
        nlinarith [sq_nonneg x]
    rcases hpoly with ⟨c₁', hc₁', δ, hδ, hpoly⟩
    refine ⟨c₁' / (1 + β ^ 2), by positivity, δ, hδ, fun u hu => ?_⟩
    have h1 := hpoly (φ u 0) hu
    have h2 := hcs u
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

private lemma f_comp_differentiableAt (φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    DifferentiableAt ℝ (f ∘ φ) 0 := by
  suffices h : HasFDerivAt (f ∘ φ) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 from h.differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsimp : (fun h' : Fin 2 → ℝ => (f ∘ φ) (0 + h') - (f ∘ φ) 0 - (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) h') =
      (fun h' : Fin 2 → ℝ => f (φ h')) := by
    ext h'
    simp [f_zero]
  rw [hsimp]
  by_cases h0 : φ ![1, 0] 0 = 0 ∧ φ ![0, 1] 0 = 0
  · have hzero : ∀ u : Fin 2 → ℝ, f (φ u) = 0 := fun u => by
      have hx : φ u 0 = 0 := by
        rw [linear_fin2_apply φ 0 u, h0.1, h0.2]
        ring
      simp [f, hx]
    simp_rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  · push Not at h0
    have h0' : φ ![1, 0] 0 ≠ 0 ∨ φ ![0, 1] 0 ≠ 0 := by tauto
    rcases linear_den_lower φ h0' with ⟨c, hc, δ, hδ, hden⟩
    set M := |φ ![1, 0] 0| + |φ ![0, 1] 0|
    have hM : 0 ≤ M := by positivity
    have hx_bound : ∀ u : Fin 2 → ℝ, |φ u 0| ≤ M * ‖u‖ := fun u => by
      rw [linear_fin2_apply φ 0 u]
      have hu0 : |u 0| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
      have hu1 : |u 1| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
      calc
        |φ ![1, 0] 0 * u 0 + φ ![0, 1] 0 * u 1|
            ≤ |φ ![1, 0] 0 * u 0| + |φ ![0, 1] 0 * u 1| := abs_add_le _ _
        _ = |φ ![1, 0] 0| * |u 0| + |φ ![0, 1] 0| * |u 1| := by rw [abs_mul, abs_mul]
        _ ≤ |φ ![1, 0] 0| * ‖u‖ + |φ ![0, 1] 0| * ‖u‖ := by gcongr
        _ = M * ‖u‖ := by ring
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    set C := M ^ 3 / c
    have hC : 0 ≤ C := by positivity
    set r := min (min 1 (δ / (M + 1))) (ε / (C + 1))
    have hr : 0 < r := by positivity
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun u hu => ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu1 : ‖u‖ < 1 := lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_left _ _))
    have huδ : ‖u‖ < δ / (M + 1) :=
      lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_right _ _))
    have huε : ‖u‖ < ε / (C + 1) := lt_of_lt_of_le hu (min_le_right _ _)
    have hxu : |φ u 0| < δ := by
      calc
        |φ u 0| ≤ M * ‖u‖ := hx_bound u
        _ ≤ M * (δ / (M + 1)) := by gcongr
        _ < (M + 1) * (δ / (M + 1)) := by nlinarith [show 0 < δ / (M + 1) by positivity]
        _ = δ := by
          have hm1 : M + 1 ≠ 0 := by positivity
          field_simp [hm1]
    have hfu : |f (φ u)| ≤ (1 / c) * |φ u 0| ^ 3 := by
      by_cases hxz : φ u 0 = 0
      · simp [f, hxz]
      · have hden_u := hden u hxu
        have hpow6 : (φ u 0) ^ 6 = |φ u 0| ^ 6 := by
          have h6 : (φ u 0) ^ 6 = ((φ u 0) ^ 2) ^ 3 := by ring
          rw [h6, ← sq_abs]
          ring
        have hpos6 : 0 < c * |φ u 0| ^ 6 := by positivity
        have hle6 : c * |φ u 0| ^ 6 ≤ den (φ u) := by
          rw [← hpow6]
          exact hden_u
        have hden_pos : 0 < den (φ u) := lt_of_lt_of_le hpos6 hle6
        rw [f, abs_div, abs_of_pos hden_pos, abs_pow]
        calc
          |φ u 0| ^ 9 / den (φ u) ≤ |φ u 0| ^ 9 / (c * |φ u 0| ^ 6) :=
            div_le_div_of_nonneg_left (by positivity) hpos6 hle6
          _ = (1 / c) * |φ u 0| ^ 3 := by
            have ha : |φ u 0| ≠ 0 := abs_ne_zero.mpr hxz
            field_simp
    have hCu : C * ‖u‖ ^ 2 ≤ ε := by
      have hC1 : ‖u‖ * (C + 1) < ε := (lt_div_iff₀ (by positivity)).mp huε
      calc
        C * ‖u‖ ^ 2 = C * ‖u‖ * ‖u‖ := by ring
        _ ≤ C * ‖u‖ * 1 := by gcongr
        _ ≤ (C + 1) * ‖u‖ := by nlinarith [norm_nonneg u]
        _ ≤ ε := by linarith
    rw [Real.norm_eq_abs]
    calc
      |f (φ u)| ≤ (1 / c) * |φ u 0| ^ 3 := hfu
      _ ≤ (1 / c) * (M * ‖u‖) ^ 3 := by gcongr; exact hx_bound u
      _ = (C * ‖u‖ ^ 2) * ‖u‖ := by dsimp only [C]; ring
      _ ≤ ε * ‖u‖ := by gcongr

private lemma not_differentiableAt_f : ¬ DifferentiableAt ℝ f 0 := by
  intro hdiff
  set L : (Fin 3 → ℝ) →L[ℝ] ℝ := fderiv ℝ f 0
  have hL : HasFDerivAt f L 0 := hdiff.hasFDerivAt
  have hlo := hL.isLittleO
  simp only [f_zero, sub_zero, Asymptotics.isLittleO_iff] at hlo
  set e₀ : Fin 3 → ℝ := ![1, 0, 0]
  set e₁ : Fin 3 → ℝ := ![0, 1, 0]
  set e₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hLe0 : L e₀ = 0 := by
    by_contra hne
    have hc : 0 < |L e₀| / 2 := by
      have := abs_pos.mpr hne
      positivity
    rcases Metric.eventually_nhds_iff.mp (hlo hc) with ⟨δ, hδ, hball⟩
    set t := min (min (1 / 2 : ℝ) (δ / 2)) ((|L e₀| / 2) ^ (1 / 4 : ℝ) / 2)
    have ht_pos : 0 < t := by positivity
    have ht1 : t < 1 := by
      have : t ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have htδ : t < δ := by
      have : t ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hnorm_e0 : ‖t • e₀‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have he0_norm : ‖e₀‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          fin_cases i <;> simp [e₀]
        · simpa [e₀] using norm_le_pi_norm e₀ 0
      rw [he0_norm, mul_one]
    have hmem : dist (t • e₀) 0 < δ := by
      rw [dist_zero_right, hnorm_e0]
      exact htδ
    have hbound := hball hmem
    rw [Real.norm_eq_abs, hnorm_e0] at hbound
    have hf_e0 : f (t • e₀) = t ^ 9 / (t ^ 8 + t ^ 4 + t ^ 6) := by
      simp [f, den, e₀]
      ring_nf
    have hf_le : |f (t • e₀)| ≤ t ^ 5 := by
      rw [hf_e0, abs_div]
      have hden_ge : t ^ 4 ≤ t ^ 8 + t ^ 4 + t ^ 6 := by
        linarith [pow_nonneg ht_pos.le 8, pow_nonneg ht_pos.le 6]
      have hden_pos : 0 < t ^ 8 + t ^ 4 + t ^ 6 := by positivity
      rw [abs_of_pos hden_pos, abs_of_pos (pow_pos ht_pos 9)]
      calc
        t ^ 9 / (t ^ 8 + t ^ 4 + t ^ 6) ≤ t ^ 9 / t ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos ht_pos 4) hden_ge
        _ = t ^ 5 := by field_simp
    have hL_smul : L (t • e₀) = t * L e₀ := by simp
    rw [hL_smul] at hbound
    have htri : t * |L e₀| - t ^ 5 ≤ |f (t • e₀) - t * L e₀| := by
      have h1 := abs_sub_abs_le_abs_sub (t * L e₀) (f (t • e₀))
      rw [abs_sub_comm, abs_mul, abs_of_pos ht_pos] at h1
      linarith
    have ht4 : t ^ 4 < |L e₀| / 2 := by
      have hle_t : t ≤ (|L e₀| / 2) ^ (1 / 4 : ℝ) / 2 := min_le_right _ _
      have hpow4 : t ^ 4 ≤ ((|L e₀| / 2) ^ (1 / 4 : ℝ) / 2) ^ 4 :=
        pow_le_pow_left₀ ht_pos.le hle_t 4
      have hrhs : ((|L e₀| / 2) ^ (1 / 4 : ℝ) / 2) ^ 4 = (|L e₀| / 2) / 16 := by
        rw [div_pow, ← Real.rpow_natCast ((|L e₀| / 2) ^ (1 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hrhs] at hpow4
      linarith
    have h5 : t ^ 5 < t * (|L e₀| / 2) := by
      nlinarith [ht_pos]
    linarith
  rcases Metric.eventually_nhds_iff.mp (hlo (by norm_num : (0 : ℝ) < 1 / 2)) with
    ⟨δ, hδ, hball⟩
  set t := min (min (1 / 2 : ℝ) (δ / 2)) (1 / (4 * (|L e₁| + |L e₂| + 1)))
  have ht_pos : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have : t ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have htδ : t < δ := by
    have : t ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  set γ : Fin 3 → ℝ := ![t, t ^ 2, t ^ 3]
  have hnorm_γ : ‖γ‖ = t := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg ht_pos.le]
      intro i
      fin_cases i
      · simp [γ, abs_of_pos ht_pos]
      · simp [γ]
        nlinarith [ht_pos]
      · simp [γ]
        rw [abs_of_pos ht_pos]
        nlinarith [ht_pos, sq_nonneg t]
    · simpa [γ, abs_of_pos ht_pos] using norm_le_pi_norm γ 0
  have hmem : dist γ 0 < δ := by
    rw [dist_zero_right, hnorm_γ]
    exact htδ
  have hbound := hball hmem
  rw [Real.norm_eq_abs, hnorm_γ] at hbound
  have hγ_decomp : γ = t • e₀ + (t ^ 2) • e₁ + (t ^ 3) • e₂ := by
    ext i
    fin_cases i <;> simp [γ, e₀, e₁, e₂]
  have hLγ : L γ = t ^ 2 * L e₁ + t ^ 3 * L e₂ := by
    conv_lhs => rw [hγ_decomp]
    simp [hLe0]
  have hfγ : f γ = t := by
    simp [f, den, γ]
    field_simp
  rw [hfγ, hLγ] at hbound
  have htri : t - (t ^ 2 * |L e₁| + t ^ 3 * |L e₂|) ≤ |t - (t ^ 2 * L e₁ + t ^ 3 * L e₂)| := by
    have h1 := abs_sub_abs_le_abs_sub t (t ^ 2 * L e₁ + t ^ 3 * L e₂)
    rw [abs_of_pos ht_pos] at h1
    have h2 : |t ^ 2 * L e₁ + t ^ 3 * L e₂| ≤ t ^ 2 * |L e₁| + t ^ 3 * |L e₂| := by
      calc
        |t ^ 2 * L e₁ + t ^ 3 * L e₂| ≤ |t ^ 2 * L e₁| + |t ^ 3 * L e₂| := abs_add_le _ _
        _ = t ^ 2 * |L e₁| + t ^ 3 * |L e₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos ht_pos 2), abs_of_pos (pow_pos ht_pos 3)]
    linarith
  have htl : t * (|L e₁| + |L e₂| + 1) ≤ 1 / 4 := by
    have hle : t ≤ 1 / (4 * (|L e₁| + |L e₂| + 1)) := min_le_right _ _
    have hpos : 0 < |L e₁| + |L e₂| + 1 := by positivity
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  have hsmall : t ^ 2 * |L e₁| + t ^ 3 * |L e₂| ≤ t / 4 := by
    have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [ht_pos]
    have h1 : t * (|L e₁| + |L e₂|) ≤ 1 / 4 := by linarith
    nlinarith [ht_pos, abs_nonneg (L e₂)]
  linarith

end OMA.P_mo_473113

open OMA.P_mo_473113 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473113.main) := by
  intro h
  exact not_differentiableAt_f (h f continuous_f f_rational f_comp_differentiableAt)

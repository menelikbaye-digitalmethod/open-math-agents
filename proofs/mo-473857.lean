import OMAStatements.S_mo_473857

/-!
# Proof of MathOverflow 473857 (Weighted squared norm of truncated multivariate normal vector)

We prove `OMA.S_mo_473857.main`: there exists `ε < 1` such that for every `n ≥ 2`,
`condMoment n ≤ ε * n`.

## Proof outline
1. **1D Gaussian identities on `(0, ∞)`** for `g1 a b u = exp(-(a/2) u^2 - b u)` (`a > 0`, `b ≥ 0`):
   - Integration by parts of `-u * g1 a b u` yields `a * J₂ + b * J₁ = J₀`.
   - Shifting `u ↦ u + s` with `s = 1 / (b + √a)` yields `J₀ ≤ 22 * (b + √a) * J₁`, hence
     `(J₀ - a * J₂) + √a * J₁ ≥ (1 / 22) * J₀`.
2. **Fubini slicing on `orthant n`** via `volume_preserving_piFinSuccAbove`:
   - For each coordinate `i : Fin n`, `Q n i i = n - i ≥ 1` and `b_i(y) = ∑_{j ≠ i} Q n i j * y_j ≥ 0`.
   - Slicing gives `∫ (Q_{ii} x_i^2 + x_i * ∑_{j ≠ i} Q_{ij} x_j) * dens = Z` (`Z = ∫ dens > 0`).
   - Summing over `i : Fin n` gives the exact identity `∫ quad * dens = n * Z`.
   - Slicing the 1D lower bound gives `(Z - ∫ Q_{ii} x_i^2 * dens) + √(Q_{ii}) * ∫ x_i * dens ≥ Z / 22`.
3. **Cauchy–Schwarz on the first `m = n / 2` coordinates**:
   - Let `S(x) = ∑_{i < m} x_i` and `Δ = n - condMoment n`.
   - Summing the 1D lower bound over `i < m` gives `Δ + √n * (∫ S * dens / Z) ≥ m / 22`.
   - On `orthant n`, `S(x)^2 = ∑_{i < m} x_i^2 + ∑_{i ≠ j < m} x_i x_j ≤ (2/n) ∑ Q_{ii} x_i^2 + (quad - ∑ Q_{ii} x_i^2)`,
     because for `i ≠ j < n / 2` we have `i + j + 1 ≤ n` so `Q_{ij} = 1`, and `Q_{ii} ≥ n / 2`.
   - Hence `(∫ S * dens / Z)^2 ≤ ∫ S^2 * dens / Z ≤ 2 + Δ`, yielding `Δ + √(n * (2 + Δ)) ≥ (n / 2 : ℕ) / 22`.
   - For all `n ≥ 20000`, this forces `Δ ≥ n / 20000`, i.e., `condMoment n / n ≤ 19999 / 20000`.
4. **Small `2 ≤ n < 20000`**:
   - Since `Q n 0 1 = 1` for `n ≥ 2`, `quad n x - ∑ Q_{ii} x_i^2 ≥ 2 x_0 x_1 > 0` on `[1/2, 1]^n`,
     so `condMoment n < n`, hence `condMoment n / n < 1`.
   - Taking `ε` to be the maximum of `19999 / 20000` and the finitely many values `condMoment n / n`
     for `2 ≤ n < 20000` gives `ε < 1` and `condMoment n ≤ ε * n` for all `n ≥ 2`.
-/

namespace OMA.P_mo_473857

open MeasureTheory Set Filter
open OMA.S_mo_473857

/-! ## Section 1: 1D Gaussian Integrals on `(0, ∞)` -/

private noncomputable def g1 (a b u : ℝ) : ℝ :=
  Real.exp (-(a / 2) * u ^ 2 - b * u)

private noncomputable def J (k : ℕ) (a b : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ k * g1 a b u

private lemma g1_pos (a b u : ℝ) : 0 < g1 a b u := Real.exp_pos _

private lemma g1_le_exp_sq {a b u : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) :
    g1 a b u ≤ Real.exp (-(a / 2) * u ^ 2) := by
  unfold g1
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma mul_sq_exp_le {c u : ℝ} (hc : 0 < c) :
    u ^ 2 * Real.exp (-c * u ^ 2) ≤ (2 / c) * Real.exp (-(c / 2) * u ^ 2) := by
  have h1 : (c / 2) * u ^ 2 ≤ Real.exp ((c / 2) * u ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * u ^ 2)]
  have h2 : u ^ 2 ≤ (2 / c) * Real.exp ((c / 2) * u ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / c)
    have hmul : (2 / c) * ((c / 2) * u ^ 2) = u ^ 2 := by field_simp [hc.ne']
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c * u ^ 2)).le
  calc u ^ 2 * Real.exp (-c * u ^ 2)
      ≤ (2 / c) * Real.exp ((c / 2) * u ^ 2) * Real.exp (-c * u ^ 2) := h3
    _ = (2 / c) * (Real.exp ((c / 2) * u ^ 2) * Real.exp (-c * u ^ 2)) := by ring
    _ = (2 / c) * Real.exp (-(c / 2) * u ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integrableOn_pow_g1 {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) (hk : k ≤ 2) :
    IntegrableOn (fun u : ℝ => u ^ k * g1 a b u) (Ioi (0 : ℝ)) volume := by
  have hint : IntegrableOn (fun u : ℝ => (1 + 2 / (a / 2)) * Real.exp (-(a / 4) * u ^ 2))
      (Ioi (0 : ℝ)) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 4)).const_mul _).integrableOn
  refine hint.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hnn : 0 ≤ u ^ k * g1 a b u := by positivity [g1_pos a b u]
    rw [Real.norm_of_nonneg hnn]
    have hg : g1 a b u ≤ Real.exp (-(a / 2) * u ^ 2) := g1_le_exp_sq hb hu0
    have hexp_le : Real.exp (-(a / 2) * u ^ 2) ≤ Real.exp (-(a / 4) * u ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
    have hsq := mul_sq_exp_le (c := a / 2) (u := u) (by positivity)
    have hsq' : u ^ 2 * Real.exp (-(a / 2) * u ^ 2) ≤ (2 / (a / 2)) * Real.exp (-(a / 4) * u ^ 2) := by
      simpa [show a / 2 / 2 = a / 4 by ring] using hsq
    have hpow_le : u ^ k ≤ 1 + u ^ 2 := by
      interval_cases k
      · simp; positivity
      · simp; nlinarith [sq_nonneg (u - 1)]
      · linarith
    calc u ^ k * g1 a b u
        ≤ (1 + u ^ 2) * Real.exp (-(a / 2) * u ^ 2) :=
          mul_le_mul hpow_le hg (g1_pos a b u).le (by positivity)
      _ = Real.exp (-(a / 2) * u ^ 2) + u ^ 2 * Real.exp (-(a / 2) * u ^ 2) := by ring
      _ ≤ Real.exp (-(a / 4) * u ^ 2) + (2 / (a / 2)) * Real.exp (-(a / 4) * u ^ 2) :=
          add_le_add hexp_le hsq'
      _ = (1 + 2 / (a / 2)) * Real.exp (-(a / 4) * u ^ 2) := by ring

private lemma ibp_1d {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * J 2 a b + b * J 1 a b = J 0 a b := by
  let F : ℝ → ℝ := fun u => -u * g1 a b u
  let F' : ℝ → ℝ := fun u => (a * u ^ 2 + b * u - 1) * g1 a b u
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
    have harg : HasDerivAt (fun t : ℝ => -(a / 2) * t ^ 2 - b * t) (-a * u - b) u := by
      have hsq : HasDerivAt (fun t : ℝ => -(a / 2) * t ^ 2) (-(a / 2) * (2 * u)) u :=
        ((hasDerivAt_pow 2 u).const_mul (-(a / 2))).congr_deriv (by ring)
      have hlin : HasDerivAt (fun t : ℝ => b * t) b u := by
        simpa using (hasDerivAt_id u).const_mul b
      exact (hsq.sub hlin).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => g1 a b t) (g1 a b u * (-a * u - b)) u := harg.exp
    exact (h1.mul h2).congr_deriv (by simp only [F']; ring)
  have hint0 := integrableOn_pow_g1 ha hb 0 (by norm_num)
  have hint1 := integrableOn_pow_g1 ha hb 1 (by norm_num)
  have hint2 := integrableOn_pow_g1 ha hb 2 (by norm_num)
  have hintF' : IntegrableOn F' (Ioi (0 : ℝ)) volume := by
    have heq : F' = fun u => a * (u ^ 2 * g1 a b u) + b * (u ^ 1 * g1 a b u) - (u ^ 0 * g1 a b u) := by
      ext u; simp only [F', pow_zero, pow_one, one_mul]; ring
    rw [heq]
    exact ((hint2.const_mul a).add (hint1.const_mul b)).sub hint0
  have htop : Tendsto F atTop (nhds 0) := by
    have hbound : Tendsto (fun u : ℝ => (2 / a) / u) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2 / a))
    have hbound_neg : Tendsto (fun u : ℝ => -((2 / a) / u)) atTop (nhds 0) := by
      simpa using hbound.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_neg tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hg : g1 a b u ≤ Real.exp (-(a / 2) * u ^ 2) := g1_le_exp_sq hb hu.le
      have hexp : (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
        linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
      have hinv : Real.exp (-(a / 2) * u ^ 2) ≤ (2 / a) / u ^ 2 := by
        rw [show -(a / 2) * u ^ 2 = -((a / 2) * u ^ 2) by ring, Real.exp_neg, ← one_div]
        have hpos : 0 < (a / 2) * u ^ 2 := by positivity
        have h1 := one_div_le_one_div_of_le hpos hexp
        have heq : 1 / ((a / 2) * u ^ 2) = (2 / a) / u ^ 2 := by field_simp [ha.ne', hu.ne']
        linarith
      have hmul : u * g1 a b u ≤ (2 / a) / u := by
        calc u * g1 a b u ≤ u * ((2 / a) / u ^ 2) :=
              mul_le_mul_of_nonneg_left (hg.trans hinv) hu.le
          _ = (2 / a) / u := by field_simp [hu.ne']
      simp only [F]
      linarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      simp only [F]
      have : 0 ≤ u * g1 a b u := mul_nonneg hu (g1_pos a b u).le
      linarith
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 0).continuousAt.continuousWithinAt
    (fun u _ => hderiv u) hintF' htop
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ u in Ioi (0 : ℝ), F' u =
      a * J 2 a b + b * J 1 a b - J 0 a b := by
    have heq : F' = fun u => a * (u ^ 2 * g1 a b u) + b * (u ^ 1 * g1 a b u) - (u ^ 0 * g1 a b u) := by
      ext u; simp only [F', pow_zero, pow_one, one_mul]; ring
    have h12 : IntegrableOn (fun u => a * (u ^ 2 * g1 a b u) + b * (u ^ 1 * g1 a b u))
        (Ioi (0 : ℝ)) volume :=
      (hint2.const_mul a).add (hint1.const_mul b)
    rw [heq]; dsimp only
    rw [integral_sub h12 hint0,
      integral_add (hint2.const_mul a) (hint1.const_mul b),
      integral_const_mul, integral_const_mul]
    rfl
  linarith

private lemma J_bound_1d {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (1 / 22 : ℝ) * J 0 a b ≤ (J 0 a b - a * J 2 a b) + Real.sqrt a * J 1 a b := by
  have hibp := ibp_1d ha hb
  have hsub : J 0 a b - a * J 2 a b = b * J 1 a b := by linarith
  rw [hsub]
  have hden_pos : 0 < b + Real.sqrt a := by positivity
  let s : ℝ := 1 / (b + Real.sqrt a)
  have hs_pos : 0 < s := by positivity
  have hbs : b * s ≤ 1 := by
    simp only [s, mul_one_div]
    exact (div_le_one hden_pos).mpr (by linarith [Real.sqrt_nonneg a])
  have hsqas : Real.sqrt a * s ≤ 1 := by
    simp only [s, mul_one_div]
    exact (div_le_one hden_pos).mpr (by linarith)
  have has2 : a * s ^ 2 ≤ 1 := by
    have h1 : (Real.sqrt a * s) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsqas 2
    rw [mul_pow, Real.sq_sqrt ha.le, one_pow] at h1
    exact h1
  have hint0 := integrableOn_pow_g1 ha hb 0 (by norm_num)
  have hint1 := integrableOn_pow_g1 ha hb 1 (by norm_num)
  have hg1_int : IntegrableOn (g1 a b) (Ioi (0 : ℝ)) volume := by
    simpa [pow_zero, one_mul] using hint0
  have htail : ∫ u in Ioi s, g1 a b u ≤ (b + Real.sqrt a) * J 1 a b := by
    have hle : ∫ u in Ioi s, g1 a b u ≤ ∫ u in Ioi s, (b + Real.sqrt a) * (u ^ 1 * g1 a b u) := by
      refine setIntegral_mono_on (hg1_int.mono_set (Ioi_subset_Ioi hs_pos.le))
        (IntegrableOn.mono_set (hint1.const_mul (b + Real.sqrt a)) (Ioi_subset_Ioi hs_pos.le))
        measurableSet_Ioi ?_
      intro u hu
      have hus : 1 ≤ (b + Real.sqrt a) * u := by
        have hu' : 1 / (b + Real.sqrt a) < u := hu
        have := (div_lt_iff₀ hden_pos).mp hu'
        linarith
      have := mul_le_mul_of_nonneg_right hus (g1_pos a b u).le
      simpa [pow_one, mul_assoc] using this
    have hsub_int : ∫ u in Ioi s, u ^ 1 * g1 a b u ≤ J 1 a b := by
      refine setIntegral_mono_set hint1 ?_ (Eventually.of_forall (Ioi_subset_Ioi hs_pos.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have : 0 ≤ u := le_of_lt hu
      positivity [g1_pos a b u]
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hsub_int hden_pos.le)
  have hhead : ∫ u in Ioc (0 : ℝ) s, g1 a b u ≤ Real.exp (5 / 2 : ℝ) * ∫ u in Ioi s, g1 a b u := by
    have hpt : ∀ u ∈ Ioc (0 : ℝ) s, g1 a b u ≤ Real.exp (5 / 2 : ℝ) * g1 a b (u + s) := by
      intro u hu
      unfold g1
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hu1 : a * u * s ≤ a * s ^ 2 := by
        have := mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ a * s)
        linarith
      linarith [has2, hbs, hu1]
    have hint_shift : IntegrableOn (fun u => g1 a b (u + s)) (Ioc (0 : ℝ) s) volume := by
      exact (Real.continuous_exp.comp (((continuous_const.mul ((continuous_id.add continuous_const).pow 2)).sub
        (continuous_const.mul (continuous_id.add continuous_const))))).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h1 : ∫ u in Ioc (0 : ℝ) s, g1 a b u ≤
        ∫ u in Ioc (0 : ℝ) s, Real.exp (5 / 2 : ℝ) * g1 a b (u + s) :=
      setIntegral_mono_on (hg1_int.mono_set Ioc_subset_Ioi_self)
        (hint_shift.const_mul _) measurableSet_Ioc hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ u in Ioc (0 : ℝ) s, g1 a b (u + s) = ∫ v in Ioc s (2 * s), g1 a b v := by
      rw [← intervalIntegral.integral_of_le hs_pos.le,
        ← intervalIntegral.integral_of_le (by linarith : s ≤ 2 * s)]
      have := intervalIntegral.integral_comp_add_right (f := g1 a b) (a := (0 : ℝ)) (b := s) s
      rw [zero_add, ← two_mul] at this
      exact this
    have h3 : ∫ v in Ioc s (2 * s), g1 a b v ≤ ∫ v in Ioi s, g1 a b v := by
      refine setIntegral_mono_set (hg1_int.mono_set (Ioi_subset_Ioi hs_pos.le)) ?_
        (Eventually.of_forall Ioc_subset_Ioi_self)
      exact Eventually.of_forall (fun v => (g1_pos a b v).le)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
  have hunion : J 0 a b = (∫ u in Ioc (0 : ℝ) s, g1 a b u) + (∫ u in Ioi s, g1 a b u) := by
    have hJ0 : J 0 a b = ∫ u in Ioi (0 : ℝ), g1 a b u := by simp [J]
    rw [hJ0]
    have hset : Ioi (0 : ℝ) = Ioc (0 : ℝ) s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs_pos.le).symm
    rw [hset]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg1_int.mono_set Ioc_subset_Ioi_self) (hg1_int.mono_set (Ioi_subset_Ioi hs_pos.le))
  have hexp52 : Real.exp (5 / 2 : ℝ) + 1 ≤ 22 := by
    have h1 : Real.exp (5 / 2 : ℝ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    linarith [h1, h2, h3, show (2.72 : ℝ) ^ 3 ≤ 21 by norm_num]
  have hcomb : J 0 a b ≤ (Real.exp (5 / 2 : ℝ) + 1) * ((b + Real.sqrt a) * J 1 a b) := by
    calc J 0 a b = (∫ u in Ioc (0 : ℝ) s, g1 a b u) + (∫ u in Ioi s, g1 a b u) := hunion
      _ ≤ Real.exp (5 / 2 : ℝ) * (∫ u in Ioi s, g1 a b u) + (∫ u in Ioi s, g1 a b u) := by
          linarith [hhead]
      _ = (Real.exp (5 / 2 : ℝ) + 1) * (∫ u in Ioi s, g1 a b u) := by ring
      _ ≤ (Real.exp (5 / 2 : ℝ) + 1) * ((b + Real.sqrt a) * J 1 a b) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
  have hJ1_nn : 0 ≤ J 1 a b :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => mul_nonneg (pow_nonneg (le_of_lt hu) 1) (g1_pos a b u).le)
  have hfinal : J 0 a b ≤ 22 * ((b + Real.sqrt a) * J 1 a b) :=
    hcomb.trans (mul_le_mul_of_nonneg_right hexp52 (mul_nonneg hden_pos.le hJ1_nn))
  linarith

/-! ## Section 2: Properties of `Q n`, `quad n`, `dens n`, and Integrability on `orthant n` -/

private lemma Q_symm (n : ℕ) (i j : Fin n) : Q n i j = Q n j i := by
  unfold Q
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, add_comm (i : ℕ) (j : ℕ)]

private lemma Q_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ Q n i j := by
  unfold Q
  split_ifs with h1 h2
  · have : (i : ℕ) < n := i.isLt
    have : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt this
    linarith
  · norm_num
  · norm_num

private lemma Q_diag (n : ℕ) (i : Fin n) : Q n i i = (n : ℝ) - ((i : ℕ) : ℝ) := by
  simp [Q]

private lemma Q_diag_ge_one (n : ℕ) (i : Fin n) : (1 : ℝ) ≤ Q n i i := by
  rw [Q_diag]
  have : (i : ℕ) + 1 ≤ n := i.isLt
  have : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
  linarith

private lemma Q_le_n (n : ℕ) (i j : Fin n) : Q n i j ≤ (n : ℝ) := by
  unfold Q
  split_ifs with h1 h2
  · have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have : 1 ≤ n := by omega
    exact_mod_cast this
  · exact Nat.cast_nonneg n

private lemma Q_offdiag_half (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (hi : (i : ℕ) < n / 2) (hj : (j : ℕ) < n / 2) : Q n i j = 1 := by
  unfold Q
  have hsum : (i : ℕ) + (j : ℕ) + 1 ≤ n := by omega
  simp [hij, hsum]

private lemma orthant_measurable (n : ℕ) : MeasurableSet (orthant n) := by
  have heq : orthant n = Set.univ.pi (fun _ : Fin n => Ici (0 : ℝ)) := by
    ext x; simp [orthant, Pi.le_def]
  rw [heq]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ici)

private lemma quad_eq_diag_add_offdiag (n : ℕ) (x : Fin n → ℝ) :
    quad n x = (∑ i : Fin n, Q n i i * x i ^ 2) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Q n i j * x i * x j := by
  unfold quad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

private lemma quad_ge_diag {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orthant n) :
    ∑ i : Fin n, Q n i i * x i ^ 2 ≤ quad n x := by
  rw [quad_eq_diag_add_offdiag]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Q n i j * x i * x j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Q_nonneg n i j) (hx i)) (hx j)
  linarith

private lemma quad_ge_sum_sq {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orthant n) :
    ∑ i : Fin n, x i ^ 2 ≤ quad n x := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans (quad_ge_diag hx)
  have h1 := Q_diag_ge_one n i
  nlinarith [sq_nonneg (x i)]

private lemma dens_pos (n : ℕ) (x : Fin n → ℝ) : 0 < dens n x := Real.exp_pos _

private lemma dens_continuous (n : ℕ) : Continuous (dens n) := by
  unfold dens quad
  refine Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)).neg.div_const 2)

private lemma dens_le_prod_exp_half {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orthant n) :
    dens n x ≤ ∏ i : Fin n, Real.exp (-(1 / 2 : ℝ) * x i ^ 2) := by
  unfold dens
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h := quad_ge_sum_sq hx
  have heq : ∑ i : Fin n, -(1 / 2 : ℝ) * x i ^ 2 = -(∑ i : Fin n, x i ^ 2) / 2 := by
    rw [← Finset.mul_sum]; ring
  rw [heq]; linarith

private lemma dom_integrable (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(1 / 4 : ℝ) * x i ^ 2)) volume :=
  MeasureTheory.Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4))

private lemma exp_half_le_quarter (u : ℝ) :
    Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * u ^ 2) :=
  Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])

private lemma sq_mul_dens_le_dom {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orthant n) (i : Fin n) :
    x i ^ 2 * dens n x ≤ 4 * ∏ k : Fin n, Real.exp (-(1 / 4 : ℝ) * x k ^ 2) := by
  have hd := dens_le_prod_exp_half hx
  have h1 : x i ^ 2 * dens n x ≤ x i ^ 2 * ∏ k : Fin n, Real.exp (-(1 / 2 : ℝ) * x k ^ 2) :=
    mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  have hsplit : x i ^ 2 * ∏ k : Fin n, Real.exp (-(1 / 2 : ℝ) * x k ^ 2) =
      (x i ^ 2 * Real.exp (-(1 / 2 : ℝ) * x i ^ 2)) *
        ∏ k ∈ Finset.univ.erase i, Real.exp (-(1 / 2 : ℝ) * x k ^ 2) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
  have hsq : x i ^ 2 * Real.exp (-(1 / 2 : ℝ) * x i ^ 2) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * x i ^ 2) := by
    have := mul_sq_exp_le (c := (1 / 2 : ℝ)) (u := x i) (by norm_num)
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at this
    exact this
  have hrest : ∏ k ∈ Finset.univ.erase i, Real.exp (-(1 / 2 : ℝ) * x k ^ 2) ≤
      ∏ k ∈ Finset.univ.erase i, Real.exp (-(1 / 4 : ℝ) * x k ^ 2) :=
    Finset.prod_le_prod (fun k _ => (Real.exp_pos _).le) (fun k _ => exp_half_le_quarter (x k))
  have h2 := mul_le_mul hsq hrest (Finset.prod_nonneg fun k _ => (Real.exp_pos _).le) (by positivity)
  have hrecomb : 4 * Real.exp (-(1 / 4 : ℝ) * x i ^ 2) *
      ∏ k ∈ Finset.univ.erase i, Real.exp (-(1 / 4 : ℝ) * x k ^ 2) =
      4 * ∏ k : Fin n, Real.exp (-(1 / 4 : ℝ) * x k ^ 2) := by
    rw [mul_assoc, Finset.mul_prod_erase (s := Finset.univ)
      (f := fun k : Fin n => Real.exp (-(1 / 4 : ℝ) * x k ^ 2)) (Finset.mem_univ i)]
  linarith

private lemma integrableOn_dens (n : ℕ) :
    IntegrableOn (dens n) (orthant n) volume := by
  refine (dom_integrable n).integrableOn.mono' (dens_continuous n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (orthant_measurable n)] with x hx
  rw [Real.norm_of_nonneg (dens_pos n x).le]
  exact (dens_le_prod_exp_half hx).trans
    (Finset.prod_le_prod (fun k _ => (Real.exp_pos _).le) (fun k _ => exp_half_le_quarter (x k)))

private lemma integrableOn_coord_sq_dens (n : ℕ) (i : Fin n) :
    IntegrableOn (fun x => x i ^ 2 * dens n x) (orthant n) volume := by
  refine ((dom_integrable n).const_mul 4).integrableOn.mono'
    (((continuous_apply i).pow 2).mul (dens_continuous n)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (orthant_measurable n)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (dens_pos n x).le)]
  exact sq_mul_dens_le_dom hx i

private lemma integrableOn_coord_dens (n : ℕ) (i : Fin n) :
    IntegrableOn (fun x => x i * dens n x) (orthant n) volume := by
  refine ((dom_integrable n).const_mul 5).integrableOn.mono'
    ((continuous_apply i).mul (dens_continuous n)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (orthant_measurable n)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (hx i) (dens_pos n x).le)]
  have h1 : x i * dens n x ≤ dens n x + x i ^ 2 * dens n x := by
    nlinarith [sq_nonneg (x i - 1), dens_pos n x]
  have hd : dens n x ≤ ∏ k : Fin n, Real.exp (-(1 / 4 : ℝ) * x k ^ 2) :=
    (dens_le_prod_exp_half hx).trans
      (Finset.prod_le_prod (fun k _ => (Real.exp_pos _).le) (fun k _ => exp_half_le_quarter (x k)))
  linarith [sq_mul_dens_le_dom hx i]

private lemma integrableOn_mul_coord_dens (n : ℕ) (i j : Fin n) :
    IntegrableOn (fun x => x i * x j * dens n x) (orthant n) volume := by
  refine ((dom_integrable n).const_mul 8).integrableOn.mono'
    (((continuous_apply i).mul (continuous_apply j)).mul (dens_continuous n)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (orthant_measurable n)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j)) (dens_pos n x).le)]
  have h1 : x i * x j * dens n x ≤ x i ^ 2 * dens n x + x j ^ 2 * dens n x := by
    nlinarith [sq_nonneg (x i - x j), dens_pos n x]
  linarith [sq_mul_dens_le_dom hx i, sq_mul_dens_le_dom hx j]

private lemma integrableOn_quad_dens (n : ℕ) :
    IntegrableOn (fun x => quad n x * dens n x) (orthant n) volume := by
  have heq : (fun x => quad n x * dens n x) =
      fun x => ∑ i : Fin n, ∑ j : Fin n, Q n i j * (x i * x j * dens n x) := by
    ext x; unfold quad; simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrableOn_mul_coord_dens n i j).const_mul _

private lemma integrableOn_diag_dens (n : ℕ) :
    IntegrableOn (fun x => (∑ i : Fin n, Q n i i * x i ^ 2) * dens n x) (orthant n) volume := by
  have heq : (fun x => (∑ i : Fin n, Q n i i * x i ^ 2) * dens n x) =
      fun x => ∑ i : Fin n, Q n i i * (x i ^ 2 * dens n x) := by
    ext x; simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ => (integrableOn_coord_sq_dens n i).const_mul _

private lemma quad_le_cube {n : ℕ} {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    quad n x ≤ (n : ℝ) ^ 3 := by
  unfold quad
  calc ∑ i : Fin n, ∑ j : Fin n, Q n i j * x i * x j
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, (n : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hQ := Q_le_n n i j
        have hQ0 := Q_nonneg n i j
        have hmul : x i * x j ≤ 1 := by nlinarith [hx0 i, hx1 i, hx0 j, hx1 j]
        nlinarith
    _ = (n : ℝ) ^ 3 := by simp [pow_three]

private lemma integral_dens_pos (n : ℕ) : 0 < ∫ x in orthant n, dens n x := by
  let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Icc (0 : ℝ) 1)
  have hsub : box ⊆ orthant n := fun x hx i => (hx i (mem_univ i)).1
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hbox_vol : volume box = 1 := by
    have hpi : volume box = ∏ _i : Fin n, volume (Icc (0 : ℝ) 1) :=
      MeasureTheory.Measure.pi_pi (fun _ : Fin n => (volume : Measure ℝ)) (fun _ => Icc (0 : ℝ) 1)
    rw [hpi]
    simp [Real.volume_Icc]
  have hlb : ∫ x in box, Real.exp (-((n : ℝ) ^ 3) / 2) ≤ ∫ x in box, dens n x := by
    refine setIntegral_mono_on (integrableOn_const (by rw [hbox_vol]; exact ENNReal.one_ne_top))
      ((integrableOn_dens n).mono_set hsub) hbox_meas ?_
    intro x hx
    unfold dens
    apply Real.exp_le_exp.mpr
    have hq := quad_le_cube (fun i => (hx i (mem_univ i)).1) (fun i => (hx i (mem_univ i)).2)
    linarith
  have hconst : ∫ _x in box, Real.exp (-((n : ℝ) ^ 3) / 2) = Real.exp (-((n : ℝ) ^ 3) / 2) := by
    rw [setIntegral_const, Measure.real_def, hbox_vol]; simp
  have hmono : ∫ x in box, dens n x ≤ ∫ x in orthant n, dens n x :=
    setIntegral_mono_set (integrableOn_dens n) (Eventually.of_forall fun x => (dens_pos n x).le)
      (Eventually.of_forall hsub)
  linarith [Real.exp_pos (-((n : ℝ) ^ 3) / 2)]

private lemma integral_offdiag_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ∫ x in orthant n, (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x := by
  let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Icc (1 / 2 : ℝ) 1)
  have hsub : box ⊆ orthant n := fun x hx i => by linarith [(hx i (mem_univ i)).1]
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hbox_vol : volume box = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    have hpi : volume box = ∏ _i : Fin n, volume (Icc (1 / 2 : ℝ) 1) :=
      MeasureTheory.Measure.pi_pi (fun _ : Fin n => (volume : Measure ℝ)) (fun _ => Icc (1 / 2 : ℝ) 1)
    rw [hpi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hint_off : IntegrableOn (fun x => (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x)
      (orthant n) volume := by
    have heq : (fun x => (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x) =
        fun x => quad n x * dens n x - (∑ i : Fin n, Q n i i * x i ^ 2) * dens n x := by
      ext x; ring
    rw [heq]
    exact (integrableOn_quad_dens n).sub (integrableOn_diag_dens n)
  let c₀ : ℝ := (1 / 4 : ℝ) * Real.exp (-((n : ℝ) ^ 3) / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hlb : ∫ _x in box, c₀ ≤
      ∫ x in box, (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x := by
    refine setIntegral_mono_on (integrableOn_const (by rw [hbox_vol]; exact ENNReal.ofReal_ne_top))
      (hint_off.mono_set hsub) hbox_meas ?_
    intro x hx
    have hx0 : ∀ i, 0 ≤ x i := fun i => by linarith [(hx i (mem_univ i)).1]
    have hx1 : ∀ i, x i ≤ 1 := fun i => (hx i (mem_univ i)).2
    have hq_sub : (1 / 4 : ℝ) ≤ quad n x - ∑ i : Fin n, Q n i i * x i ^ 2 := by
      rw [quad_eq_diag_add_offdiag]
      simp only [add_sub_cancel_left]
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hQ01 : Q n i0 i1 = 1 := by unfold Q; simp [hne, i0, i1]; omega
      have hterm : Q n i0 i1 * x i0 * x i1 ≤
          ∑ j ∈ Finset.univ.erase i0, Q n i0 j * x i0 * x j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (Q_nonneg n i0 j) (hx0 i0)) (hx0 j))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
      have hsum : ∑ j ∈ Finset.univ.erase i0, Q n i0 j * x i0 * x j ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Q n i j * x i * x j :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (Q_nonneg n i j) (hx0 i)) (hx0 j)) (Finset.mem_univ i0)
      have hx0_lo : (1 / 2 : ℝ) ≤ x i0 := (hx i0 (mem_univ i0)).1
      have hx1_lo : (1 / 2 : ℝ) ≤ x i1 := (hx i1 (mem_univ i1)).1
      have hprod : (1 / 4 : ℝ) ≤ Q n i0 i1 * x i0 * x i1 := by
        rw [hQ01, one_mul]; nlinarith
      linarith
    have hd_lo : Real.exp (-((n : ℝ) ^ 3) / 2) ≤ dens n x := by
      unfold dens
      apply Real.exp_le_exp.mpr
      linarith [quad_le_cube hx0 hx1]
    exact mul_le_mul hq_sub hd_lo (Real.exp_pos _).le (by linarith)
  have hconst : ∫ _x in box, c₀ = ((1 / 2 : ℝ) ^ n) * c₀ := by
    rw [setIntegral_const, Measure.real_def, hbox_vol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hmono : ∫ x in box, (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x ≤
      ∫ x in orthant n, (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x := by
    refine setIntegral_mono_set hint_off ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem (orthant_measurable n)] with x hx
    exact mul_nonneg (sub_nonneg.mpr (quad_ge_diag hx)) (dens_pos n x).le
  have hpos : 0 < ((1 / 2 : ℝ) ^ n) * c₀ := by positivity
  linarith

/-! ## Section 3: Fubini Slicing Along Coordinate `i` -/

private def ins {m : ℕ} (i : Fin (m + 1)) (u : ℝ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i u y

private lemma ins_apply_same {m : ℕ} (i : Fin (m + 1)) (u : ℝ) (y : Fin m → ℝ) :
    ins i u y i = u :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i u y

private lemma ins_apply_succAbove {m : ℕ} (i : Fin (m + 1)) (u : ℝ) (y : Fin m → ℝ) (j : Fin m) :
    ins i u y (i.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i u y j

private lemma quad_insertNth {m : ℕ} (i : Fin (m + 1)) (u : ℝ) (y : Fin m → ℝ) :
    quad (m + 1) (ins i u y) =
      Q (m + 1) i i * u ^ 2 +
      2 * (∑ j : Fin m, Q (m + 1) i (i.succAbove j) * y j) * u +
      ∑ j : Fin m, ∑ k : Fin m, Q (m + 1) (i.succAbove j) (i.succAbove k) * y j * y k := by
  unfold quad
  rw [Fin.sum_univ_succAbove _ i]
  simp only [ins_apply_same, ins_apply_succAbove]
  have hrow0 : ∑ j : Fin (m + 1), Q (m + 1) i j * u * ins i u y j =
      Q (m + 1) i i * u ^ 2 + (∑ j : Fin m, Q (m + 1) i (i.succAbove j) * y j) * u := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [ins_apply_same, ins_apply_succAbove, Finset.sum_mul]
    have hsum : ∑ j : Fin m, Q (m + 1) i (i.succAbove j) * u * y j =
        ∑ j : Fin m, Q (m + 1) i (i.succAbove j) * y j * u :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring
  have hrows : ∑ j : Fin m, ∑ k : Fin (m + 1),
      Q (m + 1) (i.succAbove j) k * y j * ins i u y k =
      (∑ j : Fin m, Q (m + 1) i (i.succAbove j) * y j) * u +
      ∑ j : Fin m, ∑ k : Fin m, Q (m + 1) (i.succAbove j) (i.succAbove k) * y j * y k := by
    have hinner : ∀ j : Fin m,
        ∑ k : Fin (m + 1), Q (m + 1) (i.succAbove j) k * y j * ins i u y k =
        Q (m + 1) i (i.succAbove j) * y j * u +
        ∑ k : Fin m, Q (m + 1) (i.succAbove j) (i.succAbove k) * y j * y k := by
      intro j
      rw [Fin.sum_univ_succAbove _ i]
      simp only [ins_apply_same, ins_apply_succAbove, Q_symm (m + 1) (i.succAbove j) i]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hrow0, hrows]; ring

private lemma erase_sum_insertNth {m : ℕ} (i : Fin (m + 1)) (u : ℝ) (y : Fin m → ℝ) :
    ∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * ins i u y j =
      ∑ j : Fin m, Q (m + 1) i (i.succAbove j) * y j := by
  have h1 := Fin.sum_univ_succAbove (fun j : Fin (m + 1) => Q (m + 1) i j * ins i u y j) i
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j : Fin (m + 1) => Q (m + 1) i j * ins i u y j) (Finset.mem_univ i)
  simp only [ins_apply_same, ins_apply_succAbove] at h1 h2
  linarith

private lemma piFinSuccAbove_symm_preimage_orthant {m : ℕ} (i : Fin (m + 1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm ⁻¹' orthant (m + 1) =
      Ici (0 : ℝ) ×ˢ orthant m := by
  ext ⟨u, y⟩
  simp only [mem_preimage, mem_prod, mem_Ici, orthant, Set.mem_ofPred_eq,
    MeasurableEquiv.piFinSuccAbove_symm_apply]
  change (∀ j, 0 ≤ ins i u y j) ↔ 0 ≤ u ∧ ∀ j, 0 ≤ y j
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · simpa [ins_apply_same] using h i
    · simpa [ins_apply_succAbove] using h (i.succAbove j)
  · rintro ⟨hu, hy⟩ j
    by_cases hj : j = i
    · subst hj; simpa [ins_apply_same] using hu
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [ins_apply_succAbove] using hy k

private lemma setIntegral_orthant_slice {m : ℕ} (i : Fin (m + 1))
    {F : (Fin (m + 1) → ℝ) → ℝ} (hF : IntegrableOn F (orthant (m + 1)) volume) :
    ∫ x in orthant (m + 1), F x =
      ∫ y in orthant m, ∫ u in Ioi (0 : ℝ), F (ins i u y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hpre : e.symm ⁻¹' orthant (m + 1) = Ici (0 : ℝ) ×ˢ orthant m :=
    piFinSuccAbove_symm_preimage_orthant i
  have h1 : ∫ p in Ici (0 : ℝ) ×ˢ orthant m, F (e.symm p) = ∫ x in orthant (m + 1), F x := by
    rw [← hpre]
    exact hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding F (orthant (m + 1))
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin m → ℝ) => F (e.symm p))
      (Ici (0 : ℝ) ×ˢ orthant m) volume := by
    rw [← hpre]
    exact (hmp_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  have hint_prod' : Integrable (fun p : ℝ × (Fin m → ℝ) => F (e.symm p))
      ((volume.restrict (Ici (0 : ℝ))).prod (volume.restrict (orthant m))) := by
    rw [Measure.prod_restrict]
    exact hint_prod
  have h2 : ∫ p in Ici (0 : ℝ) ×ˢ orthant m, F (e.symm p) =
      ∫ y in orthant m, ∫ u in Ici (0 : ℝ), F (e.symm (u, y)) := by
    change ∫ p, F (e.symm p) ∂((volume.prod volume).restrict (Ici (0 : ℝ) ×ˢ orthant m)) = _
    rw [← Measure.prod_restrict]
    exact MeasureTheory.integral_prod_symm _ hint_prod'
  rw [← h1, h2]
  refine setIntegral_congr_fun (orthant_measurable m) fun y _ => ?_
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici]
  rfl

private lemma integrableOn_orthant_slice {m : ℕ} (i : Fin (m + 1))
    {F : (Fin (m + 1) → ℝ) → ℝ} (hF : IntegrableOn F (orthant (m + 1)) volume) :
    IntegrableOn (fun y => ∫ u in Ioi (0 : ℝ), F (ins i u y)) (orthant m) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hpre : e.symm ⁻¹' orthant (m + 1) = Ici (0 : ℝ) ×ˢ orthant m :=
    piFinSuccAbove_symm_preimage_orthant i
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin m → ℝ) => F (e.symm p))
      (Ici (0 : ℝ) ×ˢ orthant m) volume := by
    rw [← hpre]
    exact (hmp_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  have hint_prod' : Integrable (fun p : ℝ × (Fin m → ℝ) => F (e.symm p))
      ((volume.restrict (Ici (0 : ℝ))).prod (volume.restrict (orthant m))) := by
    rw [Measure.prod_restrict]
    exact hint_prod
  have hfb : Integrable (fun y => ∫ u in Ici (0 : ℝ), F (e.symm (u, y))) (volume.restrict (orthant m)) :=
    hint_prod'.integral_prod_right
  have heq : (fun y => ∫ u in Ioi (0 : ℝ), F (ins i u y)) =
      fun y => ∫ u in Ici (0 : ℝ), F (e.symm (u, y)) := by
    ext y; rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici]; rfl
  rw [heq]
  exact hfb

private lemma dens_insertNth {m : ℕ} (i : Fin (m + 1)) (u : ℝ) (y : Fin m → ℝ) :
    dens (m + 1) (ins i u y) =
      Real.exp (-(∑ j : Fin m, ∑ k : Fin m,
        Q (m + 1) (i.succAbove j) (i.succAbove k) * y j * y k) / 2) *
      g1 (Q (m + 1) i i) (∑ j : Fin m, Q (m + 1) i (i.succAbove j) * y j) u := by
  unfold dens g1
  rw [quad_insertNth i u y, ← Real.exp_add]
  congr 1; ring

private lemma coord_identities {m : ℕ} (i : Fin (m + 1)) :
    (∫ x in orthant (m + 1),
      (Q (m + 1) i i * x i ^ 2 +
        x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j)) * dens (m + 1) x =
      ∫ x in orthant (m + 1), dens (m + 1) x) ∧
    ((1 / 22 : ℝ) * (∫ x in orthant (m + 1), dens (m + 1) x) ≤
      ((∫ x in orthant (m + 1), dens (m + 1) x) -
        ∫ x in orthant (m + 1), Q (m + 1) i i * x i ^ 2 * dens (m + 1) x) +
      Real.sqrt (Q (m + 1) i i) * ∫ x in orthant (m + 1), x i * dens (m + 1) x) := by
  let a : ℝ := Q (m + 1) i i
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (Q_diag_ge_one (m + 1) i)
  let b : (Fin m → ℝ) → ℝ := fun y => ∑ j : Fin m, Q (m + 1) i (i.succAbove j) * y j
  let w : (Fin m → ℝ) → ℝ := fun y =>
    Real.exp (-(∑ j : Fin m, ∑ k : Fin m,
      Q (m + 1) (i.succAbove j) (i.succAbove k) * y j * y k) / 2)
  have hb_nn : ∀ y ∈ orthant m, 0 ≤ b y := fun y hy =>
    Finset.sum_nonneg fun j _ => mul_nonneg (Q_nonneg (m + 1) i (i.succAbove j)) (hy j)
  have hw_nn : ∀ y, 0 ≤ w y := fun y => (Real.exp_pos _).le
  have hint_dens := integrableOn_dens (m + 1)
  have hint_x2 : IntegrableOn (fun x => a * x i ^ 2 * dens (m + 1) x) (orthant (m + 1)) volume := by
    have heq : (fun x => a * x i ^ 2 * dens (m + 1) x) = fun x => a * (x i ^ 2 * dens (m + 1) x) := by
      ext x; ring
    rw [heq]; exact (integrableOn_coord_sq_dens (m + 1) i).const_mul a
  have hint_x1 := integrableOn_coord_dens (m + 1) i
  have hint_cross : IntegrableOn
      (fun x => x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j) * dens (m + 1) x)
      (orthant (m + 1)) volume := by
    have heq : (fun x => x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j) * dens (m + 1) x) =
        fun x => ∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * (x i * x j * dens (m + 1) x) := by
      ext x; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun j _ => (integrableOn_mul_coord_dens (m + 1) i j).const_mul _
  -- Slice each of the 4 integrals
  have hZ : ∫ x in orthant (m + 1), dens (m + 1) x = ∫ y in orthant m, w y * J 0 a (b y) := by
    rw [setIntegral_orthant_slice i hint_dens]
    refine setIntegral_congr_fun (orthant_measurable m) fun y _ => ?_
    simp_rw [dens_insertNth i _ y]
    rw [integral_const_mul]
    simp [J, a, b, w]
  have hX2 : ∫ x in orthant (m + 1), a * x i ^ 2 * dens (m + 1) x =
      ∫ y in orthant m, w y * (a * J 2 a (b y)) := by
    rw [setIntegral_orthant_slice i hint_x2]
    refine setIntegral_congr_fun (orthant_measurable m) fun y _ => ?_
    have heq : (fun u => a * (ins i u y i) ^ 2 * dens (m + 1) (ins i u y)) =
        fun u => (w y * a) * (u ^ 2 * g1 a (b y) u) := by
      ext u; simp only [ins_apply_same, dens_insertNth i u y]; ring
    rw [heq, integral_const_mul]; simp [J, mul_assoc]
  have hX1 : ∫ x in orthant (m + 1), x i * dens (m + 1) x =
      ∫ y in orthant m, w y * J 1 a (b y) := by
    rw [setIntegral_orthant_slice i hint_x1]
    refine setIntegral_congr_fun (orthant_measurable m) fun y _ => ?_
    have heq : (fun u => ins i u y i * dens (m + 1) (ins i u y)) =
        fun u => w y * (u ^ 1 * g1 a (b y) u) := by
      ext u; simp only [ins_apply_same, dens_insertNth i u y, pow_one]; ring
    rw [heq, integral_const_mul]; rfl
  have hCross : ∫ x in orthant (m + 1),
      x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j) * dens (m + 1) x =
      ∫ y in orthant m, w y * (b y * J 1 a (b y)) := by
    rw [setIntegral_orthant_slice i hint_cross]
    refine setIntegral_congr_fun (orthant_measurable m) fun y _ => ?_
    have heq : (fun u => ins i u y i *
        (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * ins i u y j) * dens (m + 1) (ins i u y)) =
        fun u => (w y * b y) * (u ^ 1 * g1 a (b y) u) := by
      ext u; simp only [ins_apply_same, erase_sum_insertNth, dens_insertNth i u y, pow_one]
      simp only [b]; ring
    rw [heq, integral_const_mul]; simp [J, mul_assoc]
  -- Also integrability of the sliced functions on orthant m (from Fubini)
  have hint_wJ0 : IntegrableOn (fun y => w y * J 0 a (b y)) (orthant m) volume := by
    have h := integrableOn_orthant_slice i hint_dens
    refine h.congr_fun (fun y _ => ?_) (orthant_measurable m)
    dsimp only; simp_rw [dens_insertNth i _ y]; rw [integral_const_mul]; simp [J, a, b, w]
  have hint_wJ2 : IntegrableOn (fun y => w y * (a * J 2 a (b y))) (orthant m) volume := by
    have h := integrableOn_orthant_slice i hint_x2
    refine h.congr_fun (fun y _ => ?_) (orthant_measurable m)
    dsimp only
    have heq : (fun u => a * (ins i u y i) ^ 2 * dens (m + 1) (ins i u y)) =
        fun u => (w y * a) * (u ^ 2 * g1 a (b y) u) := by
      ext u; simp only [ins_apply_same, dens_insertNth i u y]; ring
    rw [heq, integral_const_mul]; simp [J, mul_assoc]
  have hint_wJ1 : IntegrableOn (fun y => w y * J 1 a (b y)) (orthant m) volume := by
    have h := integrableOn_orthant_slice i hint_x1
    refine h.congr_fun (fun y _ => ?_) (orthant_measurable m)
    dsimp only
    have heq : (fun u => ins i u y i * dens (m + 1) (ins i u y)) =
        fun u => w y * (u ^ 1 * g1 a (b y) u) := by
      ext u; simp only [ins_apply_same, dens_insertNth i u y, pow_one]; ring
    rw [heq, integral_const_mul]; rfl
  have hint_wCross : IntegrableOn (fun y => w y * (b y * J 1 a (b y))) (orthant m) volume := by
    have h := integrableOn_orthant_slice i hint_cross
    refine h.congr_fun (fun y _ => ?_) (orthant_measurable m)
    dsimp only
    have heq : (fun u => ins i u y i *
        (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * ins i u y j) * dens (m + 1) (ins i u y)) =
        fun u => (w y * b y) * (u ^ 1 * g1 a (b y) u) := by
      ext u; simp only [ins_apply_same, erase_sum_insertNth, dens_insertNth i u y, pow_one]
      simp only [b]; ring
    rw [heq, integral_const_mul]; simp [J, mul_assoc]
  constructor
  · have hsplit_int : ∫ x in orthant (m + 1),
        (a * x i ^ 2 + x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j)) * dens (m + 1) x =
        (∫ x in orthant (m + 1), a * x i ^ 2 * dens (m + 1) x) +
        (∫ x in orthant (m + 1), x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j) * dens (m + 1) x) := by
      have heq : (fun x => (a * x i ^ 2 + x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j)) * dens (m + 1) x) =
          fun x => a * x i ^ 2 * dens (m + 1) x +
            x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j) * dens (m + 1) x := by
        ext x; ring
      rw [heq, integral_add hint_x2 hint_cross]
    rw [hsplit_int, hX2, hCross, hZ, ← integral_add hint_wJ2 hint_wCross]
    refine setIntegral_congr_fun (orthant_measurable m) fun y hy => ?_
    have hibp := ibp_1d ha (hb_nn y hy)
    calc w y * (a * J 2 a (b y)) + w y * (b y * J 1 a (b y))
        = w y * (a * J 2 a (b y) + b y * J 1 a (b y)) := by ring
      _ = w y * J 0 a (b y) := by rw [hibp]
  · have hint_sub : IntegrableOn (fun y => w y * J 0 a (b y) - w y * (a * J 2 a (b y)))
        (orthant m) volume := hint_wJ0.sub hint_wJ2
    have hint_sq1 : IntegrableOn (fun y => Real.sqrt a * (w y * J 1 a (b y)))
        (orthant m) volume := hint_wJ1.const_mul (Real.sqrt a)
    change (1 / 22 : ℝ) * (∫ x in orthant (m + 1), dens (m + 1) x) ≤
      ((∫ x in orthant (m + 1), dens (m + 1) x) -
        ∫ x in orthant (m + 1), a * x i ^ 2 * dens (m + 1) x) +
      Real.sqrt a * ∫ x in orthant (m + 1), x i * dens (m + 1) x
    rw [hZ, hX2, hX1]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hint_wJ0 hint_wJ2,
      ← integral_add hint_sub hint_sq1]
    refine setIntegral_mono_on (hint_wJ0.const_mul _)
      (hint_sub.add hint_sq1) (orthant_measurable m) ?_
    intro y hy
    have hbd := J_bound_1d ha (hb_nn y hy)
    have hmul := mul_le_mul_of_nonneg_left hbd (hw_nn y)
    linarith

private lemma total_quad_moment {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in orthant n, quad n x * dens n x = (n : ℝ) * ∫ x in orthant n, dens n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsum : ∑ i : Fin (m + 1), ∫ x in orthant (m + 1),
      (Q (m + 1) i i * x i ^ 2 +
        x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j)) * dens (m + 1) x =
      ∑ _i : Fin (m + 1), ∫ x in orthant (m + 1), dens (m + 1) x :=
    Finset.sum_congr rfl fun i _ => (coord_identities i).1
  have hint_term : ∀ i : Fin (m + 1), IntegrableOn
      (fun x => (Q (m + 1) i i * x i ^ 2 +
        x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j)) * dens (m + 1) x)
      (orthant (m + 1)) volume := by
    intro i
    have heq : (fun x => (Q (m + 1) i i * x i ^ 2 +
        x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j)) * dens (m + 1) x) =
        fun x => Q (m + 1) i i * (x i ^ 2 * dens (m + 1) x) +
          ∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * (x i * x j * dens (m + 1) x) := by
      ext x; rw [add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; ring; exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact ((integrableOn_coord_sq_dens (m + 1) i).const_mul _).add
      (integrable_finsetSum _ fun j _ => (integrableOn_mul_coord_dens (m + 1) i j).const_mul _)
  rw [← integral_finsetSum _ (fun i _ => hint_term i)] at hsum
  have hpt : (fun x => ∑ i : Fin (m + 1),
      (Q (m + 1) i i * x i ^ 2 +
        x i * (∑ j ∈ Finset.univ.erase i, Q (m + 1) i j * x j)) * dens (m + 1) x) =
      fun x => quad (m + 1) x * dens (m + 1) x := by
    ext x
    rw [← Finset.sum_mul, quad_eq_diag_add_offdiag, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hpt] at hsum
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

private lemma condMoment_lt_n {n : ℕ} (hn : 2 ≤ n) : condMoment n < (n : ℝ) := by
  unfold condMoment
  have hZ : 0 < ∫ x in orthant n, dens n x := integral_dens_pos n
  rw [div_lt_iff₀ hZ]
  have htot := total_quad_moment (by omega : 1 ≤ n)
  have hoff := integral_offdiag_pos hn
  have hsub : ∫ x in orthant n, (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x =
      (∫ x in orthant n, quad n x * dens n x) -
      (∫ x in orthant n, (∑ i : Fin n, Q n i i * x i ^ 2) * dens n x) := by
    have heq : (fun x => (quad n x - ∑ i : Fin n, Q n i i * x i ^ 2) * dens n x) =
        fun x => quad n x * dens n x - (∑ i : Fin n, Q n i i * x i ^ 2) * dens n x := by
      ext x; ring
    rw [heq, integral_sub (integrableOn_quad_dens n) (integrableOn_diag_dens n)]
  linarith

/-! ## Section 4: Uniform Bound for Large `n` via Cauchy–Schwarz -/

private lemma cauchy_schwarz_orthant {n : ℕ} {S : (Fin n → ℝ) → ℝ}
    (hS : IntegrableOn (fun x => S x * dens n x) (orthant n) volume)
    (hS2 : IntegrableOn (fun x => S x ^ 2 * dens n x) (orthant n) volume) :
    (∫ x in orthant n, S x * dens n x) ^ 2 ≤
      (∫ x in orthant n, S x ^ 2 * dens n x) * (∫ x in orthant n, dens n x) := by
  let A := ∫ x in orthant n, S x ^ 2 * dens n x
  let B := ∫ x in orthant n, S x * dens n x
  let Z := ∫ x in orthant n, dens n x
  have hZ : 0 < Z := integral_dens_pos n
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + Z := by
    intro t
    have hnn : 0 ≤ ∫ x in orthant n, (t * S x - 1) ^ 2 * dens n x :=
      setIntegral_nonneg (orthant_measurable n) (fun x _ => mul_nonneg (sq_nonneg _) (dens_pos n x).le)
    have heq : (fun x => (t * S x - 1) ^ 2 * dens n x) =
        fun x => t ^ 2 * (S x ^ 2 * dens n x) - (2 * t) * (S x * dens n x) + dens n x := by
      ext x; ring
    have hsub_int : IntegrableOn (fun x => t ^ 2 * (S x ^ 2 * dens n x) - (2 * t) * (S x * dens n x))
        (orthant n) volume :=
      (hS2.const_mul (t ^ 2)).sub (hS.const_mul (2 * t))
    rw [heq, integral_add hsub_int (integrableOn_dens n),
      integral_sub (hS2.const_mul (t ^ 2)) (hS.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  change B ^ 2 ≤ A * Z
  have hA_nn : 0 ≤ A := setIntegral_nonneg (orthant_measurable n)
    (fun x _ => mul_nonneg (sq_nonneg _) (dens_pos n x).le)
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · -- If A = 0, then 0 ≤ -2 B t + Z for all t, forcing B = 0!
    have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (Z / B)
      rw [← hA0, zero_mul, zero_sub] at h
      have : 2 * B * (Z / B) = 2 * Z := by field_simp [hB]
      linarith
    rw [hB0, zero_pow (by norm_num)]
    exact mul_nonneg hA_nn hZ.le
  · have h := hquad (B / A)
    have hcalc : A * (B / A) ^ 2 - 2 * B * (B / A) + Z = (A * Z - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

private lemma condMoment_large_le {n : ℕ} (hn : 20000 ≤ n) :
    condMoment n ≤ (19999 / 20000 : ℝ) * (n : ℝ) := by
  obtain ⟨m_pred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let N : ℕ := m_pred + 1
  let h : ℕ := N / 2
  let half : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => (i : ℕ) < h)
  have hhalf_card : half.card = h := by
    have hbij : (Finset.univ : Finset (Fin h)).card = half.card := by
      refine Finset.card_bij (fun (i : Fin h) _ => (⟨i.val, by omega⟩ : Fin N)) ?_ ?_ ?_
      · intro i _; simp [half]
      · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (fun x : Fin N => x.val) heq)
      · intro i hi
        simp only [half, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by ext; rfl⟩
    rw [← hbij, Finset.card_fin]
  let Z : ℝ := ∫ x in orthant N, dens N x
  have hZ : 0 < Z := integral_dens_pos N
  let D : ℝ := ∫ x in orthant N, (∑ i : Fin N, Q N i i * x i ^ 2) * dens N x
  let Δ : ℝ := (N : ℝ) - condMoment N
  have hΔ_eq : Δ * Z = (N : ℝ) * Z - D := by
    simp only [Δ, condMoment, Z, D, sub_mul, div_mul_cancel₀ _ hZ.ne']
  have hΔ_nn : 0 ≤ Δ := by
    have := condMoment_lt_n (by omega : 2 ≤ N)
    linarith
  -- Step 1: For every i : Fin N, 0 ≤ Z - ∫ Q_{ii} x_i^2 * dens
  have hcoord_gap_nn : ∀ i : Fin N,
      0 ≤ Z - ∫ x in orthant N, Q N i i * x i ^ 2 * dens N x := by
    intro i
    have h1 := (coord_identities i).1
    have hint_x2 : IntegrableOn (fun x => Q N i i * x i ^ 2 * dens N x) (orthant N) volume := by
      have heq : (fun x => Q N i i * x i ^ 2 * dens N x) = fun x => Q N i i * (x i ^ 2 * dens N x) := by
        ext x; ring
      rw [heq]; exact (integrableOn_coord_sq_dens N i).const_mul _
    have hint_cr : IntegrableOn
        (fun x => x i * (∑ j ∈ Finset.univ.erase i, Q N i j * x j) * dens N x) (orthant N) volume := by
      have heq : (fun x => x i * (∑ j ∈ Finset.univ.erase i, Q N i j * x j) * dens N x) =
          fun x => ∑ j ∈ Finset.univ.erase i, Q N i j * (x i * x j * dens N x) := by
        ext x; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [heq]; exact integrable_finsetSum _ fun j _ => (integrableOn_mul_coord_dens N i j).const_mul _
    have hsplit : ∫ x in orthant N,
        (Q N i i * x i ^ 2 + x i * (∑ j ∈ Finset.univ.erase i, Q N i j * x j)) * dens N x =
        (∫ x in orthant N, Q N i i * x i ^ 2 * dens N x) +
        (∫ x in orthant N, x i * (∑ j ∈ Finset.univ.erase i, Q N i j * x j) * dens N x) := by
      have heq : (fun x => (Q N i i * x i ^ 2 + x i * (∑ j ∈ Finset.univ.erase i, Q N i j * x j)) * dens N x) =
          fun x => Q N i i * x i ^ 2 * dens N x +
            x i * (∑ j ∈ Finset.univ.erase i, Q N i j * x j) * dens N x := by
        ext x; ring
      rw [heq, integral_add hint_x2 hint_cr]
    have hcr_nn : 0 ≤ ∫ x in orthant N, x i * (∑ j ∈ Finset.univ.erase i, Q N i j * x j) * dens N x :=
      setIntegral_nonneg (orthant_measurable N) fun x hx =>
        mul_nonneg (mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => mul_nonneg (Q_nonneg N i j) (hx j)))
          (dens_pos N x).le
    linarith
  -- Step 2: Sum the 1D lower bound over i ∈ half
  let S : (Fin N → ℝ) → ℝ := fun x => ∑ i ∈ half, x i
  have hS_int : IntegrableOn (fun x => S x * dens N x) (orthant N) volume := by
    have heq : (fun x => S x * dens N x) = fun x => ∑ i ∈ half, x i * dens N x := by
      ext x; simp [S, Finset.sum_mul]
    rw [heq]; exact integrable_finsetSum _ fun i _ => integrableOn_coord_dens N i
  have hS2_int : IntegrableOn (fun x => S x ^ 2 * dens N x) (orthant N) volume := by
    have heq : (fun x => S x ^ 2 * dens N x) =
        fun x => ∑ i ∈ half, ∑ j ∈ half, x i * x j * dens N x := by
      ext x; simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrableOn_mul_coord_dens N i j
  have hsum_lower : ((h : ℝ) / 22) * Z ≤
      Δ * Z + Real.sqrt (N : ℝ) * (∫ x in orthant N, S x * dens N x) := by
    have h1 : ∑ i ∈ half, (1 / 22 : ℝ) * Z ≤
        ∑ i ∈ half, ((Z - ∫ x in orthant N, Q N i i * x i ^ 2 * dens N x) +
          Real.sqrt (N : ℝ) * ∫ x in orthant N, x i * dens N x) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hci := (coord_identities i).2
      have hsq_le : Real.sqrt (Q N i i) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (Q_le_n N i i)
      have hxi_nn : 0 ≤ ∫ x in orthant N, x i * dens N x :=
        setIntegral_nonneg (orthant_measurable N) fun x hx => mul_nonneg (hx i) (dens_pos N x).le
      have hmul := mul_le_mul_of_nonneg_right hsq_le hxi_nn
      linarith
    rw [Finset.sum_const, hhalf_card, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hgap_le : ∑ i ∈ half, (Z - ∫ x in orthant N, Q N i i * x i ^ 2 * dens N x) ≤ Δ * Z := by
      have hsub_le : ∑ i ∈ half, (Z - ∫ x in orthant N, Q N i i * x i ^ 2 * dens N x) ≤
          ∑ i : Fin N, (Z - ∫ x in orthant N, Q N i i * x i ^ 2 * dens N x) :=
        Finset.sum_le_univ_sum_of_nonneg hcoord_gap_nn
      have htot_gap : ∑ i : Fin N, (Z - ∫ x in orthant N, Q N i i * x i ^ 2 * dens N x) = Δ * Z := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hΔ_eq]
        congr 1
        have heq : (fun x => (∑ i : Fin N, Q N i i * x i ^ 2) * dens N x) =
            fun x => ∑ i : Fin N, Q N i i * x i ^ 2 * dens N x := by
          ext x; rw [Finset.sum_mul]
        have hint_i : ∀ i : Fin N, IntegrableOn (fun x => Q N i i * x i ^ 2 * dens N x) (orthant N) volume := by
          intro i
          have : (fun x => Q N i i * x i ^ 2 * dens N x) = fun x => Q N i i * (x i ^ 2 * dens N x) := by
            ext x; ring
          rw [this]; exact (integrableOn_coord_sq_dens N i).const_mul _
        simp only [D, heq, integral_finsetSum _ (fun i _ => hint_i i)]
      linarith
    have hS_eq : ∑ i ∈ half, ∫ x in orthant N, x i * dens N x = ∫ x in orthant N, S x * dens N x := by
      rw [← integral_finsetSum _ (fun i _ => integrableOn_coord_dens N i)]
      congr 1; ext x; simp [S, Finset.sum_mul]
    rw [hS_eq] at h1
    have hmul_eq : (h : ℝ) * ((1 / 22 : ℝ) * Z) = ((h : ℝ) / 22) * Z := by ring
    linarith
  -- Step 3: Bound ∫ S^2 * dens ≤ (2 + Δ) * Z
  have hS2_le : ∫ x in orthant N, S x ^ 2 * dens N x ≤ (2 + Δ) * Z := by
    have hpt : ∀ x ∈ orthant N,
        S x ^ 2 * dens N x ≤
          ((2 / (N : ℝ)) * (∑ i : Fin N, Q N i i * x i ^ 2) +
            (quad N x - ∑ i : Fin N, Q N i i * x i ^ 2)) * dens N x := by
      intro x hx
      refine mul_le_mul_of_nonneg_right ?_ (dens_pos N x).le
      have hS2_expand : S x ^ 2 = (∑ i ∈ half, x i ^ 2) +
          ∑ i ∈ half, ∑ j ∈ half.erase i, x i * x j := by
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.add_sum_erase _ _ hi]; ring
      have hdiag_le : ∑ i ∈ half, x i ^ 2 ≤ (2 / (N : ℝ)) * ∑ i : Fin N, Q N i i * x i ^ 2 := by
        rw [Finset.mul_sum]
        have h1 : ∑ i ∈ half, x i ^ 2 ≤ ∑ i ∈ half, (2 / (N : ℝ)) * (Q N i i * x i ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [half, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hQ_lo : (N : ℝ) / 2 ≤ Q N i i := by
            rw [Q_diag]
            have : 2 * (i : ℕ) ≤ N := by omega
            have : 2 * ((i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
            linarith
          have h1 : (1 : ℝ) ≤ (2 / (N : ℝ)) * Q N i i := by
            have hNpos : (0 : ℝ) < N := by positivity
            rw [show (2 / (N : ℝ)) * Q N i i = Q N i i / ((N : ℝ) / 2) by field_simp [hNpos.ne']]
            exact (one_le_div (by positivity)).mpr hQ_lo
          have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (x i))
          linarith
        refine h1.trans (Finset.sum_le_univ_sum_of_nonneg fun i => ?_)
        exact mul_nonneg (by positivity) (mul_nonneg (Q_nonneg N i i) (sq_nonneg _))
      have hoff_le : ∑ i ∈ half, ∑ j ∈ half.erase i, x i * x j ≤
          quad N x - ∑ i : Fin N, Q N i i * x i ^ 2 := by
        rw [quad_eq_diag_add_offdiag]; simp only [add_sub_cancel_left]
        have h1 : ∑ i ∈ half, ∑ j ∈ half.erase i, x i * x j ≤
            ∑ i ∈ half, ∑ j ∈ Finset.univ.erase i, Q N i j * x i * x j := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hsub : half.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ _)
          have h2 : ∑ j ∈ half.erase i, x i * x j = ∑ j ∈ half.erase i, Q N i j * x i * x j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hi' : (i : ℕ) < h := (Finset.mem_filter.mp hi).2
            have hj' : (j : ℕ) < h := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
            rw [Q_offdiag_half N hji.symm hi' hj', one_mul]
          rw [h2]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (mul_nonneg (Q_nonneg N i j) (hx i)) (hx j)
        exact h1.trans (Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (Q_nonneg N i j) (hx i)) (hx j))
      linarith
    have hint_rhs : IntegrableOn
        (fun x => ((2 / (N : ℝ)) * (∑ i : Fin N, Q N i i * x i ^ 2) +
          (quad N x - ∑ i : Fin N, Q N i i * x i ^ 2)) * dens N x) (orthant N) volume := by
      have heq : (fun x => ((2 / (N : ℝ)) * (∑ i : Fin N, Q N i i * x i ^ 2) +
          (quad N x - ∑ i : Fin N, Q N i i * x i ^ 2)) * dens N x) =
          fun x => (2 / (N : ℝ)) * ((∑ i : Fin N, Q N i i * x i ^ 2) * dens N x) +
            (quad N x * dens N x - (∑ i : Fin N, Q N i i * x i ^ 2) * dens N x) := by
        ext x; ring
      rw [heq]
      exact ((integrableOn_diag_dens N).const_mul _).add
        ((integrableOn_quad_dens N).sub (integrableOn_diag_dens N))
    have hmono := setIntegral_mono_on hS2_int hint_rhs (orthant_measurable N) hpt
    have heval : ∫ x in orthant N, ((2 / (N : ℝ)) * (∑ i : Fin N, Q N i i * x i ^ 2) +
        (quad N x - ∑ i : Fin N, Q N i i * x i ^ 2)) * dens N x =
        (2 / (N : ℝ)) * D + ((N : ℝ) * Z - D) := by
      have heq : (fun x => ((2 / (N : ℝ)) * (∑ i : Fin N, Q N i i * x i ^ 2) +
          (quad N x - ∑ i : Fin N, Q N i i * x i ^ 2)) * dens N x) =
          fun x => (2 / (N : ℝ)) * ((∑ i : Fin N, Q N i i * x i ^ 2) * dens N x) +
            (quad N x * dens N x - (∑ i : Fin N, Q N i i * x i ^ 2) * dens N x) := by
        ext x; ring
      have hint_sub : IntegrableOn (fun x => quad N x * dens N x - (∑ i : Fin N, Q N i i * x i ^ 2) * dens N x)
          (orthant N) volume :=
        (integrableOn_quad_dens N).sub (integrableOn_diag_dens N)
      rw [heq, integral_add ((integrableOn_diag_dens N).const_mul _) hint_sub,
        integral_const_mul, integral_sub (integrableOn_quad_dens N) (integrableOn_diag_dens N),
        total_quad_moment (by omega : 1 ≤ N)]
    have hD_le : D ≤ (N : ℝ) * Z := by linarith [hΔ_eq, mul_nonneg hΔ_nn hZ.le]
    have h2D : (2 / (N : ℝ)) * D ≤ 2 * Z := by
      have hNpos : (0 : ℝ) < N := by positivity
      have := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ 2 / N)
      have heq : (2 / (N : ℝ)) * ((N : ℝ) * Z) = 2 * Z := by field_simp [hNpos.ne']
      linarith
    linarith
  -- Step 4: Combine Cauchy-Schwarz with hsum_lower to deduce Δ ≥ N / 20000
  have hCS := cauchy_schwarz_orthant hS_int hS2_int
  let E_S : ℝ := (∫ x in orthant N, S x * dens N x) / Z
  have hES_sq : E_S ^ 2 ≤ 2 + Δ := by
    have h1 : (∫ x in orthant N, S x * dens N x) ^ 2 ≤ (2 + Δ) * Z ^ 2 := by
      calc (∫ x in orthant N, S x * dens N x) ^ 2
          ≤ (∫ x in orthant N, S x ^ 2 * dens N x) * Z := hCS
        _ ≤ ((2 + Δ) * Z) * Z := mul_le_mul_of_nonneg_right hS2_le hZ.le
        _ = (2 + Δ) * Z ^ 2 := by ring
    simp only [E_S, div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hZ)).mpr h1
  have hES_nn : 0 ≤ E_S :=
    div_nonneg (setIntegral_nonneg (orthant_measurable N) fun x hx =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hx i) (dens_pos N x).le) hZ.le
  have hES_le : E_S ≤ Real.sqrt (2 + Δ) := by
    rw [← Real.sqrt_sq hES_nn]
    exact Real.sqrt_le_sqrt hES_sq
  have hmain_ineq : (h : ℝ) / 22 ≤ Δ + Real.sqrt (N : ℝ) * Real.sqrt (2 + Δ) := by
    have h1 : ((h : ℝ) / 22) * Z ≤ (Δ + Real.sqrt (N : ℝ) * E_S) * Z := by
      have heq : (Δ + Real.sqrt (N : ℝ) * E_S) * Z =
          Δ * Z + Real.sqrt (N : ℝ) * (∫ x in orthant N, S x * dens N x) := by
        simp only [E_S]; field_simp [hZ.ne']
      linarith
    have h2 : (h : ℝ) / 22 ≤ Δ + Real.sqrt (N : ℝ) * E_S :=
      le_of_mul_le_mul_right h1 hZ
    have h3 : Real.sqrt (N : ℝ) * E_S ≤ Real.sqrt (N : ℝ) * Real.sqrt (2 + Δ) :=
      mul_le_mul_of_nonneg_left hES_le (Real.sqrt_nonneg _)
    linarith
  have hN_ge : (20000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hh_ge : (N : ℝ) / 45 ≤ (h : ℝ) / 22 := by
    have : N ≤ 2 * h + 1 := by omega
    have hR : (N : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hΔ_ge : (N : ℝ) / 20000 ≤ Δ := by
    by_contra hlt
    have hΔ_lt : Δ < (N : ℝ) / 20000 := lt_of_not_ge hlt
    have h2Δ : 2 + Δ ≤ (3 / 20000 : ℝ) * (N : ℝ) := by linarith
    have hprod_sq : (Real.sqrt (N : ℝ) * Real.sqrt (2 + Δ)) ^ 2 ≤ ((1 / 80 : ℝ) * (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left h2Δ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      have hcoeff : (3 / 20000 : ℝ) * (N : ℝ) ^ 2 ≤ ((1 / 80 : ℝ) * (N : ℝ)) ^ 2 := by
        have hsq_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
        have hnum := mul_le_mul_of_nonneg_right (by norm_num : (3 / 20000 : ℝ) ≤ (1 / 80 : ℝ) ^ 2) hsq_nn
        have heq : ((1 / 80 : ℝ) * (N : ℝ)) ^ 2 = (1 / 80 : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
        linarith
      linarith [show (N : ℝ) * ((3 / 20000 : ℝ) * (N : ℝ)) = (3 / 20000 : ℝ) * (N : ℝ) ^ 2 by ring]
    have hprod_le : Real.sqrt (N : ℝ) * Real.sqrt (2 + Δ) ≤ (1 / 80 : ℝ) * (N : ℝ) := by
      have h1 : Real.sqrt ((Real.sqrt (N : ℝ) * Real.sqrt (2 + Δ)) ^ 2) ≤
          Real.sqrt (((1 / 80 : ℝ) * (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_sq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    linarith
  simp only [Δ] at hΔ_ge
  linarith

private lemma main_proof : type_of% @OMA.S_mo_473857.main := by
  let S : Finset ℕ := Finset.Ico 2 20000
  have hS_ne : S.Nonempty := ⟨2, by simp [S]⟩
  let ε_small : ℝ := S.sup' hS_ne (fun n => condMoment n / (n : ℝ))
  have hε_small_lt : ε_small < 1 := by
    rw [Finset.sup'_lt_iff]
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_lt_one hn_pos]
    exact condMoment_lt_n hn2
  refine ⟨max (19999 / 20000 : ℝ) ε_small, max_lt (by norm_num) hε_small_lt, ?_⟩
  intro n hn
  by_cases hbig : 20000 ≤ n
  · exact (condMoment_large_le hbig).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
  · have hmem : n ∈ S := Finset.mem_Ico.mpr ⟨hn, lt_of_not_ge hbig⟩
    have hle : condMoment n / (n : ℝ) ≤ ε_small := Finset.le_sup' (fun k => condMoment k / (k : ℝ)) hmem
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : condMoment n ≤ ε_small * (n : ℝ) := (div_le_iff₀ hn_pos).mp hle
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))

end OMA.P_mo_473857

theorem OMA.solution : type_of% @OMA.S_mo_473857.main :=
  OMA.P_mo_473857.main_proof

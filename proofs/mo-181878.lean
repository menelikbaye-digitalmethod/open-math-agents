import OMAStatements.S_mo_181878
open Real

-- Problem: The uniform integrability of exponential of Poisson process
-- Upstream: formal-conjectures statements/mo-181878.lean:0 (declaration OMA.S_mo_181878.main)
-- Credit: @labachevskij
-- Refutation: the family is not uniformly integrable. With intensity 1, the event
-- N_r >= 3r/2 has probability at most 10/r (Chernoff), yet the martingale
-- X_r = exp (N_r - r (e - 1)) keeps at least 1 - 5/r of its mass (which is 1) on it.

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Nat

namespace OMA.Poi

lemma mgf_hasSum (r : ℝ≥0) (c : ℝ) :
    HasSum (fun n : ℕ => exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * exp (c * n))
      (exp ((r : ℝ) * (exp c - 1))) := by
  have h := (hasSum_one_poissonMeasure (r * (exp c).toNNReal)).mul_left
    (exp ((r : ℝ) * (exp c - 1)))
  rw [mul_one] at h
  have hc : (((exp c).toNNReal : ℝ≥0) : ℝ) = exp c :=
    coe_toNNReal _ (exp_pos c).le
  have hfun : (fun n : ℕ => exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * exp (c * n)) =
      fun n : ℕ => exp ((r : ℝ) * (exp c - 1)) *
        (exp (-((r * (exp c).toNNReal : ℝ≥0) : ℝ)) *
          ((r * (exp c).toNNReal : ℝ≥0) : ℝ) ^ n / (n ! : ℝ)) := by
    funext n
    have h1 : exp (-(r : ℝ)) =
        exp ((r : ℝ) * (exp c - 1)) * exp (-((r : ℝ) * exp c)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (c * (n : ℝ)) = exp c ^ n := by
      rw [mul_comm, exp_nat_mul]
    rw [NNReal.coe_mul, hc, mul_pow, h1, h2]
    ring
  rw [hfun]
  exact h

lemma integrable_exp (r : ℝ≥0) (c : ℝ) :
    Integrable (fun n : ℕ => exp (c * n)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (mgf_hasSum r c).summable.congr fun n => ?_
  rw [norm_of_nonneg (exp_pos _).le]

lemma integral_exp (r : ℝ≥0) (c : ℝ) :
    ∫ n : ℕ, exp (c * n) ∂(poissonMeasure r) = exp ((r : ℝ) * (exp c - 1)) := by
  rw [integral_poissonMeasure' (integrable_exp r c)]
  simpa only [smul_eq_mul] using (mgf_hasSum r c).tsum_eq

lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1 / x := by
  rw [exp_neg, one_div]
  exact inv_anti₀ hx (by linarith [add_one_le_exp x])

lemma exp_half_lt : exp (1 / 2 : ℝ) < 33 / 20 := by
  have h1 := exp_one_lt_d9
  have h2 : exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) = exp 1 := by
    rw [← exp_add]; norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

/-- The exponential martingale at time `r`, as a function of the value of `N r`. -/
noncomputable def g (r : ℝ≥0) (k : ℕ) : ℝ :=
  exp ((k : ℝ) - ((1 : ℝ≥0) : ℝ) * (r : ℝ) * (exp 1 - 1))

/-- The large-deviation event `N r ≥ 3r/2`, written so that Markov applies directly. -/
def A (r : ℝ≥0) : Set ℕ := {k | exp (3 / 4 * (r : ℝ)) ≤ exp (1 / 2 * (k : ℝ))}

lemma g_eq (r : ℝ≥0) :
    g r = fun k : ℕ => exp (-((r : ℝ) * (exp 1 - 1))) * exp (1 * (k : ℝ)) := by
  ext k
  rw [g, ← exp_add]; congr 1; push_cast; ring

lemma g_integrable (r : ℝ≥0) : Integrable (g r) (poissonMeasure r) := by
  rw [g_eq]; exact (integrable_exp r 1).const_mul _

lemma g_integral (r : ℝ≥0) : ∫ k, g r k ∂(poissonMeasure r) = 1 := by
  rw [g_eq, integral_const_mul, integral_exp, ← exp_add]
  simp

lemma prob_A_le (r : ℝ≥0) (hr : 0 < (r : ℝ)) : (poissonMeasure r).real (A r) ≤ 10 / (r : ℝ) := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := poissonMeasure r)
    (f := fun k : ℕ => exp (1 / 2 * (k : ℝ)))
    (Eventually.of_forall fun k => (exp_pos _).le) (integrable_exp r (1 / 2))
    (exp (3 / 4 * (r : ℝ)))
  rw [integral_exp] at hm
  have hA : (poissonMeasure r).real (A r) ≤
      exp ((r : ℝ) * (exp (1 / 2) - 1)) * exp (-(3 / 4 * (r : ℝ))) := by
    have hpos := exp_pos (3 / 4 * (r : ℝ))
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hm
  rw [← exp_add] at hA
  refine hA.trans (le_trans (exp_le_exp.mpr ?_) ((exp_neg_le_inv (x := (r : ℝ) / 10) (by positivity)).trans (by rw [one_div_div])))
  nlinarith [exp_half_lt]

lemma compl_le (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    ∫ k in (A r)ᶜ, g r k ∂(poissonMeasure r) ≤ 5 / (r : ℝ) := by
  have hA : MeasurableSet (A r) := .of_discrete
  have h1 : ∫ k in (A r)ᶜ, g r k ∂(poissonMeasure r) ≤
      ∫ _k in (A r)ᶜ, exp (-((r : ℝ) / 5)) ∂(poissonMeasure r) := by
    refine setIntegral_mono_on (g_integrable r).integrableOn
      (integrableOn_const (measure_ne_top _ _)) hA.compl fun k hk => ?_
    have hk' : (1 / 2 * (k : ℝ)) < 3 / 4 * (r : ℝ) := by
      have : ¬ exp (3 / 4 * (r : ℝ)) ≤ exp (1 / 2 * (k : ℝ)) := hk
      rwa [not_le, exp_lt_exp] at this
    rw [g]
    apply exp_le_exp.mpr
    have he := exp_one_gt_d9
    push_cast
    nlinarith
  rw [setIntegral_const, smul_eq_mul] at h1
  have h2 : (poissonMeasure r).real (A r)ᶜ ≤ 1 := measureReal_le_one
  have h3 : exp (-((r : ℝ) / 5)) ≤ 5 / (r : ℝ) :=
    (exp_neg_le_inv (x := (r : ℝ) / 5) (by positivity)).trans (by rw [one_div_div])
  have h4 : 0 ≤ exp (-((r : ℝ) / 5)) := (exp_pos _).le
  have h5 : 0 ≤ (poissonMeasure r).real (A r)ᶜ := measureReal_nonneg
  nlinarith

lemma on_A_ge (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    1 - 5 / (r : ℝ) ≤ ∫ k in A r, g r k ∂(poissonMeasure r) := by
  have hA : MeasurableSet (A r) := .of_discrete
  have h := integral_add_compl hA (g_integrable r)
  rw [g_integral] at h
  linarith [compl_le r hr]

end OMA.Poi

open OMA.Poi in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181878.main) := by
  intro hmain
  have hUI := hmain (ℝ≥0 → ℕ) (Measure.infinitePi (fun t : ℝ≥0 => poissonMeasure t)) 1 one_pos
    (fun t ω => ω t) (fun t => measurable_pi_apply t)
    (fun t => by rw [one_mul]; exact Measure.infinitePi_map_eval (fun t : ℝ≥0 => poissonMeasure t) t)
  obtain ⟨δ, hδ, hδs⟩ := hUI.2.1 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hr0 : (0 : ℝ) ≤ 10 / δ + 20 := by positivity
  set r : ℝ≥0 := ⟨10 / δ + 20, hr0⟩ with hrdef
  have hrval : (r : ℝ) = 10 / δ + 20 := rfl
  have hrpos : 0 < (r : ℝ) := by rw [hrval]; positivity
  have hA : MeasurableSet (A r) := .of_discrete
  have hNr : Measurable (fun ω : ℝ≥0 → ℕ => ω r) := measurable_pi_apply r
  have hmap : (Measure.infinitePi (fun t : ℝ≥0 => poissonMeasure t)).map (fun ω => ω r) =
      poissonMeasure r := Measure.infinitePi_map_eval (fun t : ℝ≥0 => poissonMeasure t) r
  -- the event has small probability
  have hsmall : (Measure.infinitePi (fun t : ℝ≥0 => poissonMeasure t)) ((fun ω => ω r) ⁻¹' A r) ≤
      ENNReal.ofReal δ := by
    rw [← Measure.map_apply hNr hA, hmap, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((prob_A_le r hrpos).trans ?_)
    rw [hrval, div_le_iff₀ (by positivity)]
    have : δ * (10 / δ) = 10 := by field_simp
    nlinarith
  have hle := hδs r _ (hNr hA) hsmall
  -- but it carries most of the mass of the martingale
  have hind : ((fun ω : ℝ≥0 → ℕ => ω r) ⁻¹' A r).indicator
      (fun ω : ℝ≥0 → ℕ => exp (((ω r : ℕ) : ℝ) - ((1 : ℝ≥0) : ℝ) * (r : ℝ) * (exp 1 - 1))) =
      (A r).indicator (g r) ∘ (fun ω : ℝ≥0 → ℕ => ω r) := by
    funext ω
    change ((fun ω : ℝ≥0 → ℕ => ω r) ⁻¹' A r).indicator (g r ∘ fun ω : ℝ≥0 → ℕ => ω r) ω = _
    rw [Set.indicator_comp_right]
    rfl
  have hgi : Integrable ((A r).indicator (g r)) (poissonMeasure r) :=
    (g_integrable r).indicator hA
  rw [hind, ← eLpNorm_map_measure (by rw [hmap]; exact hgi.aestronglyMeasurable) hNr.aemeasurable,
    hmap, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hgi] at hle
  have hnorm : (fun k => ‖(A r).indicator (g r) k‖) = (A r).indicator (g r) := by
    funext k
    exact norm_of_nonneg (Set.indicator_nonneg (fun k _ => (exp_pos _).le) k)
  rw [hnorm, integral_indicator hA, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  have hge := on_A_ge r hrpos
  have h5 : 5 / (r : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hrpos, hrval]
    have : 0 < 10 / δ := by positivity
    linarith
  linarith

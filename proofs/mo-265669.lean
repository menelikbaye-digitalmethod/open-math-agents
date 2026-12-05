import OMAStatements.S_mo_265669

open MeasureTheory Complex ComplexConjugate OMA.S_mo_265669
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_265669.main := by
  intro f g hf hg he
  let e (t x : ℝ) := exp (((t * x : ℝ) : ℂ) * I)
  have hi (t : ℝ) {v : ℝ → ℂ} (hv : Integrable v) :
      Integrable (fun x => e t x * v x) :=
    hv.bdd_mul (c := 1) (by dsimp [e]; fun_prop)
      (Filter.Eventually.of_forall fun x => (norm_exp_ofReal_mul_I _).le)
  let T (v : ℝ → ℂ) (t : ℝ) := ∫ x, e t x * v x
  have real_unique (r : ℝ → ℝ) (hr : Integrable r) (hz : ∀ t, T (fun x => (r x : ℂ)) t = 0) :
      ∀ᵐ x ∂volume, r x = 0 := by
    let p (x : ℝ) := max (r x) 0
    let n (x : ℝ) := max (-r x) 0
    have hp : Integrable p := hr.pos_part
    have hn : Integrable n := hr.neg.pos_part
    have hp0 (x) : 0 ≤ p x := le_max_right _ _
    have hn0 (x) : 0 ≤ n x := le_max_right _ _
    let D (v : ℝ → ℝ) := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (v x))
    have finiteD (v : ℝ → ℝ) (hv : Integrable v) (hnn : ∀ x, 0 ≤ v x) : IsFiniteMeasure (D v) :=
      isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hv.1
        (Filter.Eventually.of_forall hnn)).2 hv)
    letI := finiteD p hp hp0
    letI := finiteD n hn hn0
    have evalD (v : ℝ → ℝ) (hv : Integrable v) (hnn : ∀ x, 0 ≤ v x) (t : ℝ) :
        charFun (D v) t = T (fun x => (v x : ℂ)) t := by
      rw [charFun_apply]
      unfold D
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hv.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp [e, Real.inner_apply, ENNReal.toReal_ofReal (hnn x), Complex.real_smul, mul_comm]
    have hd : D p = D n := by
      apply Measure.ext_of_charFun
      funext t
      rw [evalD p hp hp0, evalD n hn hn0, ← sub_eq_zero]
      change (∫ x, e t x * (p x : ℂ)) - (∫ x, e t x * (n x : ℂ)) = 0
      calc
        _ = ∫ x, e t x * (p x : ℂ) - e t x * (n x : ℂ) := (integral_sub (hi t hp.ofReal) (hi t hn.ofReal)).symm
        _ = T (fun x => (r x : ℂ)) t := ?_
        _ = 0 := hz t
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      have hpn : p x - n x = r x := by dsimp [p,n]; grind
      dsimp only
      rw [← mul_sub, ← Complex.ofReal_sub, hpn]
    have hh := (withDensity_eq_iff_of_sigmaFinite hp.aemeasurable.ennreal_ofReal
      hn.aemeasurable.ennreal_ofReal).mp hd
    filter_upwards [hh] with x hx
    have hpn := congrArg ENNReal.toReal hx
    change (ENNReal.ofReal (p x)).toReal = (ENNReal.ofReal (n x)).toReal at hpn
    rw [ENNReal.toReal_ofReal (hp0 x), ENNReal.toReal_ofReal (hn0 x)] at hpn
    dsimp [p,n] at hpn
    grind
  have real_zero (v : ℝ → ℂ) (hv : Integrable v) (hz : ∀ t, T v t = 0) :
      ∀ᵐ x ∂volume, (v x).re = 0 := by
    have hc (t x : ℝ) : conj (e (-t) x) = e t x := by
      simp [e, ← exp_conj]
    have zero_conj (t : ℝ) : ∫ x, conj (e (-t) x * v x) = 0 := by
      rw [integral_conj]
      change conj (T v (-t)) = 0
      rw [hz, map_zero]
    apply real_unique _ hv.re
    intro t
    have h := integral_add (hi t hv)
      (RCLike.conjCLE.toContinuousLinearMap.integrable_comp (hi (-t) hv))
    have h2 : (∫ x, e t x * v x + conj (e (-t) x * v x)) = 0 := by
      calc
        _ = T v t + ∫ x, conj (e (-t) x * v x) := h
        _ = 0 := by rw [hz, zero_conj, add_zero]
    have point (x : ℝ) :
        e t x * v x + conj (e (-t) x * v x) = 2 * (e t x * ((v x).re : ℂ)) := by
      rw [map_mul, hc, ← mul_add, add_conj]
      push_cast
      ring
    simp_rw [point] at h2
    rw [integral_const_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let v := fun x => f x - g x
  have hv : Integrable v := hf.sub hg
  have hz (t : ℝ) : T v t = 0 := by
    have h := he (-t)
    simp only [transform, neg_neg] at h
    calc
      _ = ∫ x, e t x * f x - e t x * g x := by simp only [T, v, mul_sub]
      _ = T f t - T g t := integral_sub (hi t hf) (hi t hg)
      _ = 0 := sub_eq_zero.mpr h
  have hI (t : ℝ) : T (fun x => I * v x) t = 0 := by
    simp only [T, mul_left_comm (e t _) I, integral_const_mul]
    change I * T v t = 0
    rw [hz, mul_zero]
  filter_upwards [real_zero v hv hz, real_zero _ (hv.const_mul I) hI] with x hx hy
  apply Complex.ext
  · simpa [v, sub_eq_zero] using hx
  · symm
    simpa [v, mul_re, sub_eq_zero] using hy

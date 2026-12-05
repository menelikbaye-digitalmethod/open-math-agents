import OMAStatements.S_mo_334030

-- Problem: mo-334030 (statement written in this run, statements/mo-334030.lean)
-- Credit: @julianibarz

open MeasureTheory ProbabilityTheory Polynomial Filter Set
open scoped NNReal

namespace OMA.Mo334030

noncomputable def hp (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

lemma hp_lower (d : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ B : ℝ, ∀ x : ℝ, B ≤ (hp d).eval x := by
  have hmon : (hp d).Monic := (hermite_monic d).map _
  have hdeg : (hp d).natDegree = d := by
    unfold hp
    rw [natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) (Int.cast_injective (α := ℝ)),
      natDegree_hermite]
  have htop : Tendsto (fun x ↦ (hp d).eval x) atTop atTop :=
    (hp d).tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (by simpa only [hdeg] using hd)) (by simp [hmon.leadingCoeff])
  let q : ℝ[X] := (hp d).comp (-X)
  have hqdeg : q.natDegree = d := by simp [q, natDegree_comp, hdeg]
  have hqlead : q.leadingCoeff = 1 := by
    dsimp [q]
    rw [leadingCoeff_comp (by simp), hmon.leadingCoeff, hdeg]
    simpa using he.neg_pow (1 : ℝ)
  have hqt : Tendsto (fun x ↦ q.eval x) atTop atTop :=
    q.tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (by simpa only [hqdeg] using hd)) (by simp [hqlead])
  obtain ⟨b, hb⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (0 : ℝ))
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hqt.eventually_ge_atTop (0 : ℝ))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -a) (b := b)).bddBelow_image
    (hp d).continuous.continuousOn
  refine ⟨min 0 B, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-a) b
  · exact (min_le_right _ _).trans (hB ⟨x, hx, rfl⟩)
  apply (min_le_left _ _).trans
  by_cases hxb : b ≤ x
  · exact hb x hxb
  have hxa : a ≤ -x := by
    by_contra! h
    exact hx ⟨by linarith, le_of_not_ge hxb⟩
  simpa [q, eval_comp] using ha (-x) hxa

lemma hp_weight (d : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, 0 ≤ 1 + e * (hp d).eval x := by
  obtain ⟨B, hB⟩ := hp_lower d hd he
  let e : ℝ := (1 + |B|)⁻¹
  have he' : 0 < e := by dsimp [e]; positivity
  refine ⟨e, he', fun x ↦ ?_⟩
  have h : -1 ≤ e * (hp d).eval x := by
    dsimp [e]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [neg_abs_le B, hB x]
  linarith

noncomputable def g (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma g_deriv (x : ℝ) : HasDerivAt g (-x * g x) x := by
  unfold g gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h := (((hasDerivAt_id x).pow 2).neg.div_const (2 : ℝ)).exp.const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)
  simp only [id_eq, Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one, mul_one] at h
  have hh : -x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-(2 * x) / 2)) := by ring
  rw [hh]
  exact h

lemma exp_poly_gauss_integrable (t : ℝ) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x) * (p.eval x * g x)) := by
  have h (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * Real.exp (t * x)) (gaussianReal 0 1) :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (X := fun x : ℝ ↦ x) (by simp) n
  have h' : Integrable (fun x : ℝ ↦ p.eval x * Real.exp (t * x)) (gaussianReal 0 1) := by
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact integrable_finsetSum _ (fun n _ ↦ by
      simpa only [mul_assoc] using (h n).const_mul (p.coeff n))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at h'
  have hh := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mp h'
  apply hh.congr
  filter_upwards [] with x
  simp only [toReal_gaussianPDF, smul_eq_mul, g]
  ring

lemma hermite_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x ↦ (hp n).eval x * g x) (-((hp (n + 1)).eval x * g x)) x := by
  have h := ((hp n).hasDerivAt x).mul (g_deriv x)
  have hh : hp (n + 1) = X * hp n - (hp n).derivative := by
    simp [hp, hermite_succ, derivative_map]
  have hz : -((hp (n + 1)).eval x * g x) =
      (hp n).derivative.eval x * g x + (hp n).eval x * (-x * g x) := by
    rw [hh]
    simp only [eval_sub, eval_mul, eval_X]
    ring
  rw [hz]
  exact h

lemma hermite_integral (t : ℝ) (n : ℕ) :
    (∫ x : ℝ, Real.exp (t * x) * ((hp n).eval x * g x)) =
      t ^ n * Real.exp (t ^ 2 / 2) := by
  induction n with
  | zero =>
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    rw [mgf, integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    simpa [hp, hermite_zero, g, mul_comm] using h
  | succ n ih =>
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x : ℝ ↦ Real.exp (t * x)) (u' := fun x ↦ t * Real.exp (t * x))
      (v := fun x ↦ (hp n).eval x * g x)
      (v' := fun x ↦ -((hp (n + 1)).eval x * g x))
      (fun x _ ↦ by simpa [mul_comm] using (((hasDerivAt_id x).const_mul t).exp))
      (fun x _ ↦ hermite_deriv n x)
      (by
        apply (exp_poly_gauss_integrable t (hp (n + 1))).neg.congr
        filter_upwards [] with x
        simp only [Pi.mul_apply, Pi.neg_apply, mul_neg])
      (by
        apply ((exp_poly_gauss_integrable t (hp n)).const_mul t).congr
        filter_upwards [] with x
        simp only [Pi.mul_apply, mul_assoc])
      (exp_poly_gauss_integrable t (hp n))
    simp only [mul_neg, integral_neg, mul_assoc, integral_const_mul, ih] at h
    rw [pow_succ']
    linarith

noncomputable def law (d : ℕ) (e : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal ((1 + e * (hp d).eval x) * g x))

lemma law_integrable_exp (d : ℕ) (e : ℝ)
    (hw : ∀ x : ℝ, 0 ≤ 1 + e * (hp d).eval x) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (law d e) := by
  have hg : ∀ x, 0 ≤ g x := gaussianPDFReal_nonneg _ _
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal ((1 + e * (hp d).eval x) * g x)) := by
    have := (hp d).continuous.measurable
    have := measurable_gaussianPDFReal 0 1
    unfold g
    fun_prop
  rw [law, integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (hw _) (hg _))]
  have h := exp_poly_gauss_integrable t (1 + C e * hp d)
  simp only [eval_add, eval_one, eval_mul, eval_C] at h
  simpa only [mul_comm] using h

lemma law_mgf (d : ℕ) (e : ℝ)
    (hw : ∀ x : ℝ, 0 ≤ 1 + e * (hp d).eval x) (t : ℝ) :
    mgf id (law d e) t = (1 + e * t ^ d) * Real.exp (t ^ 2 / 2) := by
  have hg : ∀ x, 0 ≤ g x := gaussianPDFReal_nonneg _ _
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal ((1 + e * (hp d).eval x) * g x)) := by
    have := (hp d).continuous.measurable
    have := measurable_gaussianPDFReal 0 1
    unfold g
    fun_prop
  rw [mgf, law, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (hw _) (hg _))]
  have h0 := exp_poly_gauss_integrable t (hp 0)
  have he := (exp_poly_gauss_integrable t (hp d)).const_mul e
  calc
    _ = ∫ x : ℝ, Real.exp (t * x) * ((hp 0).eval x * g x) +
          e * (Real.exp (t * x) * ((hp d).eval x * g x)) := by
      congr 1 with x
      simp [hp, hermite_zero]
      ring
    _ = _ := by
      rw [integral_add h0 he, integral_const_mul, hermite_integral, hermite_integral]
      ring

lemma law_probability (d : ℕ) (hd : 0 < d) (e : ℝ)
    (hw : ∀ x : ℝ, 0 ≤ 1 + e * (hp d).eval x) :
    IsProbabilityMeasure (law d e) := by
  have h := law_mgf d e hw 0
  rw [mgf_zero'] at h
  simp [zero_pow hd.ne'] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

lemma law_interior (d : ℕ) (e : ℝ)
    (hw : ∀ x : ℝ, 0 ≤ 1 + e * (hp d).eval x) :
    interior (integrableExpSet id (law d e)) = univ := by
  suffices integrableExpSet id (law d e) = univ by rw [this, interior_univ]
  exact Set.eq_univ_of_forall (law_integrable_exp d e hw)

end OMA.Mo334030

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal
open OMA.S_mo_334030

namespace OMA.Mo334030

lemma cum_eq_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : 0 ∈ interior (integrableExpSet id μ)) {F L : ℝ → ℝ}
    (hF : mgf id μ = F) (hFs : ContDiff ℝ ⊤ F) (hLs : ContDiff ℝ ⊤ L)
    (hder : deriv F = L * F) (n : ℕ) :
    cum μ (n + 1) = iteratedDeriv n L 0 := by
  have hm (k : ℕ) : iteratedDeriv k F 0 = mom μ k := by
    rw [← hF]
    exact iteratedDeriv_mgf_zero hμ k
  have hm0 : mom μ 0 = 1 := by simp [mom]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hv := iteratedDeriv_mul (x := (0 : ℝ)) (n := n)
      (hLs.contDiffAt.of_le le_top) (hFs.contDiffAt.of_le le_top)
    have hh : iteratedDeriv (n + 1) F 0 = iteratedDeriv n (L * F) 0 := by
      rw [iteratedDeriv_succ', hder]
    rw [hv, Finset.sum_range_succ, hm, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_self, hm, hm0, mul_one] at hh
    simp only [hm] at hh
    rw [cum, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ (n.choose k : ℝ) * cum μ (k + 1) * mom μ (n - k))]
    have hsum :
        ∑ k ∈ Finset.range n, (n.choose k : ℝ) * cum μ (k + 1) * mom μ (n - k) =
        ∑ k ∈ Finset.range n, (n.choose k : ℝ) * iteratedDeriv k L 0 * mom μ (n - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih k (Finset.mem_range.mp hk)]
    rw [hsum, hh]
    ring

noncomputable def W (d : ℕ) (e : ℝ) (x : ℝ) : ℝ := 1 + e * x ^ d

noncomputable def R (d : ℕ) (e : ℝ) (x : ℝ) : ℝ := (e * d) * x ^ (d - 1) / W d e x

noncomputable def G (d : ℕ) (e : ℝ) (x : ℝ) : ℝ := W d e x * Real.exp (x ^ 2 / 2)

lemma W_pos {d : ℕ} (he : Even d) {e : ℝ} (he' : 0 < e) (x : ℝ) :
    0 < W d e x := by
  have : 0 ≤ x ^ d := he.pow_nonneg x
  unfold W
  positivity

lemma smooth_W (d : ℕ) (e : ℝ) : ContDiff ℝ ⊤ (W d e) := by
  unfold W
  fun_prop

lemma smooth_R {d : ℕ} (he : Even d) {e : ℝ} (he' : 0 < e) :
    ContDiff ℝ ⊤ (R d e) := by
  unfold R
  exact ContDiff.div (by fun_prop) (smooth_W d e) (fun x ↦ (W_pos he he' x).ne')

lemma smooth_G (d : ℕ) (e : ℝ) : ContDiff ℝ ⊤ (G d e) :=
  (smooth_W d e).mul (by fun_prop)

lemma deriv_G {d : ℕ} (he : Even d) {e : ℝ} (he' : 0 < e) :
    deriv (G d e) = (fun x ↦ x + R d e x) * G d e := by
  ext x
  have hW : HasDerivAt (W d e) ((e * d) * x ^ (d - 1)) x := by
    unfold W
    simpa only [Pi.pow_apply, id_eq, mul_one, mul_assoc] using
      (((hasDerivAt_id x).pow d).const_mul e).const_add 1
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2 / 2))
      (Real.exp (x ^ 2 / 2) * x) x := by
    have hx := ((hasDerivAt_id x).pow 2).div_const (2 : ℝ)
    have hcoef : ((2 : ℝ) * id x ^ (2 - 1 : ℕ) * 1) / 2 = x := by
      simp only [id_eq, show 2 - 1 = 1 by decide, pow_one, mul_one]
      ring
    rw [Nat.cast_ofNat, hcoef] at hx
    exact hx.exp
  have hh := (hW.mul hexp).deriv
  change deriv (G d e) x = _
  rw [show deriv (G d e) x = _ from hh]
  simp only [Pi.mul_apply, G, R]
  field_simp [(W_pos he he' x).ne']
  ring

lemma W_deriv_zero {d n : ℕ} (hn : n ≠ 0) (e : ℝ) :
    iteratedDeriv n (W d e) 0 = if n = d then e * (d.factorial : ℝ) else 0 := by
  unfold W
  rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hn), iteratedDeriv_const_mul_field e (fun x : ℝ ↦ x ^ d),
    iteratedDeriv_fun_pow_zero]
  split <;> simp_all

lemma R_deriv_relation {d n : ℕ} (hd : 0 < d) (he : Even d) {e : ℝ} (he' : 0 < e) :
    (∑ i ∈ Finset.range n, (n.choose i : ℝ) * iteratedDeriv i (R d e) 0 *
        iteratedDeriv (n - i) (W d e) 0) + iteratedDeriv n (R d e) 0 =
      if n = d - 1 then (e * (d : ℝ)) * ((d - 1).factorial : ℝ) else 0 := by
  have hprod : R d e * W d e = fun x ↦ (e * (d : ℝ)) * x ^ (d - 1) := by
    ext x
    exact div_mul_cancel₀ _ (W_pos he he' x).ne'
  have h := iteratedDeriv_mul (x := (0 : ℝ)) (n := n)
    ((smooth_R he he').contDiffAt.of_le le_top) ((smooth_W d e).contDiffAt.of_le le_top)
  rw [hprod, iteratedDeriv_const_mul_field (e * (d : ℝ)) (fun x : ℝ ↦ x ^ (d - 1)),
    iteratedDeriv_fun_pow_zero,
    Finset.sum_range_succ] at h
  have hW0 : W d e 0 = 1 := by simp [W, zero_pow hd.ne']
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
    hW0, mul_one] at h
  by_cases hn : n = d - 1 <;> simpa [hn] using h.symm

lemma R_vanish {d : ℕ} (hd : 0 < d) (he : Even d) {e : ℝ} (he' : 0 < e) (n : ℕ)
    (hn : ¬ d ∣ n + 1) : iteratedDeriv n (R d e) 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hne : n ≠ d - 1 := by
      intro h
      apply hn
      rw [show n + 1 = d by omega]
    have hh := R_deriv_relation (n := n) hd he he'
    rw [if_neg hne] at hh
    have hz : (∑ i ∈ Finset.range n, (n.choose i : ℝ) * iteratedDeriv i (R d e) 0 *
        iteratedDeriv (n - i) (W d e) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [W_deriv_zero (by omega)]
      split_ifs with hij
      · have hnd : ¬ d ∣ i + 1 := by
          intro h
          apply hn
          rw [show n + 1 = i + 1 + d by omega]
          exact dvd_add h (dvd_refl d)
        rw [ih i hi' hnd, mul_zero, zero_mul]
      · rw [mul_zero]
    rwa [hz, zero_add] at hh

lemma R_first {d : ℕ} (hd : 0 < d) (he : Even d) {e : ℝ} (he' : 0 < e) :
    iteratedDeriv (d - 1) (R d e) 0 = (e * (d : ℝ)) * ((d - 1).factorial : ℝ) := by
  have hh := R_deriv_relation (n := d - 1) hd he he'
  rw [if_pos rfl] at hh
  have hz : (∑ i ∈ Finset.range (d - 1), ((d - 1).choose i : ℝ) * iteratedDeriv i (R d e) 0 *
      iteratedDeriv (d - 1 - i) (W d e) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [W_deriv_zero (by omega), if_neg (by omega), mul_zero]
  rwa [hz, zero_add] at hh

lemma gaussian_cum {m : ℝ} {v : ℝ≥0} {d : ℕ} (hd : 2 < d) :
    cum (gaussianReal m v) d = 0 := by
  let F : ℝ → ℝ := fun x ↦ Real.exp (m * x + (v : ℝ) * x ^ 2 / 2)
  let L : ℝ → ℝ := fun x ↦ (v : ℝ) * x + m
  have hder : deriv F = L * F := by
    ext x
    have h := (((hasDerivAt_id x).const_mul m).add
      ((((hasDerivAt_id x).pow 2).const_mul (v : ℝ)).div_const 2)).exp.deriv
    change deriv F x = _
    rw [show deriv F x = _ from h]
    simp [L, F]
    ring
  have h := cum_eq_deriv (μ := gaussianReal m v) (by simp) mgf_id_gaussianReal
    (show ContDiff ℝ ⊤ F by unfold F; fun_prop)
    (show ContDiff ℝ ⊤ L by unfold L; fun_prop) hder (d - 1)
  rw [show d - 1 + 1 = d by omega] at h
  rw [h]
  unfold L
  rw [show (fun x : ℝ ↦ (v : ℝ) * x + m) = fun x ↦ m + (v : ℝ) * x by
    ext x; ring]
  rw [iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field (v : ℝ) (fun x : ℝ ↦ x),
    iteratedDeriv_fun_id_zero, if_neg (by omega)]
  simp

end OMA.Mo334030
namespace OMA.Mo334030

open MeasureTheory ProbabilityTheory Finset
open OMA.S_mo_334030
open scoped NNReal

lemma law_cum {d : ℕ} (hd : 0 < d) (he : Even d) {e : ℝ} (he' : 0 < e)
    (hw : ∀ x : ℝ, 0 ≤ 1 + e * (hp d).eval x) (n : ℕ) :
    cum (law d e) (n + 1) = (if n = 1 then 1 else 0) + iteratedDeriv n (R d e) 0 := by
  let := law_probability d hd e hw
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (law d e)) := by
    rw [law_interior d e hw]; trivial
  rw [cum_eq_deriv h0 (funext (law_mgf d e hw)) (smooth_G d e)
    ((show ContDiff ℝ ⊤ (fun x : ℝ ↦ x) by fun_prop).add (smooth_R he he'))
    (deriv_G he he')]
  rw [iteratedDeriv_fun_add (by fun_prop) ((smooth_R he he').contDiffAt.of_le le_top),
    iteratedDeriv_fun_id_zero]

lemma ncard_cum_le {μ : Measure ℝ} {d : ℕ}
    (h : ∀ i : ℕ, 0 < i → cum μ i ≠ 0 → i = 2 ∨ d ∣ i) (N : ℕ) :
    ({i : ℕ | i ∈ Finset.Icc 1 N ∧ cum μ i ≠ 0}).ncard ≤ N / d + 2 := by
  classical
  let s := (Finset.Icc 1 N).filter fun i ↦ cum μ i ≠ 0
  have hs : ({i : ℕ | i ∈ Finset.Icc 1 N ∧ cum μ i ≠ 0}) = (s : Set ℕ) := by
    ext i
    simp [s]
  rw [hs, Set.ncard_coe_finset]
  let t := (Finset.range (N / d + 1)).image fun i ↦ d * i
  have hsub : s ⊆ insert 2 t := by
    intro i hi
    have hs' := Finset.mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hs'.1
    rcases h i hlo hs'.2 with rfl | hi'
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i / d,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hhi)),
        Nat.mul_div_cancel' hi'⟩
  calc
    s.card ≤ (insert 2 t).card := Finset.card_le_card hsub
    _ ≤ t.card + 1 := Finset.card_insert_le _ _
    _ ≤ N / d + 2 := by
      have hh : t.card ≤ (Finset.range (N / d + 1)).card := Finset.card_image_le
      rw [Finset.card_range] at hh
      omega

end OMA.Mo334030

open MeasureTheory ProbabilityTheory OMA.S_mo_334030 OMA.Mo334030

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334030.main) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / c)
  let d := 2 * (k + 2)
  have hd : 2 < d := by dsimp [d]; omega
  have he : Even d := ⟨k + 2, by dsimp [d]; omega⟩
  have hcd : 2 < c * (d : ℝ) := by
    have hk' := (div_lt_iff₀ hc).mp hk
    have hkd : (k : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show k ≤ d by dsimp [d]; omega)
    exact (by simpa only [mul_comm] using hk' : 2 < c * (k : ℝ)).trans_le (mul_le_mul_of_nonneg_left hkd hc.le)
  obtain ⟨e, he', hw⟩ := hp_weight d (by omega) he
  have hprob := law_probability d (by omega) e hw
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (law d e)) := by
    rw [law_interior d e hw]; trivial
  have hmoment (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (law d e) := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 n
  have hnongauss (m : ℝ) (v : NNReal) : law d e ≠ gaussianReal m v := by
    intro hEq
    have hfirst := law_cum (show 0 < d by omega) he he' hw (d - 1)
    rw [show d - 1 + 1 = d by omega, hEq, gaussian_cum hd, if_neg (by omega),
      zero_add, R_first (by omega) he he'] at hfirst
    have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hfp : 0 < ((d - 1).factorial : ℝ) := by positivity
    exact (mul_pos (mul_pos he' hdp) hfp).ne' hfirst.symm
  have hsparse (i : ℕ) (hi : 0 < i) (hi' : cum (law d e) i ≠ 0) :
      i = 2 ∨ d ∣ i := by
    by_contra! hno
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact hi' (by
      rw [law_cum (show 0 < d by omega) he he' hw, if_neg (by omega),
        R_vanish (by omega) he he' n hno.2, zero_add])
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / c)
  obtain ⟨N, hNN, hbound⟩ := h (law d e) hprob hmoment hnongauss N₀
  have hlarge : 4 < c * (N : ℝ) := by
    have hcast : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (hN₀.trans_le hcast)
  have hcard := ncard_cum_le hsparse N
  have hcard' : c * (N : ℝ) ≤ (N / d : ℕ) + (2 : ℝ) := by
    exact hbound.trans (by exact_mod_cast hcard)
  have hdiv : (((N / d : ℕ) : ℝ) * d) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N d
  have ha := mul_le_mul_of_nonneg_left hdiv hc.le
  have hb := mul_le_mul_of_nonneg_left hcd.le (show (0 : ℝ) ≤ (N / d : ℕ) by positivity)
  linarith only [hlarge, hcard', show 2 * ((N / d : ℕ) : ℝ) ≤ c * N by nlinarith only [ha, hb]]

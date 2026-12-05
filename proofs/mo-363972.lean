import OMAStatements.S_mo_363972
import Mathlib

namespace OMA.W226B
open MeasureTheory ProbabilityTheory

lemma gint (r : ℝ) (hr : r < 1/2) :
    ∫ x, Real.exp (r * (x^2 - 1)) ∂(gaussianReal 0 1) =
      Real.exp (-r) / Real.sqrt (1 - 2*r) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (r * (x^2 - 1)) =
      ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-r)) * Real.exp (-(1/2 - r) * x^2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_gaussian]
  have hp : (0:ℝ) < 1 - 2*r := by linarith
  have e1 : Real.pi / (1/2 - r) = (2 * Real.pi) / (1 - 2*r) := by
    field_simp
  rw [e1, Real.sqrt_div (by positivity)]
  have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have : Real.sqrt (1 - 2*r) ≠ 0 := by positivity
  field_simp

lemma gint_pos (r : ℝ) (hr : r < 1/2) :
    Integrable (fun x : ℝ => Real.exp (r * (x^2 - 1))) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [gint r hr]
  have hp : (0:ℝ) < 1 - 2*r := by linarith
  positivity

lemma lowm (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1/16) :
    Real.exp (x^2/2) ≤ Real.exp (-x) / Real.sqrt (1 - 2*x) := by
  have key : 1 - 2*x ≤ Real.exp (-(2*x + x^2)) := by
    have hy0 : 0 < 2*x + x^2 := by positivity
    have hb := Real.exp_bound (x := -(2*x + x^2)) (by rw [abs_neg, abs_of_pos hy0]; nlinarith) (n := 3) (by norm_num)
    rw [abs_neg, abs_of_pos hy0] at hb
    have hb1 := (abs_le.mp hb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb1
    norm_num at hb1
    have e2 : -x^2 + -(2*x) = -(2*x + x^2) := by ring
    rw [e2] at hb1
    have hpoly : (2*x + x^2)^3 * (2/9) ≤ (-(2*x + x^2))^2/2 - x^2 := by
      nlinarith [mul_pos h0 h0, pow_pos h0 3, pow_pos h0 4, pow_pos h0 5, pow_pos h0 6]
    nlinarith [sq_nonneg x, mul_pos h0 h0, pow_pos h0 3, pow_pos h0 4, pow_pos h0 5, pow_pos h0 6]
  have hs : Real.sqrt (1 - 2*x) ≤ Real.exp (-x - x^2/2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]
    convert key using 2
    push_cast
    ring
  have hp : 0 < Real.sqrt (1 - 2*x) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hp]
  calc Real.exp (x^2/2) * Real.sqrt (1 - 2*x) ≤ Real.exp (x^2/2) * Real.exp (-x - x^2/2) :=
        mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf

lemma upM (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1/16) :
    Real.exp (-(2*x)) / Real.sqrt (1 - 2*(2*x)) ≤ Real.exp (16 * x^2) := by
  have key : Real.exp (-(4*x + 32*x^2)) ≤ 1 - 4*x := by
    have h := Real.add_one_le_exp (4*x + 32*x^2)
    have hp : 0 < Real.exp (4*x + 32*x^2) := Real.exp_pos _
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' hp]
    nlinarith [mul_pos h0 h0, pow_pos h0 3]
  have hs : Real.exp (-2*x - 16*x^2) ≤ Real.sqrt (1 - 2*(2*x)) := by
    apply Real.le_sqrt_of_sq_le
    rw [← Real.exp_nat_mul]
    convert key using 1
    · congr 1; push_cast; ring
    · ring
  have hp : 0 < Real.sqrt (1 - 2*(2*x)) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ hp]
  calc Real.exp (-(2*x)) = Real.exp (16 * x^2) * Real.exp (-2*x - 16*x^2) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (16 * x^2) * Real.sqrt (1 - 2*(2*x)) :=
        mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

lemma mgfZ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Xk : Ω → ℝ) (hm : Measurable Xk)
    (hl : P.map Xk = gaussianReal 0 1) (ak r : ℝ) (h : r * ak < 1/2) :
    ∫ ω, Real.exp (r * (ak * (Xk ω ^ 2 - 1))) ∂P =
        Real.exp (-(r*ak)) / Real.sqrt (1 - 2*(r*ak)) ∧
    Integrable (fun ω => Real.exp (r * (ak * (Xk ω ^ 2 - 1)))) P := by
  have hf : (fun ω => Real.exp (r * (ak * (Xk ω ^ 2 - 1)))) =
      (fun x : ℝ => Real.exp ((r*ak) * (x^2-1))) ∘ Xk := by
    funext ω; simp only [Function.comp]; ring_nf
  rw [hf]
  constructor
  · have := integral_map (μ := P) hm.aemeasurable
      (f := fun x : ℝ => Real.exp ((r*ak) * (x^2-1)))
      (Continuous.aestronglyMeasurable (by fun_prop))
    rw [hl, gint _ h] at this
    rw [Function.comp_def, ← this]
  · apply Integrable.comp_measurable _ hm
    rw [hl]; exact gint_pos _ h

end OMA.W226B

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_363972.main := by
  refine ⟨1/2^22, by norm_num, ?_⟩
  intro n hn a ha Ω _ P _ X hXm hind hlaw
  have hSpos : 0 < ∑ k, a k ^ 2 :=
    Finset.sum_pos (fun k _ => pow_pos (ha k) 2) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set S := ∑ k, a k ^ 2 with hS
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  have hs2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hSpos.le
  set s := Real.sqrt S with hs_def
  set t := 1/(16*s) with ht_def
  have ht : 0 < t := by positivity
  have hak : ∀ k, a k ≤ s := fun k => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun k => a k ^ 2) (fun j _ => sq_nonneg (a j)) (Finset.mem_univ k))
  have hx : ∀ k, 0 < t * a k ∧ t * a k ≤ 1/16 := by
    intro k
    refine ⟨mul_pos ht (ha k), ?_⟩
    rw [ht_def, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [hak k]
  have hsum : ∑ k, (t * a k)^2 = 1/256 := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, ← hS, ← hs2, ht_def]
    field_simp
    ring
  have hZm : ∀ k, Measurable (fun ω => a k * (X k ω ^ 2 - 1)) := fun k => by
    have := hXm k; fun_prop
  have hZind : iIndepFun (fun k ω => a k * (X k ω ^ 2 - 1)) P :=
    hind.comp (fun k x => a k * (x^2 - 1)) (fun k => by fun_prop)
  have hE : ∀ r : ℝ, ∫ ω, Real.exp (r * ∑ k, a k * (X k ω ^ 2 - 1)) ∂P =
      ∏ k, ∫ ω, Real.exp (r * (a k * (X k ω ^ 2 - 1))) ∂P := by
    intro r
    have := hZind.mgf_sum (t := r) hZm Finset.univ
    simpa [mgf, Finset.sum_apply] using this
  have hI : ∀ r : ℝ, (∀ k, r * a k < 1/2) →
      Integrable (fun ω => Real.exp (r * ∑ k, a k * (X k ω ^ 2 - 1))) P := by
    intro r hr
    have := hZind.integrable_exp_mul_sum (t := r) hZm (s := Finset.univ)
      (fun k _ => (OMA.W226B.mgfZ Ω P (X k) (hXm k) (hlaw k) (a k) r (hr k)).2)
    simpa [Finset.sum_apply] using this
  have hEW : Real.exp (1/512) ≤ ∫ ω, Real.exp (t * ∑ k, a k * (X k ω ^ 2 - 1)) ∂P := by
    rw [hE]
    have e : Real.exp (1/512) = ∏ k, Real.exp ((t * a k)^2/2) := by
      rw [← Real.exp_sum, ← Finset.sum_div, hsum]; norm_num
    rw [e]
    apply Finset.prod_le_prod (fun k _ => (Real.exp_pos _).le)
    intro k _
    rw [(OMA.W226B.mgfZ Ω P (X k) (hXm k) (hlaw k) (a k) t (by linarith [(hx k).2])).1]
    exact OMA.W226B.lowm _ (hx k).1 (hx k).2
  have hEW2 : ∫ ω, Real.exp ((2*t) * ∑ k, a k * (X k ω ^ 2 - 1)) ∂P ≤ Real.exp (1/16) := by
    rw [hE]
    have e : Real.exp (1/16) = ∏ k, Real.exp (16 * (t * a k)^2) := by
      rw [← Real.exp_sum, ← Finset.mul_sum, hsum]; norm_num
    rw [e]
    apply Finset.prod_le_prod (fun k _ => integral_nonneg (fun _ => (Real.exp_pos _).le))
    intro k _
    rw [(OMA.W226B.mgfZ Ω P (X k) (hXm k) (hlaw k) (a k) (2*t) (by nlinarith [(hx k).2])).1]
    have e2 : 2 * t * a k = 2 * (t * a k) := by ring
    rw [e2]
    exact OMA.W226B.upM _ (hx k).1 (hx k).2
  have hint1 := hI t (fun k => by linarith [(hx k).2])
  have hint2 := hI (2*t) (fun k => by nlinarith [(hx k).2])
  set Yf : Ω → ℝ := fun ω => ∑ k, a k * (X k ω ^ 2 - 1) with hYf
  have hYm : Measurable Yf := by
    rw [hYf]; have := hXm; fun_prop
  set L := Real.exp (1/1024) with hL
  set A := {ω | L < Real.exp (t * Yf ω)} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hpt : ∀ ω, Real.exp (t * Yf ω) ≤
      (L + (1/4096) * Real.exp ((2*t) * Yf ω)) + A.indicator (fun _ => (1024:ℝ)) ω := by
    intro ω
    have e2 : Real.exp ((2*t) * Yf ω) = Real.exp (t * Yf ω)^2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hL0 : 0 < L := Real.exp_pos _
    rw [e2]
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      nlinarith [sq_nonneg (Real.exp (t * Yf ω) / 2048 - 1)]
    · rw [Set.indicator_of_notMem h]
      have h' : Real.exp (t * Yf ω) ≤ L := not_lt.mp h
      nlinarith [sq_nonneg (Real.exp (t * Yf ω))]
  have hf3 : Integrable (fun ω => Real.exp ((2*t) * Yf ω)) P := hint2
  have hf0 : Integrable (fun ω => Real.exp (t * Yf ω)) P := hint1
  have hf1 : Integrable (fun ω => L + (1/4096) * Real.exp ((2*t) * Yf ω)) P :=
    (integrable_const L).add (hf3.const_mul (1/4096))
  have hf2 : Integrable (fun ω => A.indicator (fun _ => (1024:ℝ)) ω) P :=
    (integrable_const _).indicator hAm
  have hRint : Integrable (fun ω => (L + (1/4096) * Real.exp ((2*t) * Yf ω)) +
      A.indicator (fun _ => (1024:ℝ)) ω) P := hf1.add hf2
  have hmono := integral_mono hf0 hRint hpt
  have hR : ∫ ω, ((L + (1/4096) * Real.exp ((2*t) * Yf ω)) + A.indicator (fun _ => (1024:ℝ)) ω) ∂P
      = L + (1/4096) * (∫ ω, Real.exp ((2*t) * Yf ω) ∂P) + P.real A * 1024 := by
    rw [integral_add hf1 hf2, integral_add (integrable_const L) (hf3.const_mul (1/4096)),
      integral_const, integral_const_mul, integral_indicator_const _ hAm]
    simp [smul_eq_mul]
  rw [hR] at hmono
  have hLd : L + 1/1024 ≤ Real.exp (1/512) := by
    have h1 : Real.exp (1/512) = L * Real.exp (1/1024) := by rw [hL, ← Real.exp_add]; norm_num
    have h2 := Real.add_one_le_exp (1/1024 : ℝ)
    have h3 : 1 ≤ L := Real.one_le_exp (by norm_num)
    rw [h1]; nlinarith
  have h16 : Real.exp (1/16) ≤ 2 := by
    have h2 := Real.add_one_le_exp (-(1/16) : ℝ)
    have h3 : Real.exp (1/16) * Real.exp (-(1/16)) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1/16 : ℝ)]
  have hPA : 1/2^21 ≤ P.real A := by nlinarith
  have hsub : A ⊆ {ω | ∑ k, a k * (X k ω) ^ 2 > ∑ k, a k + 1/2^22 * s} := by
    intro ω hω
    simp only [hA, Set.mem_ofPred_eq] at hω
    have h1 : 1/1024 < t * Yf ω := Real.exp_lt_exp.mp hω
    have h2 : Yf ω = ∑ k, a k * (X k ω) ^ 2 - ∑ k, a k := by
      simp only [hYf, mul_sub, mul_one, Finset.sum_sub_distrib]
    have h3 : s / 64 < Yf ω := by
      rw [ht_def] at h1
      rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at h1
      linarith
    simp only [Set.mem_ofPred_eq]
    nlinarith
  have := measureReal_mono hsub (μ := P)
  show P.real _ > 1/2^22
  linarith


import OMAStatements.S_mo_437075

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.P_mo_437075

open OMA.S_mo_437075

lemma moment_le (μ ν : Measure ℝ) (x : ℝ) :
    ∫⁻ a, ENNReal.ofReal |a - x| ∂μ ≤ W1 μ ν + ∫⁻ b, ENNReal.ofReal |b - x| ∂ν := by
  rw [← tsub_le_iff_right]
  refine le_iInf₂ fun π hπ => ?_
  rw [tsub_le_iff_right]
  obtain ⟨rfl, rfl⟩ := hπ
  have hm : Measurable fun a : ℝ => ENNReal.ofReal |a - x| := by fun_prop
  calc ∫⁻ a, ENNReal.ofReal |a - x| ∂(π.map Prod.fst)
      = ∫⁻ p, ENNReal.ofReal |p.1 - x| ∂π := lintegral_map hm measurable_fst
    _ ≤ ∫⁻ p, (ENNReal.ofReal |p.1 - p.2| + ENNReal.ofReal |p.2 - x|) ∂π := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |p.1 - x| = |(p.1 - p.2) + (p.2 - x)| := by ring_nf
          _ ≤ |p.1 - p.2| + |p.2 - x| := abs_add_le _ _
    _ = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂π + ∫⁻ p, ENNReal.ofReal |p.2 - x| ∂π :=
        lintegral_add_right _ (by fun_prop)
    _ = _ := by rw [lintegral_map hm measurable_snd]

lemma moment_gauss (x r : ℝ) (hr : 0 ≤ r) (t : ℝ≥0) (ht : (t : ℝ) = r ^ 2) :
    ∫⁻ a, ENNReal.ofReal |a - x| ∂(gaussianReal x t) =
      ENNReal.ofReal r * ∫⁻ z, ENNReal.ofReal |z| ∂(gaussianReal 0 1) := by
  have h1 : gaussianReal x t = ((gaussianReal 0 1).map (r * ·)).map (x + ·) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [ht]
  rw [h1, lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  congr 1
  ext z
  rw [← ENNReal.ofReal_mul hr, add_sub_cancel_left, abs_mul, abs_of_nonneg hr]

lemma c_pos : 0 < ∫⁻ z, ENNReal.ofReal |z| ∂(gaussianReal 0 1) := by
  rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  have hv : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by
    rw [ae_iff]
    simp
  have h2 : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ 0 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hv
  obtain ⟨z, hz1, hz2⟩ := (h.and h2).exists
  simp at hz1
  exact hz2 hz1

lemma c_lt_top : ∫⁻ z, ENNReal.ofReal |z| ∂(gaussianReal 0 1) < ∞ := by
  have h := ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).hasFiniteIntegral
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using h

end OMA.P_mo_437075

open OMA.P_mo_437075 in
theorem OMA.solution : type_of% @OMA.S_mo_437075.main := by
  intro Ω _ P _ W B hW hB hWB x y T hT ⟨f, L, hver, hlip⟩
  have hc0 := c_pos
  have hct := c_lt_top
  set c := ∫⁻ z, ENNReal.ofReal |z| ∂(gaussianReal 0 1) with hc
  set c' := c.toReal with hc'def
  have hc' : c = ENNReal.ofReal c' := (ENNReal.ofReal_toReal hct.ne).symm
  have hc'pos : 0 < c' := ENNReal.toReal_pos hc0.ne' hct.ne
  have key : ∀ t : ℝ≥0, t ≤ T → t ≠ 0 →
      ∀ᵐ y' ∂(volume : Measure ℝ), f t y' = gaussianReal x t := by
    intro t htT ht0
    have hWm : AEMeasurable (W t) P := hW.toIsPreBrownianReal.aemeasurable t
    have hBm : AEMeasurable (B t) P := hB.toIsPreBrownianReal.aemeasurable t
    have hXm : AEMeasurable (fun ω => x + W t ω) P := hWm.const_add x
    have hYm : AEMeasurable (fun ω => y + B t ω) P := hBm.const_add y
    have hlawX : P.map (fun ω => x + W t ω) = gaussianReal x t := by
      have h := (hW.toIsPreBrownianReal.hasLaw_eval t).map_eq
      rw [show (fun ω => x + W t ω) = (fun a => x + a) ∘ W t from rfl,
        ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hWm, h,
        gaussianReal_map_const_add, zero_add]
    have hlawY : P.map (fun ω => y + B t ω) = gaussianReal y t := by
      have h := (hB.toIsPreBrownianReal.hasLaw_eval t).map_eq
      rw [show (fun ω => y + B t ω) = (fun a => y + a) ∘ B t from rfl,
        ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hBm, h,
        gaussianReal_map_const_add, zero_add]
    have hind : IndepFun (fun ω => y + B t ω) (fun ω => x + W t ω) P :=
      hWB.symm.comp (φ := fun g : ℝ≥0 → ℝ => y + g t) (ψ := fun g : ℝ≥0 → ℝ => x + g t)
        (by fun_prop) (by fun_prop)
    have hcd : condDistrib (fun ω => x + W t ω) (fun ω => y + B t ω) P
        =ᵐ[P.map (fun ω => y + B t ω)] Kernel.const ℝ (gaussianReal x t) := by
      rw [condDistrib_ae_eq_iff_measure_eq_compProd _ hXm, Measure.compProd_const, ← hlawX]
      exact (indepFun_iff_map_prod_eq_prod_map_map hYm hXm).1 hind
    have h := (hver t htT).trans hcd
    rw [hlawY] at h
    filter_upwards [(gaussianReal_absolutelyContinuous' y ht0).ae_le h] with y' hy'
    simpa using hy'
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  set r : ℝ := min (Real.sqrt T) (c' / (2 * (L' + 1))) with hr
  have hr0 : 0 < r := lt_min (Real.sqrt_pos.2 (by exact_mod_cast hT)) (by positivity)
  have hrc : r * (2 * (L' + 1)) ≤ c' := by
    have := min_le_right (Real.sqrt T) (c' / (2 * (L' + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  have hrT : r ^ 2 ≤ (T : ℝ) := by
    calc r ^ 2 ≤ (Real.sqrt T) ^ 2 := pow_le_pow_left₀ hr0.le (min_le_left _ _) 2
      _ = T := Real.sq_sqrt T.2
  let t : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  let s : ℝ≥0 := ⟨(r / 2) ^ 2, sq_nonneg _⟩
  have htT : t ≤ T := by
    rw [← NNReal.coe_le_coe]
    exact hrT
  have hsT : s ≤ T := by
    rw [← NNReal.coe_le_coe]
    show (r / 2) ^ 2 ≤ (T : ℝ)
    nlinarith
  have ht0 : t ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    simp only [NNReal.coe_zero] at h'
    change r ^ 2 = 0 at h'
    have : 0 < r ^ 2 := by positivity
    linarith
  have hs0 : s ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    simp only [NNReal.coe_zero] at h'
    change (r / 2) ^ 2 = 0 at h'
    have : 0 < (r / 2) ^ 2 := by positivity
    linarith
  obtain ⟨y', hy1, hy2⟩ := ((key t htT ht0).and (key s hsT hs0)).exists
  have h1 := hlip t htT s hsT y' y'
  rw [hy1, hy2] at h1
  have h2 := moment_le (gaussianReal x t) (gaussianReal x s) x
  rw [moment_gauss x r hr0.le t rfl, moment_gauss x (r / 2) (by positivity) s rfl] at h2
  have hts : |(t : ℝ) - s| + |y' - y'| = 3 / 4 * r ^ 2 := by
    change |r ^ 2 - (r / 2) ^ 2| + |y' - y'| = 3 / 4 * r ^ 2
    rw [sub_self, abs_zero, add_zero, abs_of_nonneg (by nlinarith)]
    ring
  rw [hts] at h1
  have h3 : ENNReal.ofReal (L * (3 / 4 * r ^ 2)) ≤ ENNReal.ofReal (L' * (3 / 4 * r ^ 2)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h4 := h2.trans (add_le_add (h1.trans h3) le_rfl)
  rw [← hc, hc', ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  nlinarith [mul_pos hr0 hc'pos, mul_le_mul_of_nonneg_left hrc hL'0]

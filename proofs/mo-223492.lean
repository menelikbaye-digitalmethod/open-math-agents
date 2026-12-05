import OMAStatements.S_mo_223492
import Mathlib

namespace OMA.P_mo_223492

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Interval

/-- exponential moment of a centered Gaussian variable -/
lemma gauss_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (v : ℝ≥0) (h : Measure.map Y P = gaussianReal 0 v) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂P = ENNReal.ofReal (Real.exp ((v : ℝ) / 2)) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) :=
    ENNReal.measurable_ofReal.comp Real.measurable_exp
  have e1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂P
      = ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(Measure.map Y P) := (lintegral_map hm hY).symm
  rw [e1, h, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
    simpa [mgf] using h2
  · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  · exact Filter.Eventually.of_forall fun x => (Real.exp_pos x).le

/-- the two densities, tested against exp(X1) on the sigma-field of X1 -/
lemma core {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X1 X2 : Ω → ℝ)
    (h1 : Measurable X1) (h2 : Measurable X2) (c1 c2 : ℝ) (R : Measure Ω)
    (hR1 : ∀ B : Set ℝ, MeasurableSet B → R (X1 ⁻¹' B) =
      ∫⁻ ω in X1 ⁻¹' B, ENNReal.ofReal (Real.exp (1 * X1 ω - c1)) ∂P)
    (hR2 : ∀ B : Set ℝ, MeasurableSet B → R (X1 ⁻¹' B) =
      ∫⁻ ω in X1 ⁻¹' B, ENNReal.ofReal (Real.exp (1 * X2 ω - c2)) ∂P) :
    ENNReal.ofReal (Real.exp (-c1)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * X1 ω)) ∂P =
      ENNReal.ofReal (Real.exp (-c2)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (X1 ω + X2 ω)) ∂P := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) :=
    ENNReal.measurable_ofReal.comp Real.measurable_exp
  have key : ∀ (Z : Ω → ℝ) (c : ℝ), Measurable Z →
      (∀ B : Set ℝ, MeasurableSet B → R (X1 ⁻¹' B) =
        ∫⁻ ω in X1 ⁻¹' B, ENNReal.ofReal (Real.exp (1 * Z ω - c)) ∂P) →
      ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(Measure.map X1 R) =
        ENNReal.ofReal (Real.exp (-c)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (X1 ω + Z ω)) ∂P := by
    intro Z c hZ hR
    have hf : Measurable (fun ω => ENNReal.ofReal (Real.exp (1 * Z ω - c))) :=
      hm.comp ((hZ.const_mul 1).sub_const c)
    have hmap : Measure.map X1 R =
        Measure.map X1 (P.withDensity (fun ω => ENNReal.ofReal (Real.exp (1 * Z ω - c)))) := by
      ext B hB
      rw [Measure.map_apply h1 hB, Measure.map_apply h1 hB, withDensity_apply _ (h1 hB), hR B hB]
    have hg : Measurable (fun a => ENNReal.ofReal (Real.exp (X1 a))) := hm.comp h1
    have hs : Measurable (fun a => ENNReal.ofReal (Real.exp (X1 a + Z a))) := hm.comp (h1.add hZ)
    rw [hmap, lintegral_map hm h1, lintegral_withDensity_eq_lintegral_mul P hf hg,
      ← lintegral_const_mul _ hs]
    apply lintegral_congr
    intro ω
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have k1 := key X1 c1 h1 hR1
  have k2 := key X2 c2 h2 hR2
  rw [k1] at k2
  have e : ∀ ω, X1 ω + X1 ω = 2 * X1 ω := fun ω => by ring
  simp only [e] at k2
  exact k2

open OMA.S_mo_223492 in
lemma kernel_val (s t : ℝ≥0) (b d : ℝ) :
    kernelInner s t 0 b 0 d =
      b * d * (Real.exp (2 * min (s : ℝ) (t : ℝ) - s - t) - Real.exp (-(s : ℝ) - t)) / 2 := by
  unfold kernelInner
  have h : ∀ u : ℝ, (0 + b * Real.exp (u - s)) * (0 + d * Real.exp (u - t)) =
      b * d * Real.exp (-(s : ℝ) - t) * Real.exp (2 * u) := by
    intro u
    have e : Real.exp (u - s) * Real.exp (u - t) = Real.exp (-(s : ℝ) - t) * Real.exp (2 * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination (b * d) * e
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) two_ne_zero, integral_exp]
  have e2 : Real.exp (2 * min (s : ℝ) (t : ℝ) - s - t) =
      Real.exp (-(s : ℝ) - t) * Real.exp (2 * min (s : ℝ) (t : ℝ)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e2]
  simp
  ring

end OMA.P_mo_223492

open MeasureTheory ProbabilityTheory OMA.P_mo_223492 OMA.S_mo_223492 in
open scoped ENNReal NNReal in
lemma OMA.P_mo_223492.aux {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W X : ℝ≥0 → Ω → ℝ)
    (hW : ∀ t, Measurable (W t)) (hX : ∀ t, Measurable (X t))
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ≥0) (a b : Fin n → ℝ),
      Measure.map (fun ω => ∑ i : Fin n, (a i * W (t i) ω + b i * X (t i) ω)) P =
        gaussianReal 0 (Real.toNNReal (∑ i : Fin n, ∑ j : Fin n,
          kernelInner (t i) (t j) (a i) (b i) (a j) (b j))))
    (R : ℝ → Measure Ω)
    (hR : ∀ (θ : ℝ) (t : ℝ≥0), 0 < t → ∀ A : Set Ω,
        MeasurableSet[⨆ s : Set.Iic t, MeasurableSpace.comap (X s.1) (borel ℝ)] A →
        R θ A = ∫⁻ ω in A, ENNReal.ofReal
          (Real.exp (θ * X t ω - θ ^ 2 * (1 - Real.exp (-2 * (t : ℝ))) / 4)) ∂P) : False := by
  have m1 : ∀ B : Set ℝ, MeasurableSet B →
      MeasurableSet[⨆ s : Set.Iic (1 : ℝ≥0), MeasurableSpace.comap (X s.1) (borel ℝ)]
        (X 1 ⁻¹' B) := by
    intro B hB
    exact le_iSup (fun s : Set.Iic (1 : ℝ≥0) => MeasurableSpace.comap (X s.1) (borel ℝ))
      ⟨1, Set.mem_Iic.2 le_rfl⟩ _ ⟨B, hB, rfl⟩
  have m2 : ∀ B : Set ℝ, MeasurableSet B →
      MeasurableSet[⨆ s : Set.Iic (2 : ℝ≥0), MeasurableSpace.comap (X s.1) (borel ℝ)]
        (X 1 ⁻¹' B) := by
    intro B hB
    exact le_iSup (fun s : Set.Iic (2 : ℝ≥0) => MeasurableSpace.comap (X s.1) (borel ℝ))
      ⟨1, Set.mem_Iic.2 (by norm_num)⟩ _ ⟨B, hB, rfl⟩
  have hc := core P (X 1) (X 2) (hX 1) (hX 2) _ _ (R 1)
    (fun B hB => hR 1 1 one_pos _ (m1 B hB)) (fun B hB => hR 1 2 two_pos _ (m2 B hB))
  have l1 : Measure.map (fun ω => 2 * X 1 ω) P =
      gaussianReal 0 (Real.toNNReal (kernelInner 1 1 0 2 0 2)) := by
    simpa using hlaw 1 ![1] ![0] ![2]
  have l2 : Measure.map (fun ω => X 1 ω + X 2 ω) P =
      gaussianReal 0 (Real.toNNReal (kernelInner 1 1 0 1 0 1 + kernelInner 1 2 0 1 0 1 +
        (kernelInner 2 1 0 1 0 1 + kernelInner 2 2 0 1 0 1))) := by
    simpa [Fin.sum_univ_two] using hlaw 2 ![1, 2] ![0, 0] ![1, 1]
  have hs : Measurable (fun ω => X 1 ω + X 2 ω) := (hX 1).add (hX 2)
  rw [gauss_exp P _ ((hX 1).const_mul 2) _ l1, gauss_exp P _ hs _ l2] at hc
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add,
    ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
    Real.exp_eq_exp] at hc
  simp only [kernel_val, Real.coe_toNNReal'] at hc
  norm_num at hc
  have hx0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hx1 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  have e2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have e3 : Real.exp (-3) = Real.exp (-1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have e4 : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e2, e3, e4] at hc
  generalize Real.exp (-1) = x at hc hx0 hx1
  have p1 : 0 < 1 - x := by linarith
  have p2 : 0 < 1 - x ^ 2 := by nlinarith
  have p3 : 0 < x - x ^ 3 := by
    have : x - x ^ 3 = x * (1 - x ^ 2) := by ring
    rw [this]; positivity
  have p4 : 0 < 1 - x ^ 4 := by
    have : 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) := by ring
    rw [this]; positivity
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hc
  have p5 : 0 < (1 - x) * (1 - x ^ 2) := mul_pos p1 p2
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_223492.main := by
  intro Ω _ P _ W X hW hX _ hlaw
  rintro ⟨R, _, hR⟩
  exact OMA.P_mo_223492.aux P W X hW hX hlaw R hR

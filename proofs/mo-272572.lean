import OMAStatements.S_mo_272572

open MeasureTheory Set Filter OMA.S_mo_272572
open scoped ComplexConjugate Topology

private lemma pos_int {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {s : Set X} {x : X} {f : X → ℝ} (hc : Continuous f) (hs : IsCompact s) (hx : s ∈ 𝓝 x)
    (hn : ∀ y, 0 ≤ f y) (hpos : 0 < f x) : 0 < ∫ y in s, f y ∂μ :=
  (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) (hc.continuousOn.integrableOn_compact hs)).mpr
    (Measure.measure_pos_of_mem_nhds μ (inter_mem ((isOpen_ne_fun hc continuous_const).mem_nhds hpos.ne') hx))

theorem OMA.solution : type_of% @OMA.S_mo_272572.main := by
  rintro _ ⟨k, rfl⟩ _
  let n := k + k
  let g (y β : Fin n → ℝ) (a t : ℝ) : ℂ :=
    ∏ j, ((t : ℂ) - y j + Complex.I * (Real.cos (a - β j) : ℂ))
  let h (y β : Fin n → ℝ) (a : ℝ) : ℂ := ∫ t in Icc 0 1, g y β a t
  let F (y β : Fin n → ℝ) : ℂ := ∫ a in Icc 0 (2 * Real.pi), h y β a
  have ch : Continuous (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => h z.1.1 z.1.2 z.2) :=
    continuous_parametric_integral_of_continuous (by dsimp [Function.uncurry, g]; fun_prop) isCompact_Icc
  have cF : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => F z.1 z.2) :=
    continuous_parametric_integral_of_continuous ch isCompact_Icc
  have box (b : ℝ) (f : Fin n → ℝ → ℂ) :
      (∫ x in Icc (0 : Fin n → ℝ) (fun _ => b), ∏ i, f i (x i)) = ∏ i, ∫ t in Icc 0 b, f i t := by
    rw [← pi_univ_Icc, MeasureTheory.volume_pi, Measure.restrict_pi_pi]; exact integral_fintype_prod_eq_prod _
  let Y := Icc (0 : Fin n → ℝ) 1
  let B := Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)
  have hA : A n = ∫ β in B, ∫ y in Y, F y β ^ n := by
    refine setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
    change (∫ α in B, ∫ y in Y, ∫ x in Icc (0 : Fin n → ℝ) (fun _ => 1), ∏ i, g y β (α i) (x i)) = _
    simp_rw [box]
    have hc : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, h z.2 β (z.1 i)) :=
      continuous_finsetProd _ fun i _ => ch.comp ((continuous_snd.prodMk continuous_const).prodMk ((continuous_apply i).comp continuous_fst))
    have hi : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, h z.2 β (z.1 i))
        ((volume.restrict B).prod (volume.restrict Y)) := by
      rw [Measure.prod_restrict]; exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [integral_integral_swap hi]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ =>
      (box (2 * Real.pi) (fun _ => h y β)).trans (by simp [F])
  have hFreal (y β : Fin n → ℝ) : ((F y β).re : ℂ) = F y β := by
    apply Complex.conj_eq_iff_re.mp
    have hg (a t : ℝ) : conj (g y β a t) = g y β (a + Real.pi) t := by
      rw [map_prod]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [show a + Real.pi - β i = (a - β i) + Real.pi by ring, Real.cos_add_pi]
      simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    have hp : Function.Periodic (h y β) (2 * Real.pi) := fun a => by
      dsimp [h, g]; congr 1; funext t; refine Finset.prod_congr rfl fun i _ => ?_
      rw [show a + 2 * Real.pi - β i = (a - β i) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    rw [show conj (F y β) = ∫ a in Icc 0 (2 * Real.pi), h y β (a + Real.pi) by
      simp only [F, h, ← integral_conj, hg]]
    dsimp only [F]
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_comp_add_right]
    simpa [add_comm, add_left_comm, add_assoc] using hp.intervalIntegral_add_eq Real.pi 0
  let ang : Fin n → ℝ := Fin.addCases (fun _ => Real.pi / 2) (fun _ => Real.pi / 2 + Real.pi)
  have hFpos : 0 < (F (fun _ => 1 / 2) ang).re := by
    let φ (a t : ℝ) : ℝ := ((t - 1 / 2) ^ 2 + (Real.cos (a - Real.pi / 2)) ^ 2) ^ k
    have hpair (a t : ℝ) : g (fun _ => 1 / 2) ang a t = (φ a t : ℂ) := by
      dsimp [g, φ]; rw [Fin.prod_univ_add]
      simp only [ang, Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show a - (Real.pi / 2 + Real.pi) = (a - Real.pi / 2) - Real.pi by ring, Real.cos_sub_pi,
        ← mul_pow, Complex.ofReal_pow]; congr 1
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
      linear_combination -(Real.cos (a - Real.pi / 2) : ℂ) ^ 2 * Complex.I_sq
    have hin (a : ℝ) : 0 < ∫ t in Icc 0 1, φ a t :=
      pos_int (x := 1 / 4) (by dsimp [φ]; fun_prop) isCompact_Icc (Icc_mem_nhds (by norm_num) (by norm_num))
        (fun t => by positivity) (pow_pos (by nlinarith [sq_nonneg (Real.cos (a - Real.pi / 2))]) _)
    have hout : 0 < ∫ a in Icc 0 (2 * Real.pi), ∫ t in Icc 0 1, φ a t :=
      pos_int (x := Real.pi) (continuous_parametric_integral_of_continuous (by dsimp [Function.uncurry, φ]; fun_prop) isCompact_Icc)
        isCompact_Icc (Icc_mem_nhds Real.pi_pos (by linarith [Real.pi_pos])) (fun a => (hin a).le) (hin _)
    simpa only [F, h, hpair, integral_complex_ofReal, Complex.ofReal_re] using! hout
  let f (y β : Fin n → ℝ) : ℝ := (F y β).re ^ n
  have hnn (y β : Fin n → ℝ) : 0 ≤ f y β := (Even.add_self k).pow_nonneg _
  have hcf : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f z.2 z.1) :=
    (Complex.continuous_re.comp (cF.comp continuous_swap)).pow _
  let K (β : Fin n → ℝ) : ℝ := ∫ y in Y, f y β
  have eqA : A n = ((∫ β in B, K β : ℝ) : ℂ) := by
    rw [hA]; simp_rw [show ∀ y β, F y β ^ n = (f y β : ℂ) from fun y β => by simp [f, hFreal],
      integral_complex_ofReal]; rfl
  have hKpos : 0 < K ang :=
    pos_int (x := fun _ => 1 / 2) (hcf.comp (continuous_const.prodMk continuous_id)) isCompact_Icc
      (pi_Icc_mem_nhds (fun _ => by norm_num) (fun _ => by norm_num)) (fun y => hnn y _) (pow_pos hFpos _)
  have hB : B ∈ 𝓝 ang := pi_Icc_mem_nhds
    (fun i => by simp only [ang, Fin.addCases, eq_rec_constant]; split_ifs <;> positivity)
    (fun i => by simp only [ang, Fin.addCases, eq_rec_constant]; split_ifs <;> linarith [Real.pi_pos])
  have htot : 0 < ∫ β in B, K β := pos_int (continuous_parametric_integral_of_continuous hcf isCompact_Icc)
    isCompact_Icc hB (fun β => integral_nonneg fun y => hnn y β) hKpos
  rw [show A (k + k) = A n from rfl, eqA]; exact ⟨rfl, htot⟩

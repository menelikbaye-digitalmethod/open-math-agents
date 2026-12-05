import OMAStatements.S_mo_427647

open OMA.S_mo_427647 MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

open Set Function
open scoped Matrix

private lemma biased_probability : IsProbabilityMeasure biased := by
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hi : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa [variance_of_integral_eq_zero measurable_id.aemeasurable
      (by simp [integral_id_gaussianReal] : (∫ x : ℝ, id x ∂gaussianReal 0 1) = 0)]
      using (variance_id_gaussianReal (μ := 0) (v := 1))
  have hm₂ : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := hm.integrable_sq
  constructor
  rw [biased, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hm₂ (ae_of_all _ fun x => sq_nonneg x),
    hi, ENNReal.ofReal_one]

private lemma accept_bounds (x : ℝ) : 0 ≤ accept x ∧ accept x ≤ 1 := by
  constructor
  · unfold accept
    positivity
  · let u := x^2/4
    have hu : u ≤ Real.exp (u - 1) := by
      have h := Real.add_one_le_exp (u - 1)
      linarith
    change Real.exp 1 * u * Real.exp (-u) ≤ 1
    calc
      _ ≤ Real.exp 1 * Real.exp (u - 1) * Real.exp (-u) := by gcongr
      _ = 1 := by rw [← Real.exp_add, ← Real.exp_add]; simp

private lemma accept_law :
    (gaussianReal 0 2).withDensity (fun x => ENNReal.ofReal (accept x)) =
        acceptanceRate • biased := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0), biased,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold accept; fun_prop),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← withDensity_smul' acceptanceRate _ (by unfold acceptanceRate; exact ENNReal.ofReal_ne_top)]
  congr 1
  funext x
  change gaussianPDF 0 2 x * ENNReal.ofReal (accept x) =
    acceptanceRate * (gaussianPDF 0 1 x * ENNReal.ofReal (x ^ 2))
  simp only [gaussianPDF, acceptanceRate]
  rw [← ENNReal.ofReal_mul' (accept_bounds x).1, ← ENNReal.ofReal_mul' (sq_nonneg x),
    ← ENNReal.ofReal_mul' (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg x))]
  congr 1
  simp only [accept, gaussianPDFReal, NNReal.coe_ofNat, NNReal.coe_one,
    sub_zero, mul_one]
  rw [show 2 * Real.pi * 2 = (2 * Real.pi) * 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have he : Real.exp (-x ^ 2 / (2 * 2)) * Real.exp (-(x ^ 2 / 4)) =
      Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((Real.sqrt (2 * Real.pi) * Real.sqrt 2)⁻¹ * (Real.exp 1 * (x ^ 2 / 4))) *
        (Real.exp (-x ^ 2 / (2 * 2)) * Real.exp (-(x ^ 2 / 4))) := by ring
    _ = _ := by
      rw [he]
      field_simp [show Real.sqrt (2 * Real.pi) ≠ 0 by positivity,
        show Real.sqrt 2 ≠ 0 by positivity]

private lemma map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {d : Y → ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d ∘ f)).map f = (μ.map f).withDensity d := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hd hf]
  rfl

private lemma axes_eq (n : ℕ) (i : Fin (n + 1)) :
    axes n i = (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).withDensity
      (fun z => ENNReal.ofReal ((z i)^2)) := by
  let μ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let d : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (z.1^2)
  have hd : Measurable d := by unfold d; fun_prop
  have hμ : μ.map e = (gaussianReal 0 1).prod ν :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i).map_eq
  have hν : (axes n i).map e = biased.prod ν := by
    have : IsProbabilityMeasure biased := biased_probability
    let (j : Fin (n + 1)) : IsProbabilityMeasure
        (if j = i then biased else gaussianReal 0 1) := by
      split <;> infer_instance
    have hm := (measurePreserving_piFinSuccAbove
      (fun j : Fin (n + 1) => if j = i then biased else gaussianReal 0 1) i).map_eq
    simpa [axes, e, ν, Fin.succAbove_ne] using hm
  have he : (fun z : Fin (n + 1) → ℝ => ENNReal.ofReal ((z i)^2)) = d ∘ e := rfl
  rw [he]
  have hmaps : (axes n i).map e = (μ.withDensity (d ∘ e)).map e := by
    rw [hν, map_density μ e.measurable hd, hμ, biased,
      prod_withDensity_left (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (x^2)))]
  exact e.map_measurableEquiv_injective hmaps

private lemma quadratic {n : ℕ} (A : Mat n) (hA : A.IsHermitian) (z : Fin (n + 1) → ℝ) :
    inner ℝ (rotate hA.eigenvectorBasis z) (A.toEuclideanLin (rotate hA.eigenvectorBasis z)) =
      ∑ i, hA.eigenvalues i * (z i)^2 := by
  let b := hA.eigenvectorBasis
  have hrepr (u : Fin (n + 1) → ℝ) :
      b.repr (rotate b u) = WithLp.toLp 2 u := by
    exact congrArg b.repr (b.sum_repr_symm (WithLp.toLp 2 u)) |>.trans
      (b.repr.apply_symm_apply _)
  have hact (i : Fin (n + 1)) : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
    apply WithLp.ofLp_injective
    exact hA.mulVec_eigenvectorBasis i
  have hrot : A.toEuclideanLin (rotate b z) = rotate b (fun i => hA.eigenvalues i * z i) := by
    simp only [rotate, map_sum, map_smul, hact, smul_smul, mul_comm (z _)]
  change inner ℝ (rotate b z) (A.toEuclideanLin (rotate b z)) = _
  rw [hrot, ← b.repr.inner_map_map, hrepr, hrepr, EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (hA.eigenvalues i * z i) * star (z i) = _
  simp only [star_trivial]
  ring

private lemma mixture (n : ℕ) (A : Mat n) (hA : A.PosSemidef) (htr : 0 < A.trace) :
    ∃ (b : OrthonormalBasis (Fin (n + 1)) ℝ (Vec n)) (w : Fin (n + 1) → ℝ≥0∞),
      (∑ i, w i) = 1 ∧ target A = ∑ i, w i • (axes n i).map (rotate b) := by
  let b := hA.isHermitian.eigenvectorBasis
  let w (i : Fin (n + 1)) := ENNReal.ofReal (hA.isHermitian.eigenvalues i / A.trace)
  have hw (i : Fin (n + 1)) : 0 ≤ hA.isHermitian.eigenvalues i / A.trace :=
    div_nonneg (hA.eigenvalues_nonneg i) htr.le
  have htrace : A.trace = ∑ i, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues
  refine ⟨b, w, ?_, ?_⟩
  · simp only [w, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), ← Finset.sum_div,
      ← htrace, div_self htr.ne', ENNReal.ofReal_one]
  · have hm : Measurable (rotate b) := by unfold rotate; fun_prop
    let d (x : Vec n) := ENNReal.ofReal (inner ℝ x (A.toEuclideanLin x) / A.trace)
    have hd : Measurable d := by
      unfold d
      have hmA : Continuous A.toEuclideanLin := A.toEuclideanLin.continuous_of_finiteDimensional
      fun_prop
    let μ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    have hstd : stdGaussian (Vec n) = μ.map (rotate b) := stdGaussian_eq_map_pi_orthonormalBasis b
    have he (z : Fin (n + 1) → ℝ) :
        (d ∘ rotate b) z = ∑ i, w i * ENNReal.ofReal ((z i)^2) := by
      simp only [d, Function.comp_apply, b, quadratic, Finset.sum_div]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        div_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (sq_nonneg _)) htr.le)]
      apply Finset.sum_congr rfl
      intro i _
      rw [show hA.isHermitian.eigenvalues i * (z i)^2 / A.trace =
        hA.isHermitian.eigenvalues i / A.trace * (z i)^2 by ring,
        ENNReal.ofReal_mul' (sq_nonneg _)]
    change (stdGaussian (Vec n)).withDensity d = _
    rw [hstd, ← map_density μ hm hd]
    ext s hs
    rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), Measure.finsetSum_apply]
    simp_rw [he, axes_eq, Measure.smul_apply, Measure.map_apply hm hs, withDensity_apply _ (hm hs)]
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      exact lintegral_const_mul _ (by fun_prop)
    · intro i _
      fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_427647.main := by
  have hp : 0 < acceptanceRate := by
    unfold acceptanceRate
    rw [ENNReal.ofReal_pos]
    positivity
  exact ⟨biased_probability, accept_bounds, hp, accept_law, mixture⟩

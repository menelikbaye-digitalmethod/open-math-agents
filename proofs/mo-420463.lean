import OMAStatements.S_mo_420463

namespace ZonoidPosition

open MeasureTheory Matrix OMA.S_mo_420463

variable {d : ℕ} (μ : Measure (Sphere d)) [IsProbabilityMeasure μ]

private lemma sphereNorm (z : Sphere d) : ‖z.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.property

private lemma coordContinuous (i : Fin d) :
    Continuous (fun z : Sphere d => z.val.ofLp i) :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

private lemma integralCont {f : Sphere d → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma dotCont (a : Vec d) : Continuous (fun z : Sphere d => a ⬝ᵥ z.val.ofLp) := by
  unfold dotProduct
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (coordContinuous i))

private lemma supportCont : Continuous (support μ) := by
  have h : Continuous (Function.uncurry (fun (a : Vec d) (z : Sphere d) => |a ⬝ᵥ z.val.ofLp|)) := by
    apply Continuous.abs
    unfold dotProduct
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul ((coordContinuous i).comp continuous_snd))
  change Continuous (fun x : Vec d => ∫ z : Sphere d, |x ⬝ᵥ z.val.ofLp| ∂μ)
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := μ) h
    (isCompact_univ : IsCompact (Set.univ : Set (Sphere d)))

omit [IsProbabilityMeasure μ] in
private lemma scaleSupport (r : ℝ) (x : Vec d) :
    support μ (r • x) = |r| * support μ x := by
  simp only [support, smul_dotProduct, smul_eq_mul, abs_mul, integral_const_mul]

private lemma polarCompact [NeZero d]
    (hp : ∀ x : Vec d, x ≠ 0 → 0 < support μ x) :
    IsCompact {x : Vec d | support μ x ≤ 1} := by
  have hc := supportCont μ
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hv1 := mem_sphere_zero_iff_norm.mp hv
  have hpos := hp v (by intro h; simp [h] at hv1)
  apply (isCompact_closedBall (0 : Vec d) (1 / support μ v)).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro x hx
  change support μ x ≤ 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos]
  by_cases h : x = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  have hb : support μ v ≤ support μ (‖x‖⁻¹ • x) := hmin hu
  rw [scaleSupport, abs_of_pos (inv_pos.mpr hn), ← div_eq_inv_mul, le_div_iff₀ hn] at hb
  linarith

private lemma euclidean_le_sum (y : Euc d) : ‖y‖ ≤ ∑ i, |y i| := by
  classical
  have he : y = ∑ i, PiLp.single 2 i (y i) := by
    ext j
    simp
  calc
    ‖y‖ = ‖∑ i, PiLp.single 2 i (y i)‖ := congrArg norm he
    _ ≤ ∑ i, ‖(PiLp.single 2 i (y i) : Euc d)‖ := norm_sum_le _ _
    _ = ∑ i, |y i| := by simp [PiLp.norm_single, Real.norm_eq_abs]

private lemma basisBound (i : Fin d) : support μ ((1 : Mat d) i) ≤ 1 := by
  have hrow : (1 : Mat d) i = Pi.single i 1 := funext (fun _ => one_eq_pi_single)
  simp only [support, hrow, single_dotProduct, one_mul]
  calc
    _ ≤ ∫ _ : Sphere d, (1 : ℝ) ∂μ := integral_mono (integralCont μ (coordContinuous i).abs)
      (integrable_const _) (fun z => by
        simpa [Real.norm_eq_abs, sphereNorm z] using PiLp.norm_apply_le z.val i)
    _ = 1 := by simp

private lemma maximizing [NeZero d] (hp : ∀ x : Vec d, x ≠ 0 → 0 < support μ x) :
    ∃ A : Mat d, A.det ≠ 0 ∧ (∀ i, support μ (A i) ≤ 1) ∧
    ∀ B : Mat d, (∀ i, support μ (B i) ≤ 1) → |B.det| ≤ |A.det| := by
  let K := {a : Vec d | support μ a ≤ 1}
  let C : Set (Mat d) := Set.univ.pi (fun _ => K)
  have hc : IsCompact C := isCompact_univ_pi (fun _ => polarCompact μ hp)
  have h1 : (1 : Mat d) ∈ C := fun i _ => basisBound μ i
  obtain ⟨A, ha, hmax⟩ := hc.exists_isMaxOn ⟨1, h1⟩
    (f := fun B : Mat d => |B.det|) continuous_id.matrix_det.abs.continuousOn
  have hb : 1 ≤ |A.det| := by simpa using hmax h1
  exact ⟨A, fun h => by rw [h, abs_zero] at hb; linarith, fun i => ha i (Set.mem_univ _),
    fun B hB => hmax (show B ∈ C from fun i _ => hB i)⟩

private lemma coefficientBound (A : Mat d) (ha : A.det ≠ 0)
    (hr : ∀ i, support μ (A i) ≤ 1)
    (hmax : ∀ B : Mat d, (∀ i, support μ (B i) ≤ 1) → |B.det| ≤ |A.det|)
    (hp : ∀ x : Vec d, x ≠ 0 → 0 < support μ x) (x : Vec d) (i : Fin d) :
    |x i| ≤ support μ (x ᵥ* A) := by
  let v := x ᵥ* A
  have hdet : (A.updateRow i v).det = x i * A.det := by
    simpa only [v, vecMul_eq_sum, smul_eq_mul] using A.det_updateRow_sum i x
  by_cases hv : v = 0
  · have hz := A.det_updateRow_smul i 0 (0 : Vec d)
    simp only [zero_smul, zero_mul] at hz
    rw [hv, hz] at hdet
    have hxi := (mul_eq_zero.mp hdet.symm).resolve_right ha
    rw [hxi, abs_zero]
    exact integral_nonneg (fun _ => abs_nonneg _)
  have hvpos := hp v hv
  let B := A.updateRow i ((support μ v)⁻¹ • v)
  have hB : ∀ j, support μ (B j) ≤ 1 := by
    intro j
    by_cases h : j = i
    · subst j
      simp [B, updateRow_self, scaleSupport, abs_of_pos (inv_pos.mpr hvpos), hvpos.ne']
    · simpa [B, updateRow_ne h] using hr j
  have hb := hmax B hB
  change |(A.updateRow i ((support μ v)⁻¹ • v)).det| ≤ |A.det| at hb
  rw [det_updateRow_smul, hdet, abs_mul, abs_of_pos (inv_pos.mpr hvpos), abs_mul,
    ← div_eq_inv_mul, div_le_iff₀ hvpos] at hb
  change |x i| ≤ support μ v
  rw [mul_comm |A.det|] at hb
  exact (mul_le_mul_iff_left₀ (abs_pos.mpr ha)).mp hb

private lemma lengthCont (A : Mat d) :
    Continuous (fun z : Sphere d => ‖(WithLp.toLp 2 (A *ᵥ z.val.ofLp) : Euc d)‖) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => dotCont (A i))).norm

private lemma row_le_mass (A : Mat d) (i : Fin d) : support μ (A i) ≤ mass μ A := by
  apply integral_mono (integralCont μ (dotCont (A i)).abs) (integralCont μ (lengthCont A))
  intro z
  exact PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ z.val.ofLp) : Euc d) i

private lemma massBound (A : Mat d) (hr : ∀ i, support μ (A i) ≤ 1) : mass μ A ≤ d := by
  have hi (i : Fin d) : Integrable (fun z : Sphere d => |A i ⬝ᵥ z.val.ofLp|) μ :=
    integralCont μ (dotCont (A i)).abs
  calc
    mass μ A ≤ ∫ z : Sphere d, ∑ i, |A i ⬝ᵥ z.val.ofLp| ∂μ := by
      apply integral_mono (integralCont μ (lengthCont A)) (integrable_finsetSum _ (fun i _ => hi i))
      exact fun z => euclidean_le_sum (WithLp.toLp 2 (A *ᵥ z.val.ofLp))
    _ = ∑ i, support μ (A i) := integral_finsetSum _ (fun i _ => hi i)
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hr i
    _ = d := by simp

end ZonoidPosition

open MeasureTheory Matrix OMA.S_mo_420463 ZonoidPosition

theorem OMA.solution : type_of% @OMA.S_mo_420463.main := by
  intro d hd
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨1 / (d : ℝ)^2, by positivity, ?_⟩
  intro μ hμ hp
  obtain ⟨A, ha, hr, hm⟩ := maximizing μ hp
  have hb := coefficientBound μ A ha hr hm hp
  have hrow : 1 ≤ support μ (A 0) := by simpa [Matrix.row] using hb (Pi.single 0 1) 0
  have hmpos : 0 < mass μ A := lt_of_lt_of_le zero_lt_one (hrow.trans (row_le_mass μ A 0))
  refine ⟨A, ha, hmpos, ?_⟩
  intro x
  have hn : 1 ≤ d * support μ (x.val.ofLp ᵥ* A) := calc
    1 = ‖x.val‖ := (sphereNorm x).symm
    _ ≤ ∑ i, |x.val.ofLp i| := euclidean_le_sum x.val
    _ ≤ ∑ _ : Fin d, support μ (x.val.ofLp ᵥ* A) := Finset.sum_le_sum fun i _ => hb x.val.ofLp i
    _ = _ := by simp
  have hnum : (∫ z : Sphere d, |x.val.ofLp ⬝ᵥ (A *ᵥ z.val.ofLp)| ∂μ) =
      support μ (x.val.ofLp ᵥ* A) := by simp only [support, dotProduct_mulVec]
  rw [normalized, hnum, le_div_iff₀ hmpos]
  have hfrac : 1 / (d : ℝ) ≤ support μ (x.val.ofLp ᵥ* A) :=
    (div_le_iff₀ hd').2 (by linarith)
  calc
    1 / (d : ℝ)^2 * mass μ A ≤ 1 / (d : ℝ)^2 * d :=
      mul_le_mul_of_nonneg_left (massBound μ A hr) (by positivity)
    _ = 1 / (d : ℝ) := by field_simp
    _ ≤ _ := hfrac

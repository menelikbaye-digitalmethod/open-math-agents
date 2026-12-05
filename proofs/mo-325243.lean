import OMAStatements.S_mo_325243

/-
Disproof sketch.  Take n = 2 and M = diag(1, 2).  If E[v vᵀ / ‖M v‖] = C • M⁻¹ then
E00 = C and E11 = C / 2, so E00 = 2 * E11, where
  E00 = E[x² / √(x² + 4 y²)],   E11 = E[y² / √(x² + 4 y²)]   for (x, y) standard Gaussian in ℝ².
(The standard Gaussian on EuclideanSpace ℝ (Fin 2) is transported to the product measure of two
standard real Gaussians by `map_pi_eq_stdGaussian` and `measurePreserving_piFinTwo`.)
Swapping the two coordinates gives E11 = E[x² / √(y² + 4 x²)], so
  2 * E11 - E00 = E[x² * (2 / √(y² + 4 x²) - 1 / √(x² + 4 y²))],
and the integrand is nonnegative (because y² + 4 x² ≤ 4 (x² + 4 y²)) and positive when x * y ≠ 0,
a set of full measure.  Hence 2 * E11 - E00 > 0, a contradiction.
Integrability of both entries is proved directly (bounded by |x|, resp. |y|), so the argument does
not use the integrability conjunct of the statement and refutes the variant without it as well.
-/

namespace OMA.P_mo_325243

open MeasureTheory ProbabilityTheory

/-- The product of two standard real Gaussians. -/
noncomputable abbrev P2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- `x² / √(x² + 4 y²)`, the (0,0) integrand in coordinates. -/
noncomputable def Fq (p : ℝ × ℝ) : ℝ := p.1 * p.1 / Real.sqrt (p.1 ^ 2 + 4 * p.2 ^ 2)

/-- `y² / √(x² + 4 y²)`, the (1,1) integrand in coordinates. -/
noncomputable def Gq (p : ℝ × ℝ) : ℝ := p.2 * p.2 / Real.sqrt (p.1 ^ 2 + 4 * p.2 ^ 2)

/-- `2 * Gq (swap p) - Fq p`, the integrand of `2 * E11 - E00` after the coordinate swap. -/
noncomputable def Dq (p : ℝ × ℝ) : ℝ := 2 * Gq p.swap - Fq p

lemma Dq_eq (x y : ℝ) (hx : x ≠ 0) :
    Dq (x, y) = x * x * (2 * Real.sqrt (x ^ 2 + 4 * y ^ 2) - Real.sqrt (y ^ 2 + 4 * x ^ 2)) /
      (Real.sqrt (y ^ 2 + 4 * x ^ 2) * Real.sqrt (x ^ 2 + 4 * y ^ 2)) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hA : 0 < Real.sqrt (y ^ 2 + 4 * x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < Real.sqrt (x ^ 2 + 4 * y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hA' := hA.ne'
  have hB' := hB.ne'
  simp only [Dq, Gq, Fq, Prod.swap_prod_mk]
  field_simp

lemma Dq_nonneg (p : ℝ × ℝ) : 0 ≤ Dq p := by
  obtain ⟨x, y⟩ := p
  by_cases hx : x = 0
  · subst hx
    simp [Dq, Gq, Fq]
  · rw [Dq_eq x y hx]
    have hx2 : 0 < x ^ 2 := by positivity
    have hB2 : Real.sqrt (x ^ 2 + 4 * y ^ 2) ^ 2 = x ^ 2 + 4 * y ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hle : Real.sqrt (y ^ 2 + 4 * x ^ 2) ≤ 2 * Real.sqrt (x ^ 2 + 4 * y ^ 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg y, hB2]
    apply div_nonneg
    · exact mul_nonneg (mul_self_nonneg x) (by linarith)
    · positivity

lemma Dq_pos (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : 0 < Dq (x, y) := by
  rw [Dq_eq x y hx]
  have hx2 : 0 < x ^ 2 := by positivity
  have hy2 : 0 < y ^ 2 := by positivity
  have hB2 : Real.sqrt (x ^ 2 + 4 * y ^ 2) ^ 2 = x ^ 2 + 4 * y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hB : 0 < Real.sqrt (x ^ 2 + 4 * y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hlt : Real.sqrt (y ^ 2 + 4 * x ^ 2) < 2 * Real.sqrt (x ^ 2 + 4 * y ^ 2) := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [hB2, hy2]
  apply div_pos
  · exact mul_pos (mul_self_pos.2 hx) (by linarith)
  · positivity

/-- Core analytic fact on `ℝ × ℝ`: `E00 < 2 * E11`. -/
lemma core (hF : Integrable Fq P2) (hG : Integrable Gq P2) :
    ∫ p, Fq p ∂P2 < 2 * ∫ p, Gq p ∂P2 := by
  have hmp : MeasurePreserving Prod.swap P2 P2 := Measure.measurePreserving_swap
  have hGs : Integrable (fun p : ℝ × ℝ => Gq p.swap) P2 := hmp.integrable_comp_of_integrable hG
  have hD : Integrable Dq P2 := (hGs.const_mul 2).sub hF
  have hnn : 0 ≤ Dq := fun p => Dq_nonneg p
  have hpos : 0 < ∫ p, Dq p ∂P2 := by
    rw [integral_pos_iff_support_of_nonneg hnn hD]
    have hnull : gaussianReal 0 1 {0} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
    have hone : gaussianReal 0 1 ({0}ᶜ : Set ℝ) = 1 :=
      (prob_compl_eq_one_iff (measurableSet_singleton 0)).2 hnull
    have hS : P2 (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) = 1 := by
      rw [Measure.prod_prod, hone, one_mul]
    have hsub : (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) ⊆ Function.support Dq := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact (Dq_pos x y (Set.mem_compl_singleton_iff.mp hx)
        (Set.mem_compl_singleton_iff.mp hy)).ne'
    calc (0 : ENNReal) < 1 := one_pos
      _ = P2 (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := hS.symm
      _ ≤ P2 (Function.support Dq) := measure_mono hsub
  have hint : ∫ p, Dq p ∂P2 = 2 * ∫ p, Gq p ∂P2 - ∫ p, Fq p ∂P2 := by
    have h1 : ∫ p : ℝ × ℝ, Gq p.swap ∂P2 = ∫ p, Gq p ∂P2 := integral_prod_swap Gq
    calc ∫ p, Dq p ∂P2 = ∫ p, (2 * Gq p.swap - Fq p) ∂P2 := rfl
      _ = 2 * ∫ p, Gq p.swap ∂P2 - ∫ p, Fq p ∂P2 := by
          rw [integral_sub (hGs.const_mul 2) hF, integral_const_mul]
      _ = 2 * ∫ p, Gq p ∂P2 - ∫ p, Fq p ∂P2 := by rw [h1]
  linarith

/-- Transfer of integrals from `stdGaussian (EuclideanSpace ℝ (Fin 2))` to `ℝ × ℝ`. -/
lemma integral_std2 (G : ℝ × ℝ → ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 2), G (v 0, v 1) ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      ∫ p, G p ∂P2 := by
  have h1 := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.integral_map
    (μ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
    (fun v : EuclideanSpace ℝ (Fin 2) => G (v 0, v 1))
  have h2 := (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).integral_comp' G
  rw [← map_pi_eq_stdGaussian]
  exact h1.trans h2

/-- The matrix `diag(1, 2)`. -/
noncomputable def M2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]

lemma M2_posDef : M2.PosDef := by
  unfold M2
  refine Matrix.PosDef.diagonal ?_
  intro i
  fin_cases i <;> norm_num

lemma M2_inv : M2⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
  apply Matrix.inv_eq_right_inv
  rw [M2, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, Matrix.one_apply]

lemma norm_M2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin M2 v‖ = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
  have h0 : (Matrix.toEuclideanLin M2 v) 0 = v 0 := by
    show Matrix.mulVec M2 (WithLp.ofLp v) 0 = v 0
    simp [M2, Matrix.mulVec_diagonal]
  have h1 : (Matrix.toEuclideanLin M2 v) 1 = 2 * v 1 := by
    show Matrix.mulVec M2 (WithLp.ofLp v) 1 = 2 * v 1
    simp [M2, Matrix.mulVec_diagonal]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

lemma entry00 (v : EuclideanSpace ℝ (Fin 2)) :
    OMA.S_mo_325243.outerOverNorm M2 v 0 0 = Fq (v 0, v 1) := by
  simp only [OMA.S_mo_325243.outerOverNorm, Matrix.of_apply, norm_M2]
  rfl

lemma entry11 (v : EuclideanSpace ℝ (Fin 2)) :
    OMA.S_mo_325243.outerOverNorm M2 v 1 1 = Gq (v 0, v 1) := by
  simp only [OMA.S_mo_325243.outerOverNorm, Matrix.of_apply, norm_M2]
  rfl

lemma expect00 : OMA.S_mo_325243.expectation M2 0 0 = ∫ p, Fq p ∂P2 := by
  simp only [OMA.S_mo_325243.expectation, Matrix.of_apply, entry00]
  exact integral_std2 Fq

lemma expect11 : OMA.S_mo_325243.expectation M2 1 1 = ∫ p, Gq p ∂P2 := by
  simp only [OMA.S_mo_325243.expectation, Matrix.of_apply, entry11]
  exact integral_std2 Gq

/-- A bound used for integrability: `|t * t / s| ≤ |t|` whenever `|t| ≤ s`. -/
lemma frac_le (t s : ℝ) (hs : |t| ≤ s) : ‖t * t / s‖ ≤ |t| := by
  rcases eq_or_lt_of_le ((abs_nonneg t).trans hs) with h0 | hpos
  · rw [← h0] at hs
    have ht : t = 0 := abs_nonpos_iff.1 hs
    simp [ht]
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_mul, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg t)

/-- The (0,0) integrand is integrable (it is bounded by `|x|`). -/
lemma integrable_Fq : Integrable Fq P2 := by
  have hg : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs
  have hI : Integrable (fun p : ℝ × ℝ => |p.1|) P2 := hg.comp_fst (gaussianReal 0 1)
  have hm : Measurable Fq := by
    unfold Fq
    fun_prop
  refine hI.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  exact frac_le p.1 _ (Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2]))

/-- The (1,1) integrand is integrable (it is bounded by `|y|`). -/
lemma integrable_Gq : Integrable Gq P2 := by
  have hg : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs
  have hI : Integrable (fun p : ℝ × ℝ => |p.2|) P2 := hg.comp_snd (gaussianReal 0 1)
  have hm : Measurable Gq := by
    unfold Gq
    fun_prop
  refine hI.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  exact frac_le p.2 _ (Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))

/-- The conclusion of the statement fails for `M = diag(1, 2)`: this uses only the equality part
(integrability of the two entries needed is proved above, not assumed). -/
lemma contra (C : ℝ) (hC : OMA.S_mo_325243.expectation M2 = C • M2⁻¹) : False := by
  have hF : Integrable Fq P2 := integrable_Fq
  have hG : Integrable Gq P2 := integrable_Gq
  have e00 := congrFun (congrFun hC 0) 0
  have e11 := congrFun (congrFun hC 1) 1
  have m00 : (C • M2⁻¹) 0 0 = C := by simp [M2_inv]
  have m11 : (C • M2⁻¹) 1 1 = C * (1 / 2) := by simp [M2_inv]
  rw [expect00, m00] at e00
  rw [expect11, m11] at e11
  have := core hF hG
  linarith

end OMA.P_mo_325243

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325243.main) := by
  intro h
  obtain ⟨_, C, hC⟩ := h 2 OMA.P_mo_325243.M2 OMA.P_mo_325243.M2_posDef
  exact OMA.P_mo_325243.contra C hC

import OMAStatements.S_mo_401745
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Atoms
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# A finite continuous-kernel transform without a bounded square root

In the Fourier basis, a uniformly convergent kernel realizes a weighted
unilateral shift. The closure of its range is a hyperplane, and the
closure of the range of its square is strictly smaller. A bounded
square root would force these two closed ranges to coincide. The
measure-preserving interval parametrization carries the example to
Lebesgue measure on the unit interval.

Question: Asma.
Source: https://mathoverflow.net/questions/401745
Formalization: Maurizio Parton with Codex.
-/

namespace FiniteIntegralTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Operator := E →L[ℂ] E

noncomputable def closedRange (A : Operator (E := E)) : Submodule ℂ E :=
  A.toLinearMap.range.topologicalClosure

theorem closedRange_comp (A B : Operator (E := E)) :
    closedRange (A.comp B) = (Submodule.map A.toLinearMap (closedRange B)).topologicalClosure := by
  apply SetLike.coe_injective
  change closure (Set.range (A ∘ B)) = closure (A '' closure (Set.range B))
  rw [closure_image_closure A.continuous, Set.range_comp]

theorem closedRange_self_comp_le (A : Operator (E := E)) :
    closedRange (A.comp A) ≤ closedRange A := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨A x, rfl⟩

theorem no_square_root_of_closed_ranges (T : Operator (E := E))
    (hplane : IsCoatom (closedRange T)) (hshrink : closedRange (T.comp T) ≠ closedRange T) :
    ¬ ∃ S : Operator (E := E), S.comp S = T := by
  rintro ⟨S, rfl⟩
  have hsub := closedRange_self_comp_le S
  rcases hplane.le_iff.mp hsub with htop | hstable
  · apply hplane.ne_top
    rw [closedRange_comp, htop, Submodule.map_top]
    exact htop
  · apply hshrink
    have hperm : (Submodule.map S.toLinearMap (closedRange S)).topologicalClosure = closedRange S :=
      (closedRange_comp _ _).symm.trans hstable.symm
    have hcomp : (S.comp S).comp (S.comp S) = S.comp (S.comp (S.comp S)) := by rfl
    rw [hcomp, closedRange_comp, closedRange_comp S (S.comp S), ← hstable, hperm, hperm]

end FiniteIntegralTransform

namespace FiniteIntegralTransform

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def weight (n : ℕ) : ℂ := (1 / 2) ^ (n + 1)

noncomputable def shiftTerm (b : HilbertBasis ℕ ℂ E) (n : ℕ) : Operator (E := E) :=
  weight n • rankOne ℂ (b (n + 1)) (b n)

noncomputable def weightedShift (b : HilbertBasis ℕ ℂ E) : Operator (E := E) :=
  ∑' n, shiftTerm b n

theorem shiftTerm_summable (b : HilbertBasis ℕ ℂ E) : Summable (shiftTerm b) := by
  apply Summable.of_norm
  have hn : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h := (summable_geometric_of_norm_lt_one hn).norm
  have ht := (summable_nat_add_iff (f := fun n => ‖(1 / 2 : ℂ) ^ n‖) 1).2 h
  simpa [shiftTerm, weight, norm_smul, b.orthonormal.norm_eq_one] using ht

theorem weightedShift_apply (b : HilbertBasis ℕ ℂ E) (x : E) :
    weightedShift b x = ∑' n, (weight n * inner ℂ (b n) x) • b (n + 1) := by
  simpa [weightedShift, shiftTerm, smul_smul] using
    (ContinuousLinearMap.apply ℂ E x).map_tsum (shiftTerm_summable b)

theorem weightedShift_basis (b : HilbertBasis ℕ ℂ E) (n : ℕ) :
    weightedShift b (b n) = weight n • b (n + 1) := by
  rw [weightedShift_apply, tsum_eq_single n]
  · simp [b.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp b.orthonormal, hj]

theorem weightedShift_hit_basis (b : HilbertBasis ℕ ℂ E) (n : ℕ) :
    b (n + 1) ∈ (weightedShift b).toLinearMap.range := by
  have hw : weight n ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨(weight n)⁻¹ • b n, ?_⟩
  change weightedShift b ((weight n)⁻¹ • b n) = _
  rw [map_smul, weightedShift_basis, smul_smul, inv_mul_cancel₀ hw, one_smul]

private theorem shift_coordinates (b : HilbertBasis ℕ ℂ E) (k : ℕ) (x : E) :
    HasSum (fun n => weight n * inner ℂ (b n) x * inner ℂ (b k) (b (n + 1)))
      (inner ℂ (b k) (weightedShift b x)) := by
  have hs := (ContinuousLinearMap.apply ℂ E x).hasSum (shiftTerm_summable b).hasSum
  simpa [weightedShift, shiftTerm, smul_smul, mul_assoc] using (innerSL ℂ (b k)).hasSum hs

theorem first_coordinate_zero (b : HilbertBasis ℕ ℂ E) (x : E) :
    inner ℂ (b 0) (weightedShift b x) = 0 := by
  rw [← (shift_coordinates b 0 x).tsum_eq]
  simp [orthonormal_iff_ite.mp b.orthonormal]

theorem second_coordinate (b : HilbertBasis ℕ ℂ E) (x : E) :
    inner ℂ (b 1) (weightedShift b x) = weight 0 * inner ℂ (b 0) x := by
  rw [← (shift_coordinates b 1 x).tsum_eq, tsum_eq_single 0]
  · simp [b.orthonormal.norm_eq_one]
  · intro j hj
    simp [orthonormal_iff_ite.mp b.orthonormal, hj]

theorem closedRange_weightedShift (b : HilbertBasis ℕ ℂ E) :
    closedRange (weightedShift b) = (innerSL ℂ (b 0)).ker := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ (b 0)).isClosed_ker
    rintro _ ⟨x, rfl⟩
    exact first_coordinate_zero b x
  · intro x hx
    refine mem_closure_of_tendsto (b.hasSum_repr x) (Filter.Eventually.of_forall ?_)
    intro s
    refine sum_mem ?_
    intro i hi
    cases i with
    | zero =>
      have hzero : inner ℂ (b 0) x = 0 := hx
      simp [b.repr_apply_apply, hzero]
    | succ i =>
      exact Submodule.smul_mem _ _ (weightedShift_hit_basis b i)

private theorem first_coordinate_hyperplane (b : HilbertBasis ℕ ℂ E) :
    IsCoatom (innerSL ℂ (b 0)).ker := by
  let F : E →L[ℂ] ℂ := innerSL ℂ (b 0)
  have hb : F (b 0) = 1 := by
    simpa [F] using (orthonormal_iff_ite.mp b.orthonormal 0 0)
  refine ⟨?_, ?_⟩
  · intro heq
    have hmem : b 0 ∈ F.ker := by rw [heq]; trivial
    exact one_ne_zero (hb.symm.trans hmem)
  · intro M hM
    obtain ⟨x, hx, hxker⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hM)
    change F x ≠ 0 at hxker
    apply top_unique
    intro y _
    let c := F y / F x
    have hker : y - c • x ∈ F.ker := by
      change F (y - c • x) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hxker, sub_self]
    simpa using M.add_mem (hM.le hker) (M.smul_mem c hx)

theorem weightedShift_no_square_root (b : HilbertBasis ℕ ℂ E) :
    ¬ ∃ S : Operator (E := E), S.comp S = weightedShift b := by
  apply no_square_root_of_closed_ranges
  · rw [closedRange_weightedShift]
    exact first_coordinate_hyperplane b
  · intro hsame
    have hsecond : closedRange ((weightedShift b).comp (weightedShift b)) ≤
        (innerSL ℂ (b 1)).ker := by
      apply Submodule.topologicalClosure_minimal _ _ (innerSL ℂ (b 1)).isClosed_ker
      rintro _ ⟨x, rfl⟩
      change inner ℂ (b 1) (weightedShift b (weightedShift b x)) = 0
      rw [second_coordinate, first_coordinate_zero, mul_zero]
    have hmem := (weightedShift b).toLinearMap.range.le_topologicalClosure
      (weightedShift_hit_basis b 0)
    have hz : inner ℂ (b 1) (b 1) = 0 := hsecond (hsame.symm ▸ hmem)
    rw [orthonormal_iff_ite.mp b.orthonormal, if_pos rfl] at hz
    exact one_ne_zero hz

end FiniteIntegralTransform

open MeasureTheory AddCircle InnerProductSpace
open scoped ENNReal ComplexConjugate

namespace FiniteIntegralTransform

abbrev Domain := AddCircle (1 : ℝ)

local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable abbrev circleProbability : Measure Domain := haarAddCircle

noncomputable abbrev CircleL2 := Lp ℂ 2 circleProbability

noncomputable def monomial (n : ℕ) : C(Domain, ℂ) :=
  fourier (Equiv.intEquivNat.symm n)

theorem norm_monomial_apply (n : ℕ) (x : Domain) : ‖monomial n x‖ = 1 := by
  simp [monomial, fourier_apply, Circle.norm_coe]

noncomputable def circleBasis : HilbertBasis ℕ ℂ CircleL2 := by
  let b : HilbertBasis ℤ ℂ CircleL2 := fourierBasis
  apply HilbertBasis.mk (b.orthonormal.comp Equiv.intEquivNat.symm Equiv.intEquivNat.symm.injective)
  rw [Set.range_comp, Equiv.intEquivNat.symm.range_eq_univ, Set.image_univ, b.dense_span]

theorem circleBasis_apply (n : ℕ) : circleBasis n = fourierBasis (Equiv.intEquivNat.symm n) := by
  unfold circleBasis
  rw [HilbertBasis.coe_mk]
  rfl

theorem monomial_toLp (n : ℕ) :
    ContinuousMap.toLp 2 circleProbability ℂ (monomial n) = circleBasis n := by
  rw [circleBasis_apply, coe_fourierBasis]
  rfl

theorem circleBasis_coefficient (f : CircleL2) (n : ℕ) :
    inner ℂ (circleBasis n) f = fourierCoeff f (Equiv.intEquivNat.symm n) := by
  rw [circleBasis_apply, ← HilbertBasis.repr_apply_apply, fourierBasis_repr]

noncomputable def kernelTerm (n : ℕ) : C(Domain × Domain, ℂ) where
  toFun p := weight n * monomial (n + 1) p.1 * conj (monomial n p.2)
  continuous_toFun := by fun_prop

noncomputable def shiftKernel : C(Domain × Domain, ℂ) := ∑' n, kernelTerm n

theorem summable_norm_weight : Summable (fun n => ‖weight n‖) := by
  have h := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).norm
  exact (summable_nat_add_iff (f := fun n => ‖(1 / 2 : ℂ) ^ n‖) 1).2 h

theorem norm_kernelTerm_apply (n : ℕ) (p : Domain × Domain) : ‖kernelTerm n p‖ = ‖weight n‖ := by
  simp [kernelTerm, norm_monomial_apply]

theorem kernelTerm_summable : Summable kernelTerm := by
  apply Summable.of_norm
  refine summable_norm_weight.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun p => (norm_kernelTerm_apply n p).le

theorem shiftKernel_apply (p : Domain × Domain) : shiftKernel p = ∑' n, kernelTerm n p := by
  exact (ContinuousMap.evalCLM ℂ p).map_tsum kernelTerm_summable

noncomputable def outputTerm (f : CircleL2) (n : ℕ) : C(Domain, ℂ) :=
  (weight n * fourierCoeff f (Equiv.intEquivNat.symm n)) • monomial (n + 1)

theorem outputTerm_summable (f : CircleL2) : Summable (outputTerm f) := by
  apply Summable.of_norm
  refine (summable_norm_weight.mul_right ‖f‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  rw [outputTerm, ContinuousMap.smul_apply, smul_eq_mul, norm_mul, norm_monomial_apply, mul_one,
    norm_mul, ← circleBasis_coefficient]
  exact mul_le_mul_of_nonneg_left (by
    simpa [circleBasis.orthonormal.norm_eq_one] using norm_inner_le_norm (circleBasis n) f)
    (norm_nonneg _)

theorem outputTerm_integral (f : CircleL2) (n : ℕ) (x : Domain) :
    outputTerm f n x = ∫ y, kernelTerm n (x, y) * f y ∂circleProbability := by
  have heq : (fun y => kernelTerm n (x, y) * f y) =
      fun y => (weight n * monomial (n + 1) x) *
        (fourier (-Equiv.intEquivNat.symm n) y * f y) := by
    funext y
    rw [fourier_neg]
    simp only [kernelTerm, ContinuousMap.coe_mk, monomial]
    ring
  rw [heq, integral_const_mul]
  simp only [outputTerm, ContinuousMap.smul_apply, smul_eq_mul, fourierCoeff]
  ring

theorem output_has_kernel (f : CircleL2) (x : Domain) :
    (∑' n, outputTerm f n) x = ∫ y, shiftKernel (x, y) * f y ∂circleProbability := by
  have hf : Integrable f circleProbability := (Lp.memLp f).integrable (by norm_num)
  have hterms (n : ℕ) : Integrable (fun y => kernelTerm n (x, y) * f y) circleProbability := by
    apply hf.bdd_mul
    · exact ((kernelTerm n).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => (norm_kernelTerm_apply n (x, y)).le
  have hnorm (n : ℕ) : (∫ y, ‖kernelTerm n (x, y) * f y‖ ∂circleProbability) =
      ‖weight n‖ * ∫ y, ‖f y‖ ∂circleProbability := by
    simp_rw [norm_mul, norm_kernelTerm_apply, integral_const_mul]
  have hlim := integral_tsum_of_summable_integral_norm hterms
    (by simpa only [hnorm] using summable_norm_weight.mul_right (∫ y, ‖f y‖ ∂circleProbability))
  have hprod (y : Domain) : Summable (fun n => kernelTerm n (x, y)) :=
    ((ContinuousMap.evalCLM ℂ (x, y)).hasSum kernelTerm_summable.hasSum).summable
  rw [show (∑' n, outputTerm f n) x = ∑' n, outputTerm f n x from
    (ContinuousMap.evalCLM ℂ x).map_tsum (outputTerm_summable f)]
  simp_rw [outputTerm_integral]
  rw [hlim]
  congr 1
  funext y
  rw [(hprod y).tsum_mul_right, shiftKernel_apply]

theorem circleShift_representation (f : CircleL2) :
    (weightedShift circleBasis f : Domain → ℂ) =ᵐ[circleProbability]
      fun x => ∫ y, shiftKernel (x, y) * f y ∂circleProbability := by
  have hL2 : ContinuousMap.toLp 2 circleProbability ℂ (∑' n, outputTerm f n) =
      weightedShift circleBasis f := by
    rw [(ContinuousMap.toLp 2 circleProbability ℂ).map_tsum (outputTerm_summable f), weightedShift_apply]
    congr 1
    funext n
    rw [outputTerm, map_smul, monomial_toLp, circleBasis_coefficient]
  rw [← hL2]
  exact (ContinuousMap.coeFn_toLp (μ := circleProbability) (∑' n, outputTerm f n)).trans
    (Filter.Eventually.of_forall (output_has_kernel f))

theorem continuous_kernel_without_bounded_square_root :
    ∃ (K : C(Domain × Domain, ℂ)) (T : CircleL2 →L[ℂ] CircleL2),
      (∀ f, (T f : Domain → ℂ) =ᵐ[circleProbability]
        fun x => ∫ y, K (x, y) * f y ∂circleProbability) ∧
      ¬ ∃ S : CircleL2 →L[ℂ] CircleL2, S.comp S = T :=
  ⟨shiftKernel, weightedShift circleBasis, circleShift_representation,
    weightedShift_no_square_root circleBasis⟩

end FiniteIntegralTransform

open MeasureTheory AddCircle Set
open scoped ENNReal

namespace FiniteIntegralTransform

abbrev UnitInterval := Ioc (0 : ℝ) (0 + 1)

noncomputable abbrev intervalMeasure : Measure UnitInterval := Measure.comap Subtype.val volume

noncomputable abbrev IntervalL2 := Lp ℂ 2 intervalMeasure

local instance positiveIntervalPeriod : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def intervalEquiv : Domain ≃ᵐ UnitInterval := AddCircle.measurableEquivIoc 1 0

theorem measurePreserving_intervalEquiv : MeasurePreserving intervalEquiv circleProbability intervalMeasure := by
  have hμ : (volume : Measure Domain) = circleProbability := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [circleProbability]
  rw [← hμ]
  exact AddCircle.measurePreserving_equivIoc 1

theorem measurePreserving_intervalEquiv_symm :
    MeasurePreserving intervalEquiv.symm intervalMeasure circleProbability :=
  measurePreserving_intervalEquiv.symm intervalEquiv

noncomputable def toCircleL2 : IntervalL2 →L[ℂ] CircleL2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ intervalEquiv measurePreserving_intervalEquiv).toContinuousLinearMap

noncomputable def fromCircleL2 : CircleL2 →L[ℂ] IntervalL2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ intervalEquiv.symm measurePreserving_intervalEquiv_symm).toContinuousLinearMap

theorem fromCircle_toCircle (f : IntervalL2) : fromCircleL2 (toCircleL2 f) = f := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving (toCircleL2 f) measurePreserving_intervalEquiv_symm
  have h₂ := measurePreserving_intervalEquiv_symm.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f measurePreserving_intervalEquiv)
  exact (h₁.trans h₂).trans (Filter.Eventually.of_forall fun x => by simp [Function.comp_apply])

theorem toCircle_fromCircle (f : CircleL2) : toCircleL2 (fromCircleL2 f) = f := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving (fromCircleL2 f) measurePreserving_intervalEquiv
  have h₂ := measurePreserving_intervalEquiv.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f measurePreserving_intervalEquiv_symm)
  exact (h₁.trans h₂).trans (Filter.Eventually.of_forall fun x => by simp [Function.comp_apply])

noncomputable def intervalKernel : C(ℝ × ℝ, ℂ) where
  toFun p := shiftKernel ((p.1 : Domain), (p.2 : Domain))
  continuous_toFun := shiftKernel.continuous.comp
    (((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd))

noncomputable def intervalShift : IntervalL2 →L[ℂ] IntervalL2 :=
  fromCircleL2.comp ((weightedShift circleBasis).comp toCircleL2)

theorem intervalShift_integral (f : IntervalL2) :
    (intervalShift f : UnitInterval → ℂ) =ᵐ[intervalMeasure]
      fun x => ∫ y : UnitInterval, intervalKernel (x.val, y.val) * f y ∂intervalMeasure := by
  have hf : ⇑(toCircleL2 f) =ᵐ[circleProbability] f ∘ intervalEquiv :=
    Lp.coeFn_compMeasurePreserving f measurePreserving_intervalEquiv
  have hout : ⇑(intervalShift f) =ᵐ[intervalMeasure]
      (⇑(weightedShift circleBasis (toCircleL2 f))) ∘ intervalEquiv.symm :=
    Lp.coeFn_compMeasurePreserving _ measurePreserving_intervalEquiv_symm
  have hkernel := measurePreserving_intervalEquiv_symm.quasiMeasurePreserving.ae_eq_comp
    (circleShift_representation (toCircleL2 f))
  filter_upwards [hout, hkernel] with x hx hxk
  calc
    intervalShift f x = ∫ z, shiftKernel (intervalEquiv.symm x, z) * toCircleL2 f z ∂circleProbability :=
      hx.trans hxk
    _ = ∫ z, intervalKernel (x.val, (intervalEquiv z).val) * f (intervalEquiv z) ∂circleProbability := by
      apply integral_congr_ae
      filter_upwards [hf] with z hz
      simp only [Function.comp_apply] at hz
      rw [hz]
      change shiftKernel ((x.val : Domain), z) * f (intervalEquiv z) =
        shiftKernel ((x.val : Domain), ((intervalEquiv z).val : Domain)) * f (intervalEquiv z)
      rw [show ((intervalEquiv z).val : Domain) = z from intervalEquiv.symm_apply_apply z]
    _ = ∫ y : UnitInterval, intervalKernel (x.val, y.val) * f y ∂intervalMeasure :=
      measurePreserving_intervalEquiv.integral_comp' (fun y : UnitInterval =>
        intervalKernel (x.val, y.val) * f y)

theorem intervalShift_no_square_root : ¬ ∃ S : IntervalL2 →L[ℂ] IntervalL2,
    S.comp S = intervalShift := by
  rintro ⟨S, hS⟩
  apply weightedShift_no_square_root circleBasis
  let R := toCircleL2.comp (S.comp fromCircleL2)
  refine ⟨R, ContinuousLinearMap.ext fun f => ?_⟩
  change toCircleL2 (S (fromCircleL2 (toCircleL2 (S (fromCircleL2 f))))) = weightedShift circleBasis f
  rw [fromCircle_toCircle, show S (S (fromCircleL2 f)) = intervalShift (fromCircleL2 f) from
    DFunLike.congr_fun hS (fromCircleL2 f)]
  simp only [intervalShift, ContinuousLinearMap.comp_apply, toCircle_fromCircle]

theorem interval_kernel_without_root :
    ∃ (K : C(ℝ × ℝ, ℂ)) (T : IntervalL2 →L[ℂ] IntervalL2),
      (∀ f, (T f : UnitInterval → ℂ) =ᵐ[intervalMeasure]
        fun x => ∫ y : UnitInterval, K (x.val, y.val) * f y ∂intervalMeasure) ∧
      ¬ ∃ S : IntervalL2 →L[ℂ] IntervalL2, S.comp S = T :=
  ⟨intervalKernel, intervalShift, intervalShift_integral, intervalShift_no_square_root⟩

end FiniteIntegralTransform

open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401745.main) := by
  intro h
  obtain ⟨K, T, hK, hroot⟩ := FiniteIntegralTransform.interval_kernel_without_root
  obtain ⟨S, _, hone, hadd⟩ := h K T hK
  apply hroot
  refine ⟨S (1 / 2), ?_⟩
  rw [← hadd, show (1 / 2 : ℝ≥0) + 1 / 2 = 1 by norm_num, hone]

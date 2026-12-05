import OMAStatements.S_mo_351980
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace OMA.S_mo_351980

noncomputable section

private abbrev Index (n : ℕ) := Fin (n + 2)
private abbrev Mat (n : ℕ) := Matrix (Index n) (Index n) ℝ
private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Index n)

private theorem continuous_quadraticForm (n : ℕ) :
    Continuous (fun p : Mat n × Vec n => quadraticForm p.1 p.2) := by
  simp only [quadraticForm, mulVec, dotProduct]
  have hv (i : Index n) : Continuous (fun p : Mat n × Vec n => WithLp.ofLp p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Index n => ℝ) i).comp continuous_snd
  exact continuous_finsetSum _ fun i _ => (hv i).mul <|
    continuous_finsetSum _ fun j _ => ((continuous_apply_apply i j).comp continuous_fst).mul (hv j)

private theorem continuous_largestEigenvalue (n : ℕ) :
    Continuous (largestEigenvalue (n := n)) := by
  exact (isCompact_sphere (0 : Vec n) 1).continuous_sSup (continuous_quadraticForm n)

private theorem unitSphere_nonempty (n : ℕ) :
    (Metric.sphere (0 : Vec n) 1).Nonempty := by
  exact NormedSpace.sphere_nonempty.mpr zero_le_one

private theorem quadraticForm_le {n : ℕ} (A : Mat n) {x : Vec n}
    (hx : x ∈ Metric.sphere 0 1) :
    quadraticForm A x ≤ largestEigenvalue A := by
  have hc : Continuous (quadraticForm A) :=
    (continuous_quadraticForm n).comp (continuous_const.prodMk continuous_id)
  exact le_csSup ((isCompact_sphere (0 : Vec n) 1).image hc).bddAbove ⟨x, hx, rfl⟩

private theorem exists_rayleigh_max {n : ℕ} (A : Mat n) :
    ∃ x : Vec n, x ∈ Metric.sphere 0 1 ∧ quadraticForm A x = largestEigenvalue A := by
  have hc : Continuous (quadraticForm A) :=
    (continuous_quadraticForm n).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx, h⟩ := (isCompact_sphere (0 : Vec n) 1).exists_sSup_image_eq
    (unitSphere_nonempty n) hc.continuousOn
  exact ⟨x, hx, h.symm⟩

private theorem quadraticForm_inner {n : ℕ} (A : Mat n) (x : Vec n) :
    quadraticForm A x = ⟪A.toEuclideanLin x, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change quadraticForm A x = WithLp.ofLp x ⬝ᵥ star (A *ᵥ WithLp.ofLp x)
  simp [quadraticForm]

private theorem rayleigh_max_eigenvector {n : ℕ} {A : Mat n} (hA : A.IsHermitian)
    {x : Vec n} (hx : x ∈ Metric.sphere 0 1)
    (hmax : quadraticForm A x = largestEigenvalue A) :
    A *ᵥ WithLp.ofLp x = largestEigenvalue A • WithLp.ofLp x := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hT : IsSelfAdjoint T := by
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).toSelfAdjoint.prop
  have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hinner (y : Vec n) : T.reApplyInnerSelf y = quadraticForm A y := by
    rw [quadraticForm_inner, ContinuousLinearMap.reApplyInnerSelf_apply]
    rfl
  have hOn : IsMaxOn T.reApplyInnerSelf (Metric.sphere 0 ‖x‖) x := by
    rw [hxnorm, isMaxOn_iff]
    intro y hy
    simp only [hinner, hmax]
    exact quadraticForm_le A hy
  have h := hT.eq_smul_self_of_isLocalExtrOn_real (Or.inr hOn.localize)
  have hq : T.rayleighQuotient x = largestEigenvalue A := by
    simp [ContinuousLinearMap.rayleighQuotient, hxnorm, hinner, hmax]
  rw [hq] at h
  exact congrArg WithLp.ofLp h

private theorem quadraticForm_affine {n : ℕ} (A D : Mat n) (t : ℝ) (x : Vec n) :
    quadraticForm (A + t • D) x = quadraticForm A x + t * quadraticForm D x := by
  simp [quadraticForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]

private theorem largestEigenvalue_add_scalar {n : ℕ} (A : Mat n) (c : ℝ) :
    largestEigenvalue (A + c • (1 : Mat n)) = largestEigenvalue A + c := by
  have hq (x : Vec n) (hx : x ∈ Metric.sphere 0 1) :
      quadraticForm (A + c • (1 : Mat n)) x = quadraticForm A x + c := by
    have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have h1 : quadraticForm (1 : Mat n) x = 1 := by
      rw [quadraticForm_inner, Matrix.toLpLin_apply, Matrix.one_mulVec,
        WithLp.toLp_ofLp, real_inner_self_eq_norm_sq, hxnorm]
      norm_num
    rw [quadraticForm_affine, h1, mul_one]
  obtain ⟨x, hx, hxm⟩ := exists_rayleigh_max A
  obtain ⟨y, hy, hym⟩ := exists_rayleigh_max (A + c • (1 : Mat n))
  have h₁ := quadraticForm_le (A + c • (1 : Mat n)) hx
  have h₂ := quadraticForm_le A hy
  rw [hq x hx, hxm] at h₁
  rw [hq y hy] at hym
  linarith

private theorem hermitian_line {n : ℕ} {A : Mat n} (hA : A.IsHermitian)
    (d : Index n → ℝ) (t : ℝ) : (A + t • Matrix.diagonal d).IsHermitian := by
  refine hA.add ?_
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

/-- Two minima would share a unit maximizing eigenvector with the same eigenvalue.
Subtracting the two eigenvector equations would put that vector in the kernel of the direction. -/
private theorem line_minimizers_subsingleton {n : ℕ} {A : Mat n} (hA : A.IsHermitian)
    {d : Index n → ℝ} (hd : ∀ i, d i ≠ 0) :
    {s : ℝ | ∀ t : ℝ, largestEigenvalue (A + s • Matrix.diagonal d) ≤
      largestEigenvalue (A + t • Matrix.diagonal d)}.Subsingleton := by
  intro s hs t ht
  change ∀ r : ℝ, largestEigenvalue (A + s • Matrix.diagonal d) ≤
    largestEigenvalue (A + r • Matrix.diagonal d) at hs
  change ∀ r : ℝ, largestEigenvalue (A + t • Matrix.diagonal d) ≤
    largestEigenvalue (A + r • Matrix.diagonal d) at ht
  by_contra hst
  let D := Matrix.diagonal d
  have hsame : largestEigenvalue (A + s • D) = largestEigenvalue (A + t • D) :=
    le_antisymm (hs t) (ht s)
  obtain ⟨x, hx, hmid⟩ := exists_rayleigh_max (A + ((s + t) / 2) • D)
  have hsl := quadraticForm_le (A + s • D) hx
  have htl := quadraticForm_le (A + t • D) hx
  have hm := hs ((s + t) / 2)
  rw [← hmid, quadraticForm_affine] at hm
  rw [quadraticForm_affine] at hsl htl
  change quadraticForm A x + (s + t) / 2 * quadraticForm D x ≥
    largestEigenvalue (A + s • D) at hm
  rw [← hsame] at htl
  have hxs : quadraticForm (A + s • D) x = largestEigenvalue (A + s • D) := by
    rw [quadraticForm_affine]
    linarith only [hsl, htl, hm]
  have hxt : quadraticForm (A + t • D) x = largestEigenvalue (A + t • D) := by
    rw [quadraticForm_affine, ← hsame]
    linarith only [hsl, htl, hm]
  have hes := rayleigh_max_eigenvector (hermitian_line hA d s) hx hxs
  have het := rayleigh_max_eigenvector (hermitian_line hA d t) hx hxt
  rw [← hsame] at het
  have hxzero : x = 0 := by
    apply WithLp.ofLp_injective
    funext i
    have hi := congrFun (hes.trans het.symm) i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal] at hi
    have hprod : (s - t) * d i * WithLp.ofLp x i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (sub_ne_zero.mpr hst) (hd i))
  simp [hxzero] at hx

private def mean (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private def direction (n : ℕ) (i : Index n) : ℝ :=
  firstCoordinate n i - mean n

private theorem direction_ne_zero (n : ℕ) (i : Index n) : direction n i ≠ 0 := by
  have hpos : 0 < mean n := by unfold mean; positivity
  have hlt : mean n < 1 := by
    apply inv_lt_one_of_one_lt₀
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  unfold direction firstCoordinate
  split_ifs <;> linarith

private theorem sum_direction (n : ℕ) : ∑ i, direction n i = 0 := by
  simp [direction, firstCoordinate, Finset.sum_sub_distrib, mean,
    show (n : ℝ) + 2 ≠ 0 by positivity]

private theorem otherEntries_hermitian (n : ℕ) (b : Entry n → ℝ) :
    (otherEntries n b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [otherEntries, max_comm j i, min_comm j i]

private theorem continuous_sampleMatrix (n : ℕ) : Continuous (sampleMatrix n) := by
  have hb : Continuous (fun a : Sample n => otherEntries n a.1) := by
    refine continuous_matrix fun i j => ?_
    unfold otherEntries
    split_ifs <;> fun_prop
  exact hb.add (continuous_snd.smul continuous_const)

private theorem correction_on_line (n : ℕ) (b : Entry n → ℝ) (s q : ℝ) :
    sampleMatrix n (b, s) - Matrix.diagonal (fun i => q * direction n i) =
      (otherEntries n b + (s - q) • Matrix.diagonal (direction n)) +
        (s * mean n) • (1 : Mat n) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [sampleMatrix, direction]
    ring
  · simp [sampleMatrix, Matrix.one_apply_ne h, h]

private def Improves (n : ℕ) (a : Sample n) (q : ℝ) : Prop :=
  largestEigenvalue (sampleMatrix n a - Matrix.diagonal (fun i => q * direction n i)) <
    largestEigenvalue (sampleMatrix n a)

private theorem continuous_correction (n : ℕ) (a : Sample n) :
    Continuous (fun q : ℝ =>
      largestEigenvalue (sampleMatrix n a - Matrix.diagonal (fun i => q * direction n i))) := by
  change Continuous (fun q : ℝ =>
    largestEigenvalue (sampleMatrix n a - Matrix.diagonal (q • direction n)))
  simp_rw [Matrix.diagonal_smul]
  exact (continuous_largestEigenvalue n).comp (continuous_const.sub
    (continuous_id.smul continuous_const))

private theorem measurableSet_improves (n : ℕ) (q : ℝ) :
    MeasurableSet {a : Sample n | Improves n a q} := by
  exact measurableSet_lt ((continuous_largestEigenvalue n).comp
    ((continuous_sampleMatrix n).sub continuous_const)).measurable
    ((continuous_largestEigenvalue n).comp (continuous_sampleMatrix n)).measurable

private theorem exists_rational_improves {n : ℕ} {a : Sample n}
    (h : ∃ q : ℝ, Improves n a q) : ∃ q : ℚ, Improves n a q := by
  have ho : IsOpen {q : ℝ | Improves n a q} :=
    isOpen_lt (continuous_correction n a) continuous_const
  exact Rat.denseRange_cast.exists_mem_open ho h

private theorem improvement_ae (n : ℕ) :
    ∀ᵐ a ∂sampleLaw n, ∃ q : ℚ, Improves n a q := by
  have hm : MeasurableSet {a : Sample n | ∃ q : ℚ, Improves n a q} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion
      (fun q : ℚ => measurableSet_improves n q)
  rw [sampleLaw, Measure.ae_prod_iff_ae_ae hm]
  refine ae_of_all _ fun b => ?_
  let : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let B : Set ℝ := {s | ¬ ∃ q : ℚ, Improves n (b, s) q}
  have hB : B.Subsingleton := by
    refine (line_minimizers_subsingleton (otherEntries_hermitian n b)
      (direction_ne_zero n)).anti ?_
    intro s hs t
    by_contra! ht
    apply hs
    apply exists_rational_improves
    refine ⟨s - t, ?_⟩
    unfold Improves
    have hzero : sampleMatrix n (b, s) =
        (otherEntries n b + s • Matrix.diagonal (direction n)) +
          (s * mean n) • (1 : Mat n) := by
      simpa only [zero_mul, Matrix.diagonal_zero, sub_zero] using correction_on_line n b s 0
    rw [correction_on_line, hzero, largestEigenvalue_add_scalar, largestEigenvalue_add_scalar,
      sub_sub_cancel]
    exact add_lt_add_left ht _
  rw [ae_iff]
  exact hB.countable.measure_zero _

private def rationalAt (k : ℕ) : ℚ := (Denumerable.eqv ℚ).symm k

private def searchPredicate (n : ℕ) (a : Sample n) (k : ℕ) : Prop :=
  Improves n a (rationalAt k) ∨ ¬ ∃ q : ℚ, Improves n a q

private theorem search_exists (n : ℕ) (a : Sample n) : ∃ k, searchPredicate n a k := by
  by_cases h : ∃ q : ℚ, Improves n a q
  · obtain ⟨q, hq⟩ := h
    obtain ⟨k, rfl⟩ := (Denumerable.eqv ℚ).symm.surjective q
    exact ⟨k, Or.inl hq⟩
  · exact ⟨0, Or.inr h⟩

open scoped Classical in
private def selectedIndex (n : ℕ) (a : Sample n) : ℕ :=
  Nat.find (search_exists n a)

open scoped Classical in
/-- Use the first improving rational in the enumeration, with zero on the failure event. -/
private def selectedCorrection (n : ℕ) (a : Sample n) (i : Index n) : ℝ :=
  (if ∃ q : ℚ, Improves n a q then ((rationalAt (selectedIndex n a) : ℚ) : ℝ)
    else 0) * direction n i

private theorem measurable_selectedCorrection (n : ℕ) : Measurable (selectedCorrection n) := by
  have hm : MeasurableSet {a : Sample n | ∃ q : ℚ, Improves n a q} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion
      (fun q : ℚ => measurableSet_improves n q)
  have hidx : Measurable (selectedIndex n) := by
    classical
    exact measurable_find (search_exists n) fun k =>
      (measurableSet_improves n (rationalAt k)).union hm.compl
  have hq : Measurable (fun k : ℕ => ((rationalAt k : ℚ) : ℝ)) :=
    measurable_from_nat
  refine measurable_pi_iff.mpr fun i => ?_
  exact ((hq.comp hidx).piecewise hm measurable_const).mul measurable_const

private theorem selectedCorrection_succeeds (n : ℕ) :
    sampleLaw n {a | largestEigenvalue (sampleMatrix n a -
      Matrix.diagonal (selectedCorrection n a)) < largestEigenvalue (sampleMatrix n a)} = 1 := by
  let : IsProbabilityMeasure (sampleLaw n) := by unfold sampleLaw; infer_instance
  calc
    _ = sampleLaw n Set.univ := by
      apply measure_congr
      filter_upwards [improvement_ae n] with a ha
      have hs : searchPredicate n a (selectedIndex n a) := by
        classical
        exact Nat.find_spec (search_exists n a)
      have h : Improves n a (rationalAt (selectedIndex n a)) :=
        hs.resolve_right (not_not_intro ha)
      apply propext
      change (largestEigenvalue (sampleMatrix n a - Matrix.diagonal (selectedCorrection n a)) <
        largestEigenvalue (sampleMatrix n a)) ↔ True
      have hu : selectedCorrection n a = fun i => (rationalAt (selectedIndex n a) : ℝ) *
          direction n i := by
        funext i
        simp only [selectedCorrection, if_pos ha]
      rw [hu]
      exact iff_true_intro h
    _ = 1 := measure_univ

end
end OMA.S_mo_351980

open OMA.S_mo_351980 in
theorem OMA.solution : type_of% @OMA.S_mo_351980.main := by
  refine ⟨selectedCorrection, measurable_selectedCorrection, ?_, ?_⟩
  · intro n a
    simp [selectedCorrection, ← Finset.mul_sum, sum_direction]
  · simp only [selectedCorrection_succeeds]
    exact tendsto_const_nhds

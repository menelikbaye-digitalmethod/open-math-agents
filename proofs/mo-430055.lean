import OMAStatements.S_mo_430055

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.MO430055

noncomputable def uniform : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure uniform := by
  unfold uniform
  infer_instance

theorem uniform_singleton (x : Bool) : uniform {x} = (2 : ℝ≥0∞)⁻¹ := by
  simp [uniform, PMF.uniformOfFintype_apply]

theorem integral_uniform (f : Bool → ℝ) :
    (∫ x, f x ∂uniform) = (f false + f true) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real, uniform_singleton, ENNReal.toReal_inv, smul_eq_mul]
  ring

noncomputable def flipKernel : Kernel Bool Bool :=
  Kernel.deterministic Bool.not (measurable_of_finite _)

instance : IsMarkovKernel flipKernel := by
  unfold flipKernel
  infer_instance

noncomputable def pairFlipKernel : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.deterministic (fun p => (!p.1, !p.2)) (measurable_of_finite _)

theorem flip_invariant : flipKernel.Invariant uniform := by
  change Measure.bind uniform flipKernel = uniform
  ext s hs
  rw [Measure.bind_apply hs flipKernel.aemeasurable, lintegral_fintype, Fintype.sum_bool]
  simp only [flipKernel, Kernel.deterministic_apply, uniform_singleton]
  have h := @lintegral_indicator_one Bool _ uniform s hs
  rw [lintegral_fintype, Fintype.sum_bool] at h
  rw [← h]
  simp [Measure.dirac_apply' _ hs, uniform_singleton, mul_comm, add_comm]

theorem single_gap : OMA.S_mo_430055.PosRightGap uniform flipKernel := by
  refine ⟨-1, by norm_num, ?_⟩
  intro f _ hmean
  rw [integral_uniform] at hmean
  simp only [flipKernel, Kernel.deterministic_apply, integral_dirac, integral_uniform,
    Bool.not_false, Bool.not_true]
  have h : f true = -f false := by linarith
  rw [h]
  ring_nf
  rfl

theorem integral_uniform_prod (f : Bool × Bool → ℝ) :
    (∫ x, f x ∂(uniform.prod uniform)) =
      ((f (false, false) + f (false, true)) / 2 +
        (f (true, false) + f (true, true)) / 2) / 2 := by
  rw [integral_prod f Integrable.of_finite, integral_uniform]
  simp only [integral_uniform]

-- The two flips preserve agreement of the coordinates.
def sign (x : Bool × Bool) : ℝ := if x.1 = x.2 then 1 else -1

theorem sign_memLp : MemLp sign 2 (uniform.prod uniform) := by
  have h : MemLp sign ∞ (uniform.prod uniform) := by
    apply memLp_top_of_bound (measurable_of_finite sign).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun x => by
      simp only [sign]
      split <;> simp)
  exact h.mono_exponent le_top

theorem sign_flipPair (p : Bool × Bool) :
    (∫ y, sign y ∂(pairFlipKernel p)) = sign p := by
  rw [pairFlipKernel, Kernel.deterministic_apply, integral_dirac]
  obtain ⟨x, y⟩ := p
  cases x <;> cases y <;> norm_num [sign]

theorem no_pair_gap : ¬ OMA.S_mo_430055.PosRightGap (uniform.prod uniform) pairFlipKernel := by
  rintro ⟨c, hc, hgap⟩
  have hmean : ∫ x, sign x ∂(uniform.prod uniform) = 0 := by
    rw [integral_uniform_prod]
    norm_num [sign]
  have h := hgap sign sign_memLp hmean
  simp only [sign_flipPair, ← pow_two] at h
  rw [integral_uniform_prod] at h
  norm_num [sign] at h
  linarith

end OMA.MO430055

open OMA.MO430055 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430055.main) := by
  intro h
  apply no_pair_gap
  refine h Bool uniform flipKernel pairFlipKernel flip_invariant ?_ single_gap
  intro x y
  simp [flipKernel, pairFlipKernel, Kernel.deterministic_apply, Measure.dirac_prod_dirac]

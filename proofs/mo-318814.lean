import OMAStatements.S_mo_318814

/-!
Disproof. On a one-point probability space let `X t = 1` if `t = 1` and `0` otherwise, and
`Y = 0`. Every time integral of `X ^ k` and `Y ^ k` agrees (they differ at the single time `1`),
so all conditional moments agree, but `X 1 ≠ Y 1`. The filtration is the constant one, which is
right-continuous and contains every set.
-/

namespace OMA.P318814

open OMA.S_mo_318814 MeasureTheory
open scoped NNReal

universe u

abbrev Ω : Type u := PUnit.{u + 1}

noncomputable def X : ℝ≥0 → Ω.{u} → ℝ := fun t _ => if t = 1 then 1 else 0

noncomputable def Y : ℝ≥0 → Ω.{u} → ℝ := fun _ _ => 0

noncomputable def F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω.{u}) :=
  Filtration.const ℝ≥0 _ le_rfl

instance : F.{u}.IsRightContinuous := ⟨fun i => (Filtration.rightCont F).le i⟩

theorem ae_ne_one : ∀ᵐ t : ℝ ∂volume, Real.toNNReal t ≠ 1 := by
  have : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [this] with t ht h
  apply ht
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [NNReal.coe_one] at this
  rw [Real.coe_toNNReal'] at this
  rcases le_total t 0 with h0 | h0
  · rw [max_eq_right h0] at this; norm_num at this
  · rw [max_eq_left h0] at this; exact this

theorem integrand_ae (k : ℕ) (ω : Ω.{u}) :
    (fun t : ℝ => (X (Real.toNNReal t) ω) ^ k) =ᵐ[volume] fun t => (Y (Real.toNNReal t) ω) ^ k := by
  filter_upwards [ae_ne_one] with t ht
  simp [X, Y, ht]

theorem power_eq (s T : ℝ≥0) (k : ℕ) :
    powerIntegral X.{u} s T k = powerIntegral Y.{u} s T k := by
  funext ω
  exact integral_congr_ae (ae_restrict_of_ae (integrand_ae k ω))

theorem momentsY : momentsExist (Measure.dirac PUnit.unit) Y.{u} := by
  intro s T _ k
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, Integrable.of_finite⟩
  exact (continuous_const (y := (0 : ℝ) ^ k)).integrableOn_Icc

theorem momentsX : momentsExist (Measure.dirac PUnit.unit) X.{u} := by
  intro s T _ k
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, Integrable.of_finite⟩
  have hY : IntegrableOn (fun t : ℝ => (Y (Real.toNNReal t) ω) ^ k) (Set.Icc (s : ℝ) T) volume :=
    (continuous_const (y := (0 : ℝ) ^ k)).integrableOn_Icc
  exact hY.congr_fun_ae (Filter.EventuallyEq.symm (ae_restrict_of_ae (integrand_ae k ω)))

end OMA.P318814

open OMA.S_mo_318814 OMA.P318814 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814.main) := by
  intro h
  have := h Ω (Measure.dirac PUnit.unit) F F X Y le_rfl inferInstance
    (fun t N _ => MeasurableSpace.measurableSet_top)
    (fun t => Subsingleton.measurable)
    (fun t => Subsingleton.measurable)
    momentsX momentsY (fun s T _ k => by rw [power_eq]) 1
  rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at this
  simp [X, Y] at this

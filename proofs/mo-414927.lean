import OMAStatements.S_mo_414927

open Set Filter OMA.S_mo_414927
open MeasureTheory
open scoped InnerProductSpace

private theorem dualBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F) (C : ℝ)
    (hC : 0 ≤ C) (hSurj : Function.Surjective T) (hPrimal : ∀ u, ‖u‖ ≤ C * ‖T u‖)
    (v : F →L[ℝ] ℝ) (g : E →L[ℝ] ℝ) (hAdjoint : ∀ u, v (T u) = g u) :
    ‖v‖ ≤ C * ‖g‖ := by
  refine v.opNorm_le_bound (mul_nonneg hC (norm_nonneg g)) ?_
  intro x
  obtain ⟨u, rfl⟩ := hSurj x
  rw [hAdjoint]
  calc
    ‖g u‖ ≤ ‖g‖ * ‖u‖ := g.le_opNorm u
    _ ≤ ‖g‖ * (C * ‖T u‖) := mul_le_mul_of_nonneg_left (hPrimal u) (norm_nonneg g)
    _ = C * ‖g‖ * ‖T u‖ := by ring

private theorem counterexample (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] :
    (∀ (u du : ℝ → H), DirichletCurve u du → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u t‖ ≤ ∫ s in (0 : ℝ)..1, ‖du s‖) ∧
    (∃ (v g : ℝ → H), Continuous v ∧ Continuous g ∧ AdjointPair v g ∧
      ∃ t ∈ Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..1, ‖g s‖) < ‖v t‖) := by
  constructor
  · intro u du hu t ht
    have hIntegral : (∫ s in (0 : ℝ)..t, du s) = u t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u) (f' := du) ?_ (hu.continuous_derivative.intervalIntegrable _ _),
        hu.zero_left, sub_zero]
      intro x hx
      rw [uIcc_of_le ht.1] at hx
      exact hu.derivative x ⟨hx.1, hx.2.trans ht.2⟩
    rw [← hIntegral]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun s => norm_nonneg (du s))
        (hu.continuous_derivative.norm.intervalIntegrable _ _))
  · obtain ⟨z, hz⟩ := exists_ne (0 : H)
    refine ⟨fun _ => z, fun _ => 0, continuous_const, continuous_const, ?_, ?_⟩
    · intro u du hu
      have hDiff (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
          HasDerivAt (fun s => ⟪z, u s⟫_ℝ) ⟪z, du t⟫_ℝ t := by
        rw [uIcc_of_le zero_le_one] at ht
        exact (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t (hu.derivative t ht)
      have hCont : Continuous (fun t => ⟪z, du t⟫_ℝ) :=
        continuous_const.inner hu.continuous_derivative
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff (hCont.intervalIntegrable _ _),
        hu.zero_left, hu.zero_right]
      simp
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa using norm_pos_iff.mpr hz

theorem OMA.solution : type_of% @OMA.S_mo_414927.main := by
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ T C hC hSurj hPrimal v g hAdjoint
    exact dualBound T C hC hSurj hPrimal v g hAdjoint
  · intro H _ _ _ _
    exact counterexample H

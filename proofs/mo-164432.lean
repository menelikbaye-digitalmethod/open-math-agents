import OMAStatements.S_mo_164432
import Mathlib

open MeasureTheory Topology OMA.S_mo_164432

theorem OMA.solution : type_of% @OMA.S_mo_164432.main := by
  intro m G _ _ _ _ _ _ _ _ μ _ _ hC hcont
  have hdiff : ∀ g : G, Differentiable ℝ (fun x : (EuclideanSpace ℝ (Fin m)) => g • x) := fun g =>
    (hC g).differentiable one_ne_zero
  -- invertibility
  have hunit : ∀ g : G, ∃ u : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))ˣ, (u : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) = D (m := m) g := by
    intro g
    have h1 : (fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • x) (g • (0:(EuclideanSpace ℝ (Fin m))))).comp (D (m := m) g) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
      have hh : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • (g • x))
          ((fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • x) (g • (0:(EuclideanSpace ℝ (Fin m))))).comp (D (m := m) g)) 0 :=
        HasFDerivAt.comp (g := fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • x) (f := fun x : (EuclideanSpace ℝ (Fin m)) => g • x) (0:(EuclideanSpace ℝ (Fin m)))
          (hdiff g⁻¹ _).hasFDerivAt (hdiff g 0).hasFDerivAt
      have h2 : (fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • (g • x)) = id := by funext x; simp
      rw [h2] at hh
      exact hh.unique (hasFDerivAt_id 0)
    have h2 : (D (m := m) g).comp (fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • x) (g • (0:(EuclideanSpace ℝ (Fin m))))) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
      have hh : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin m)) => g • (g⁻¹ • x))
          ((D (m := m) g).comp (fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • x) (g • (0:(EuclideanSpace ℝ (Fin m)))))) (g • (0:(EuclideanSpace ℝ (Fin m)))) := by
        have hg : HasFDerivAt (fun x : (EuclideanSpace ℝ (Fin m)) => g • x) (D (m := m) g) (g⁻¹ • (g • (0:(EuclideanSpace ℝ (Fin m))))) := by
          rw [inv_smul_smul]; exact (hdiff g 0).hasFDerivAt
        exact HasFDerivAt.comp (g := fun x : (EuclideanSpace ℝ (Fin m)) => g • x) (f := fun x : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • x) (g • (0:(EuclideanSpace ℝ (Fin m)))) hg (hdiff g⁻¹ _).hasFDerivAt
      have h3 : (fun x : (EuclideanSpace ℝ (Fin m)) => g • (g⁻¹ • x)) = id := by funext x; simp
      rw [h3] at hh
      exact hh.unique (hasFDerivAt_id _)
    exact ⟨⟨D (m := m) g, _, h2, h1⟩, rfl⟩
  have hDc : Continuous (fun g : G => D (m := m) g) := by
    have : Continuous (fun g : G => ((g, (0:(EuclideanSpace ℝ (Fin m)))) : G × (EuclideanSpace ℝ (Fin m)))) := by fun_prop
    exact hcont.comp this
  have hinv : Continuous (fun g : G => (D (m := m) g).inverse) := by
    rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨u, hu⟩ := hunit g
    have h1 : ContinuousAt Ring.inverse (D (m := m) g) := by
      rw [← hu]; exact NormedRing.inverse_continuousAt u
    have h2 := ContinuousAt.comp (g := Ring.inverse) (f := fun g : G => D (m := m) g) (x := g) h1 hDc.continuousAt
    have e : (fun g : G => (D (m := m) g).inverse) = Ring.inverse ∘ (fun g : G => D (m := m) g) := by
      funext g; simp [ContinuousLinearMap.ringInverse_eq_inverse]
    rw [e]; exact h2
  have hid : ∀ g : G, (D (m := m) g).inverse.comp (D (m := m) g) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    intro g
    obtain ⟨u, hu⟩ := hunit g
    rw [← hu, ← ContinuousLinearMap.ringInverse_eq_inverse, Ring.inverse_unit]
    exact u.inv_mul
  -- bounds
  obtain ⟨C1, hC1⟩ : ∃ C, ∀ g : G, ‖(D (m := m) g).inverse‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := G)).exists_bound_of_continuousOn hinv.continuousOn
    exact ⟨C, fun g => hC g trivial⟩
  have hK : IsCompact ((Set.univ : Set G) ×ˢ Metric.closedBall (0:(EuclideanSpace ℝ (Fin m))) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hF'c : ∀ x : (EuclideanSpace ℝ (Fin m)), Continuous (fun g : G => (D (m := m) g).inverse.comp (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) x)) := by
    intro x
    have : Continuous (fun g : G => fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) x) :=
      hcont.comp (by fun_prop : Continuous (fun g : G => ((g, x) : G × (EuclideanSpace ℝ (Fin m)))))
    exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m)) (F := EuclideanSpace ℝ (Fin m)) (G := EuclideanSpace ℝ (Fin m))).continuous.comp (hinv.prodMk this)
  have hFc : ∀ x : (EuclideanSpace ℝ (Fin m)), Continuous (fun g : G => (D (m := m) g).inverse (g • x)) := by
    intro x
    · have : Continuous (fun g : G => g • x) := by fun_prop
      exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m)) (F := EuclideanSpace ℝ (Fin m))).continuous.comp (hinv.prodMk this)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ)
    (F := fun x g => (D (m := m) g).inverse (g • x))
    (F' := fun x g => (D (m := m) g).inverse.comp (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) x))
    (x₀ := (0:(EuclideanSpace ℝ (Fin m)))) (s := Metric.closedBall 0 1) (bound := fun _ => C1 * C2)
    (Metric.closedBall_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun x => (hFc x).aestronglyMeasurable)
    ((hFc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'c 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g x hx => by
      calc _ ≤ ‖(D (m := m) g).inverse‖ * ‖fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C1 * C2 := by
          apply mul_le_mul (hC1 g) (hC2 (g, x) ⟨trivial, hx⟩) (norm_nonneg _)
          exact (norm_nonneg _).trans (hC1 g))
    (integrable_const _)
    (Filter.Eventually.of_forall fun g x _ => by
      exact ((D (m := m) g).inverse.hasFDerivAt.comp x ((hdiff g x).hasFDerivAt)))
  have e : ∫ g, (D (m := m) g).inverse.comp (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) 0) ∂μ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    have : (fun g : G => (D (m := m) g).inverse.comp (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) 0)) = fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
      funext g; exact hid g
    rw [this]; simp
  rw [e] at key
  exact key


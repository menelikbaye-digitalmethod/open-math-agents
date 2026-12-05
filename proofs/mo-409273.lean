import OMAStatements.S_mo_409273
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_409273
open scoped ENNReal Topology
theorem OMA.solution : type_of% @OMA.S_mo_409273.main := by
  intro M Ω _ _ _ _ _ _ μ _ K _ _ _ L _ F X hX h0 hK Q _ hQ f hf h
  let T : Ω → ℕ → M := fun w i => X i w
  have hT : Measurable T := measurable_pi_lambda _ (fun i => (hX i).mono (F.le i) le_rfl)
  letI : IsProbabilityMeasure (μ.bind L) :=
    isProbabilityMeasure_bind L.aemeasurable (Filter.Eventually.of_forall fun x => inferInstance)
  have law : (μ.bind L).map T = Q := by
    apply hQ _ (Measure.isProbabilityMeasure_map hT.aemeasurable)
    intro A hA n
    have hm (k : ℕ) : MeasurableSet[F k] (past X A (k+1)) := by
      rw [show past X A (k+1) = ⋂ i, ⋂ (_ : i < k+1), X i ⁻¹' A i by ext w; simp [past]]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
        ((hX i).mono (F.mono (by omega : i ≤ k)) le_rfl) (hA i)
    have hind (x : M) (k : ℕ) (g : M → ℝ≥0∞) (hg : Measurable g) :
        (∫⁻ w in past X A k, g (X k w) ∂L x) = backward K A k g x := by
      induction k generalizing g with
      | zero =>
        have he : past X A 0 = univ := by ext; simp [past]
        rw [he, Measure.restrict_univ]
        calc
          _ = ∫⁻ _w, g x ∂L x := lintegral_congr_ae ((h0 x).mono fun w hw => by rw [hw])
          _ = _ := by simp [backward]
      | succ k ih =>
        have hs := ((hX k).mono (F.le k) le_rfl) (hA k)
        have he : past X A (k+1) = X k ⁻¹' A k ∩ past X A k := by
          ext w
          simp only [past, mem_setOf_eq, mem_inter_iff, mem_preimage]
          constructor
          · intro hh; exact ⟨hh k (by omega), fun i hi => hh i (by omega)⟩
          · rintro ⟨hk, hh⟩ i hi
            rcases Nat.lt_or_eq_of_le (by omega : i ≤ k) with hlt | rfl
            · exact hh i hlt
            · exact hk
        rw [hK x k _ (hm k) g hg, backward, ← ih _ ((Measurable.lintegral_kernel hg).indicator (hA k))]
        simp_rw [← Set.indicator_comp_right (X k)]
        rw [lintegral_indicator hs, Measure.restrict_restrict hs, he]
        rfl
    have hc : MeasurableSet (past (fun i (p : ℕ → M) => p i) A n) := by
      rw [show past (fun i (p : ℕ → M) => p i) A n = ⋂ i, ⋂ (_ : i < n), (Function.eval i) ⁻¹' A i by
        ext p; simp [past]]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => measurable_pi_apply i (hA i)
    rw [Measure.map_apply hT hc, Measure.bind_apply (hT hc) L.aemeasurable]
    apply lintegral_congr
    intro x
    have he : T ⁻¹' past (fun i (p : ℕ → M) => p i) A n = past X A n := by
      ext w
      simp [T, past]
    rw [he]
    simpa only [setLIntegral_one] using hind x n (fun _ => 1) measurable_const
  rw [← law] at h
  exact ae_of_ae_map hT.aemeasurable h

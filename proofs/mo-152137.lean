import OMAStatements.S_mo_152137
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_152137.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ P _ d X Y hX hY hM
    have hmeas : MeasurableSet {p : Ω × (Fin d → ℝ) | X p.1 p.2 = Y p.1 p.2} :=
      measurableSet_eq_fun hX.1 hY.1
    have ht : ∀ t, ∀ᵐ ω ∂P, X ω t = Y ω t := by
      intro t
      have hm : MeasurableSet {ω | X ω t = Y ω t} :=
        measurableSet_eq_fun (hX.1.comp (measurable_id.prodMk measurable_const))
          (hY.1.comp (measurable_id.prodMk measurable_const))
      rw [ae_iff]
      have := prob_compl_eq_zero_iff hm |>.mpr (hM t)
      simpa [Set.compl_setOf] using this
    have h2 : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume : Measure (Fin d → ℝ)), X ω t = Y ω t := by
      rw [Measure.ae_ae_comm hmeas]
      exact Filter.Eventually.of_forall ht
    apply le_antisymm prob_le_one
    set T := {ω | ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → OMA.S_mo_152137.pairing X ω φ = OMA.S_mo_152137.pairing Y ω φ}
    have hT : P Tᶜ = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp h2)
      intro ω hω
      try simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hω ⊢
      intro hω'
      apply hω
      intro φ _ _
      have hω := hω'
      unfold OMA.S_mo_152137.pairing
      apply integral_congr_ae
      filter_upwards [hω] with t ht
      rw [ht]
    calc (1 : ENNReal) = P Set.univ := measure_univ.symm
      _ = P (T ∪ Tᶜ) := by rw [Set.union_compl_self]
      _ ≤ P T + P Tᶜ := measure_union_le _ _
      _ = P T := by rw [hT, add_zero]
  · intro h
    have := h Unit (Measure.dirac ()) 1 (fun _ _ => 0)
      (fun _ t => Set.indicator {t | t = 0} (fun _ => (1:ℝ)) t) ?_ ?_ ?_
    · have h0 := this 0
      have : {ω : Unit | (0:ℝ) = Set.indicator {t : Fin 1 → ℝ | t = 0} (fun _ => (1:ℝ)) 0} = ∅ := by
        ext ω; simp
      simp only [this, measure_empty] at h0
      exact zero_ne_one h0
    · exact ⟨measurable_const, fun _ => locallyIntegrable_const 0⟩
    · have hz : ∀ᵐ t ∂(volume : Measure (Fin 1 → ℝ)),
          Set.indicator {t | t = 0} (fun _ => (1:ℝ)) t = 0 := by
        rw [ae_iff]
        refine measure_mono_null ?_ (measure_singleton (0 : Fin 1 → ℝ))
        intro t ht
        by_contra hne
        exact ht (by simp [Set.indicator, hne])
      refine ⟨?_, fun _ => ?_⟩
      · exact (measurable_const.indicator (measurableSet_singleton 0)).comp measurable_snd
      · exact (locallyIntegrable_const 0).congr (by filter_upwards [hz] with t ht; exact ht.symm)
    · have hz : ∀ᵐ t ∂(volume : Measure (Fin 1 → ℝ)),
          Set.indicator {t | t = 0} (fun _ => (1:ℝ)) t = 0 := by
        rw [ae_iff]
        refine measure_mono_null ?_ (measure_singleton (0 : Fin 1 → ℝ))
        intro t ht
        by_contra hne
        exact ht (by simp [Set.indicator, hne])
      unfold OMA.S_mo_152137.GenEq
      convert measure_univ (μ := Measure.dirac ())
      ext ω
      try simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro φ _ _
      unfold OMA.S_mo_152137.pairing
      apply integral_congr_ae
      filter_upwards [hz] with t ht
      try simp only at ht ⊢
      rw [ht]; try simp
  · intro Ω _ P _ d X Y hX hY hcX hcY hG t
    apply le_antisymm prob_le_one
    rw [← hG]
    apply measure_mono
    intro ω hω
    try simp only [Set.mem_setOf_eq] at hω ⊢
    have hae : ∀ᵐ s ∂(volume : Measure (Fin d → ℝ)), (X ω - Y ω) s = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hX.2 ω).sub (hY.2 ω))
      intro g hg hs
      have e := hω g hg hs
      unfold OMA.S_mo_152137.pairing at e
      have i1 : Integrable (fun s => X ω s * g s) :=
        (hX.2 ω).integrable_smul_right_of_hasCompactSupport hg.continuous hs |>.congr
          (Filter.Eventually.of_forall fun s => by simp [mul_comm])
      have i2 : Integrable (fun s => Y ω s * g s) :=
        (hY.2 ω).integrable_smul_right_of_hasCompactSupport hg.continuous hs |>.congr
          (Filter.Eventually.of_forall fun s => by simp [mul_comm])
      have : (fun s => g s • (X ω - Y ω) s) = fun s => X ω s * g s - Y ω s * g s := by
        ext s; simp only [Pi.sub_apply, smul_eq_mul]; ring
      rw [this, integral_sub i1 i2, e, sub_self]
    have heq : X ω = Y ω :=
      (Continuous.ae_eq_iff_eq volume (hcX ω) (hcY ω)).mp
        (by filter_upwards [hae] with s hs; simpa [sub_eq_zero] using hs)
    rw [heq]

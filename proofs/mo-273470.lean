import OMAStatements.S_mo_273470

open Metric OMA.S_mo_273470

theorem OMA.solution : type_of% @OMA.S_mo_273470.main := by
  intro E _ _ _ p hp0 hp1
  set r : ℝ := ‖p‖ with hr_def
  have hr0 : 0 < r := norm_pos_iff.2 hp0
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hrball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnr]; exact hp1
  have schwarz : ∀ ψ : ℂ → E, IsHolDisc ψ → ψ 0 = 0 → ∀ z : ℂ, ‖z‖ < 1 → ‖ψ z‖ ≤ ‖z‖ := by
    intro ψ hψ h0 z hz
    refine Complex.norm_le_norm_of_mapsTo_ball hψ.1 ?_ h0 hz
    intro w hw
    rw [mem_closedBall_zero_iff]
    exact (hψ.2 w hw).le
  have key : ∀ (φ : ℂ → E) (s : ℝ), IsComplexGeodesic p φ s ↔
      (s = r ∧ ∃ ψ : ℂ → E, DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) ∧ ψ (r : ℂ) = (r : ℂ)⁻¹ • p ∧
        ∀ z ∈ ball (0 : ℂ) 1, φ z = z • ψ z) := by
    intro φ s
    constructor
    · rintro ⟨hD, hs0, hs1, h0, hps, hmin⟩
      have hle : s ≤ r := by
        have hL : IsHolDisc (fun z : ℂ => z • ((r : ℂ)⁻¹ • p)) := by
          refine ⟨differentiableOn_id.smul_const _, fun z hz => ?_⟩
          rw [norm_smul, norm_smul, norm_inv, hnr, inv_mul_cancel₀ hr0.ne', mul_one]
          exact mem_ball_zero_iff.1 hz
        have := hmin (fun z : ℂ => z • ((r : ℂ)⁻¹ • p)) (r : ℂ) hL (by rw [hnr]; exact hp1)
          (by simp) (by simp only [smul_smul, mul_inv_cancel₀ hrC, one_smul])
        rwa [hnr] at this
      have hge : r ≤ s := by
        have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
        have := schwarz φ hD h0 s (by rw [hsn]; exact hs1)
        rw [hps, hsn] at this
        exact this
      have hsr : s = r := le_antisymm hle hge
      rw [hsr] at hps
      refine ⟨hsr, dslope φ 0, ?_, ?_, ?_, ?_⟩
      · exact (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2 hD.1
      · intro z hz
        have hmaps : Set.MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := by
          intro w hw
          rw [h0, mem_closedBall_zero_iff]
          exact (hD.2 w hw).le
        simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hD.1 hmaps hz
      · rw [dslope_of_ne _ hrC, slope_def_module, h0, hps, sub_zero, sub_zero]
      · intro z _
        have := sub_smul_dslope φ 0 z
        rw [sub_zero, h0, sub_zero] at this
        exact this.symm
    · rintro ⟨hsr, ψ, hψd, hψb, hψr, hφz⟩
      subst hsr
      have hD : IsHolDisc φ := by
        refine ⟨?_, fun z hz => ?_⟩
        · exact (differentiableOn_id.smul hψd).congr (fun z hz => by simpa using hφz z hz)
        · rw [hφz z hz, norm_smul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hψb z hz))
            (mem_ball_zero_iff.1 hz)
      refine ⟨hD, hr0.le, hp1, ?_, ?_, ?_⟩
      · rw [hφz 0 (mem_ball_self one_pos), zero_smul]
      · rw [hφz _ hrball, hψr, smul_smul, mul_inv_cancel₀ hrC, one_smul]
      · intro ψ' t hψ' ht h0' hpt
        have := schwarz ψ' hψ' h0' t ht
        rwa [hpt] at this
  refine ⟨key, fun hne => ?_⟩
  set u : E := (r : ℂ)⁻¹ • p with hu
  have hnu : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, hnr, inv_mul_cancel₀ hr0.ne']
  have hex : ∃ v : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖u + ζ • v‖ ≤ 1) ∧ v ≠ 0 := by
    unfold IsComplexExtreme at hne
    push Not at hne
    exact hne hnu.le
  obtain ⟨v, hv, hv0⟩ := hex
  refine ⟨fun z => z • u, fun z => z • (u + ((z - r) / 2) • v), ?_, ?_, ?_⟩
  · rw [key]
    exact ⟨rfl, fun _ => u, differentiableOn_const _, fun z _ => hnu.le, rfl, fun z _ => rfl⟩
  · rw [key]
    refine ⟨rfl, fun z => u + ((z - r) / 2) • v, ?_, ?_, ?_, fun z _ => rfl⟩
    · exact (differentiableOn_const _).add
        (((differentiableOn_id.sub_const _).div_const _).smul_const _)
    · intro z hz
      apply hv
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [norm_div, h2]
      have h3 : ‖z - (r : ℂ)‖ ≤ ‖z‖ + ‖(r : ℂ)‖ := norm_sub_le _ _
      have h4 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      rw [hnr] at h3
      rw [div_le_one (by norm_num)]
      linarith
    · simp
  · refine ⟨-1 / 2, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      norm_num
    · intro h
      simp only at h
      have h1 := smul_right_injective E (show (-1 / 2 : ℂ) ≠ 0 by norm_num) h
      have h2 : ((-1 / 2 - (r : ℂ)) / 2) • v = 0 := by
        have h5 : u + ((-1 / 2 - (r : ℂ)) / 2) • v = u + 0 := by
          rw [add_zero]; exact h1.symm
        exact add_left_cancel h5
      rcases smul_eq_zero.1 h2 with h3 | h3
      · have h6 : (-1 / 2 - (r : ℂ)) = 0 := by
          rcases div_eq_zero_iff.1 h3 with h7 | h7
          · exact h7
          · norm_num at h7
        have h8 := congrArg Complex.re h6
        simp at h8
        linarith
      · exact hv0 h3

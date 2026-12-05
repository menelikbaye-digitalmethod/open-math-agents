import OMAStatements.S_mo_158441

open MeasureTheory Set
open scoped CompactlySupported

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158441.main) := by
  classical
  intro h
  let H : AddSubgroup ℤ := ⊥
  let Q := ℤ ⧸ H
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : DiscreteTopology Q := QuotientAddGroup.discreteTopology (isOpen_discrete (H : Set ℤ))
  letI : Infinite Q := (QuotientAddGroup.quotientBot : Q ≃+ ℤ).toEquiv.infinite_iff.mpr inferInstance
  let τ : Measure Q := Measure.addHaar
  have hi : OMA.S_mo_158441.QuotientInvariant ℤ Q τ := by
    refine ⟨inferInstanceAs (Measure.addHaar (G := Q)).Regular, ?_, ?_⟩
    · change Measure.IsOpenPosMeasure (Measure.addHaar : Measure Q)
      infer_instance
    · constructor
      intro n s hs
      change τ ((fun x : Q => (n : Q) + x) ⁻¹' s) = τ s
      exact measure_preimage_add _ _ _
  obtain ⟨σ, hσ, χ, _, _, hχ⟩ :=
    h ℤ Measure.addHaar H (isClosed_discrete _) ⟨τ, hi⟩
  letI : σ.Regular := hσ.1
  letI : Measure.IsOpenPosMeasure σ := hσ.2.1
  let π : ℤ → Q := fun z => (z : Q)
  have hfin : (π '' tsupport (χ : ℤ → ℝ)).Finite := (isCompact_iff_finite.mp χ.hasCompactSupport').image π
  obtain ⟨q, hq⟩ := hfin.exists_notMem
  let s : Set Q := {q}
  let f : C_c(Q, ℝ) :=
    ⟨⟨s.indicator (fun _ => (1 : ℝ)), continuous_of_discreteTopology⟩,
      HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := q))
        (by intro x hx; by_contra hn; apply hx; change s.indicator (fun _ => (1 : ℝ)) x = 0; exact Set.indicator_of_notMem (show x ∉ s from hn) _)⟩
  have hz (z : ℤ) : χ z * f (π z) = 0 := by
    by_cases hc : χ z = 0
    · simp [hc]
    · have hn : π z ≠ q := fun eq => hq ⟨z, subset_tsupport _ hc, eq⟩
      simp [f, s, Set.indicator_of_notMem, hn]
  have eq := hχ f
  change (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂σ) = ∫ z, χ z * f (π z) ∂Measure.addHaar at eq
  simp_rw [hz] at eq
  rw [integral_indicator_const 1 (measurableSet_singleton q)] at eq
  have hp := (isOpen_discrete s).measure_pos σ (Set.singleton_nonempty q)
  have hf := (isCompact_singleton (x := q)).measure_lt_top (μ := σ)
  have : 0 < σ.real s := ENNReal.toReal_pos hp.ne' hf.ne
  exact this.ne' (by simpa using eq)

import OMAStatements.S_mo_242434
open OMA.S_mo_242434 MeasureTheory Finset

theorem OMA.solution : type_of% @OMA.S_mo_242434.main := by
  classical
  intro Ω _ μ A k l d X Y hA hpos _ _ hi hspan i
  let a (j : Fin k) : Ω → ℝ := A.indicator fun _ => if j = i then 1 else 0
  have ha : Supported μ A a := by
    exact ⟨fun j => measurable_const.indicator hA,
      Filter.Eventually.of_forall (by simp [a])⟩
  obtain ⟨b, hb, hab⟩ := hspan a ha
  refine ⟨b, hb, ?_, ?_⟩
  · filter_upwards [hab] with x he hx
    simpa [combination, a, hx, ite_smul] using he hx
  · by_contra hn
    push Not at hn
    have hz : ∀ᵐ x ∂μ, ∀ j, x ∈ A → b j x = 0 := by
      apply ae_all_iff.mpr
      intro j
      rw [ae_iff]
      convert le_antisymm (hn j) bot_le using 2
      ext x
      simp
    have hzero : ∀ᵐ x ∂μ, x ∈ A → combination a X x = 0 := by
      filter_upwards [hab, hz] with x he hz hx
      rw [he hx]
      simp [combination, fun j => hz j hx]
    have : ∀ᵐ x ∂μ, x ∉ A := by
      filter_upwards [hi a ha hzero] with x hz hx
      simpa [a, hx] using hz i
    exact hpos.ne' (by simpa [ae_iff] using this)

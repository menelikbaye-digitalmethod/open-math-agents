import OMAStatements.S_mo_103733

open scoped ENNReal Topology
open Set Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_103733.main := by
  constructor
  · intro G _ _ _ K hK U hU
    obtain ⟨O, hOU, hO, h1⟩ := mem_nhds_iff.mp hU
    let V : Set G := {x | ∀ a ∈ K, a * x * a⁻¹ ∈ O}
    have hop : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      let f : G × G → G := fun q => q.1 * q.2 * q.1⁻¹
      have hf : Continuous f := by fun_prop
      have hbox : (K : Set G) ×ˢ {x} ⊆ f ⁻¹' O := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        obtain rfl := mem_singleton_iff.mp hb
        exact hx a ha
      obtain ⟨A, B, _, hB, hKA, hxB, hAB⟩ :=
        generalized_tube_lemma hK isCompact_singleton (hO.preimage hf) hbox
      apply Filter.mem_of_superset (hB.mem_nhds (hxB (mem_singleton x)))
      intro b hb a ha
      exact hAB (show (a, b) ∈ A ×ˢ B from ⟨hKA ha, hb⟩)
    have forward {g : G} (hg : g ∈ K) {x : G} (hx : x ∈ V) :
        g * x * g⁻¹ ∈ V := by
      intro a ha
      simpa only [mul_inv_rev, mul_assoc] using hx (a * g) (K.mul_mem ha hg)
    refine ⟨V, hop, fun a _ => by simpa using h1,
      fun x hx => hOU (by simpa using hx 1 K.one_mem), ?_⟩
    intro g hg
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact forward hg hx
    · intro x hx
      refine ⟨g⁻¹ * x * (g⁻¹)⁻¹, forward (K.inv_mem hg) hx, ?_⟩
      simp [mul_assoc]
  · intro G _ _ _ _ _ _ μ _ _ g ε V hV hpos hfinite hε hlarge
    have hpre : (fun x : G => g⁻¹ * x * g) ⁻¹' V =
        (fun x : G => g * x * g⁻¹) '' V := by
      ext x
      constructor
      · intro hx
        exact ⟨g⁻¹ * x * g, hx, by simp [mul_assoc]⟩
      · rintro ⟨w, hw, rfl⟩
        change g⁻¹ * (g * w * g⁻¹) * g ∈ V
        simpa [mul_assoc] using hw
    have hm : μ ((fun x : G => g * x * g⁻¹) '' V) =
        (Measure.modularCharacterFun g : ℝ≥0∞) * μ V := by
      rw [← hpre]
      change μ ((fun x : G => g⁻¹ * x) ⁻¹' ((fun x : G => x * g) ⁻¹' V)) = _
      rw [measure_preimage_mul μ, ← Measure.map_apply (measurable_mul_const g) hV,
        Measure.map_right_mul_eq_modularCharacterFun_smul μ g, Measure.smul_apply]
      rfl
    have hbound := measure_mono (inter_subset_right (s := V)
      (t := (fun x : G => g * x * g⁻¹) '' V)) (μ := μ)
    rw [hm] at hbound
    exact (not_lt_of_ge (hbound.trans (ENNReal.mul_lt_mul_left hpos hfinite hε).le)) hlarge

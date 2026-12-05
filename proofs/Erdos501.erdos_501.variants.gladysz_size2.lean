import FormalConjectures.ErdosProblems.«501»

/-! Shorter proof of `Erdos501.erdos_501.variants.gladysz_size2` via Tonelli's theorem. Original formalization: @Genbox. This shortening uses invariance under insertion of a null singleton. -/

open Set MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @Erdos501.erdos_501.variants.gladysz_size2 := by
  classical
  intro A hcl hvol
  suffices ∃ x y : ℝ, x ≠ y ∧ x ∉ A y ∧ y ∉ A x by
    obtain ⟨x, y, hne, hxy, hyx⟩ := this
    refine ⟨{x, y}, (ncard_pair hne).ge, fun a ha b hb hab => ?_⟩
    aesop
  by_contra hbad
  let D x : Set ℝ := insert x (A x)
  have hDc x : IsClosed (D x) := isClosed_singleton.union (hcl x)
  have hor {x y} (hy : y ∉ D x) : x ∈ D y := by
    by_contra hx
    exact hbad ⟨x, y, fun h => hy (Or.inl h.symm), fun h => hx (Or.inr h), fun h => hy (Or.inr h)⟩
  let I (i : ℚ × ℚ) : Set ℝ := Ioo i.1 i.2
  let L (i : ℚ × ℚ) : Set ℝ := closure {x | I i ⊆ (D x)ᶜ}
  let B : Set (ℝ × ℝ) := ⋃ i : ℚ × ℚ, L i ×ˢ I i
  have hB : MeasurableSet B :=
    .iUnion fun _ => isClosed_closure.measurableSet.prod measurableSet_Ioo
  have hH y : (fun x => (x, y)) ⁻¹' B ⊆ D y := fun x hx => by
    obtain ⟨i, hx', hy'⟩ := mem_iUnion.mp hx
    exact closure_minimal (s := {z | I i ⊆ (D z)ᶜ}) (fun z hz => hor (hz hy')) (hDc y) hx'
  have hV x : (D x)ᶜ ⊆ Prod.mk x ⁻¹' B := fun y hy => by
    obtain ⟨t, ht, hya, hsub⟩ := Real.isTopologicalBasis_Ioo_rat.isOpen_iff.1 (hDc x).isOpen_compl y hy
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at ht
    obtain ⟨a, b, -, rfl⟩ := ht
    exact mem_iUnion.mpr ⟨(a, b), subset_closure hsub, hya⟩
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 3)
  have hμ : μ univ = 3 := by norm_num [μ, Measure.restrict_apply, Real.volume_Icc]
  have hDs x : μ (D x) ≤ 1 := (Measure.restrict_le_self (D x)).trans <|
    ((measure_congr (insert_ae_eq_self x (A x))).le.trans (hvol x).le)

  have hDl x : (2 : ℝ≥0∞) ≤ μ (D x)ᶜ :=
    (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 <| calc
      (1 : ℝ≥0∞) + 2 = μ univ := by rw [hμ]; norm_num
      _ = μ (D x) + μ (D x)ᶜ := (measure_add_measure_compl (hDc x).measurableSet).symm
      _ ≤ 1 + μ (D x)ᶜ := by gcongr; exact hDs x
  have hlo : (6 : ℝ≥0∞) ≤ μ.prod μ B := by
    rw [Measure.prod_apply hB]
    exact (show (6 : ℝ≥0∞) = ∫⁻ _, 2 ∂μ by norm_num [lintegral_const, hμ]) ▸
      lintegral_mono fun x => (hDl x).trans (measure_mono (hV x))
  have hhi : μ.prod μ B ≤ 3 := by
    rw [Measure.prod_apply_symm hB]
    exact (lintegral_mono fun y => (measure_mono (hH y)).trans (hDs y)).trans_eq
      (by simp [lintegral_const, hμ])
  have := hlo.trans hhi; norm_num at this

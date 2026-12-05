import OMAStatements.S_mo_342771
import Mathlib
open OMA.S_mo_342771 Set MeasureTheory Filter
open scoped ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342771.main) := by
  intro h
  let D : Set CircleT := Set.range (fun p : ℕ × ℕ => (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : CircleT))
  have hd : volume D = 0 := by
    let e := AddCircle.equivIoc (1:ℝ) 0
    have hc := (countable_range _ : D.Countable).image e
    have hm := (AddCircle.measurePreserving_equivIoc (1:ℝ) (a := 0)).measure_preimage (s := e '' D) hc.measurableSet.nullMeasurableSet
    have hpre : e ⁻¹' (e '' D) = D := e.injective.preimage_image D
    change volume (e ⁻¹' (e '' D)) = _ at hm
    rw [hpre] at hm
    rw [hm, MeasurableEmbedding.subtype_coe measurableSet_Ioc |>.comap_apply]
    exact (hc.image Subtype.val).measure_zero _
  obtain ⟨U,hDU,hU,hsmall⟩ := D.exists_isOpen_lt_of_lt (μ := volume) (1/2) (by rw [hd]; norm_num)
  let X : Set (CircleT × ℝ) := (univ ×ˢ Ioo 0 1) ∪ (U ×ˢ Ioo 0 2)
  have hx : IsOpen X := (isOpen_univ.prod isOpen_Ioo).union (hU.prod isOpen_Ioo)
  have hf (k : ℕ) (j : Fin k) : fiberVol X (((j.val : ℝ) / (k : ℝ) : ℝ) : CircleT) = 2 := by
    let t : CircleT := (((j.val : ℝ) / (k : ℝ) : ℝ) : CircleT)
    have ht : t ∈ U := hDU ⟨(j.val,k),rfl⟩
    have he : Prod.mk t ⁻¹' X = Ioo 0 2 := by
      ext y
      change ((t ∈ univ ∧ y ∈ Ioo 0 1) ∨ (t ∈ U ∧ y ∈ Ioo 0 2)) ↔ y ∈ Ioo 0 2
      simp only [ht, mem_univ, true_and, mem_Ioo]; constructor
      · rintro (⟨a,b⟩|a)
        · exact ⟨a,by linarith⟩
        · exact a
      · exact Or.inr
    change volume (Prod.mk t ⁻¹' X) = 2
    rw [he, Real.volume_Ioo]; norm_num
  have hs (k : ℕ) : sampled X k = k * 2 := by simp [sampled, hf, nsmul_eq_mul]
  have heq := (h X hx (fun t => ⟨1/2, Or.inl ⟨mem_univ _,by constructor <;> norm_num⟩⟩)
    (fun k _ => by rw [hs]; finiteness) 2 (by norm_num) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [hs, mul_comm]
      simp [ENNReal.mul_div_cancel_right, Nat.ne_of_gt hk])).2
  have hub := measure_union_le (μ := (volume : Measure (CircleT × ℝ))) (univ ×ˢ Ioo (0:ℝ) 1) (U ×ˢ Ioo 0 2)
  change volume X ≤ _ at hub
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, AddCircle.measure_univ, Real.volume_Ioo, Real.volume_Ioo] at hub
  norm_num at hub
  have hb : volume U * 2 < (1/2) * 2 := by simpa only [mul_comm] using ENNReal.mul_lt_mul_right (a := 2) (by norm_num) (by norm_num) hsmall
  have h' := hub.trans_lt (ENNReal.add_lt_add_left (by norm_num : (1:ℝ≥0∞) ≠ ⊤) hb)
  rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at h'
  norm_num at h'

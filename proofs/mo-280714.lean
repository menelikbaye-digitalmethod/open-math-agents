import OMAStatements.S_mo_280714

namespace ZetaAux

open MeasureTheory OMA.S_mo_280714

lemma lt_sorted_zero {m : ℕ} (x : Fin (m + 1) → ℝ) (t : ℝ) :
    t < sorted x 0 ↔ ∀ i, t < x i := by
  constructor
  · intro h i
    have hm := Tuple.monotone_sort x
    have := hm (Fin.zero_le ((Tuple.sort x).symm i))
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    exact lt_of_lt_of_le h this
  · intro h
    exact h _

lemma sorted_last_le {m : ℕ} (x : Fin (m + 1) → ℝ) (t : ℝ) :
    sorted x (Fin.last m) ≤ t ↔ ∀ i, x i ≤ t := by
  constructor
  · intro h i
    have hm := Tuple.monotone_sort x
    have := hm (Fin.le_last ((Tuple.sort x).symm i))
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    exact this.trans h
  · intro h
    exact h _

lemma median_le (y : Fin 3 → ℝ) (t : ℝ) :
    sorted y 1 ≤ t ↔ (y 0 ≤ t ∧ y 1 ≤ t) ∨ (y 0 ≤ t ∧ t < y 1 ∧ y 2 ≤ t) ∨
      (t < y 0 ∧ y 1 ≤ t ∧ y 2 ≤ t) := by
  have hm := Tuple.monotone_sort y
  set σ := Tuple.sort y with hσ
  have two : (∃ a b : Fin 3, a ≠ b ∧ y a ≤ t ∧ y b ≤ t) ↔ ((y 0 ≤ t ∧ y 1 ≤ t) ∨
      (y 0 ≤ t ∧ t < y 1 ∧ y 2 ≤ t) ∨ (t < y 0 ∧ y 1 ≤ t ∧ y 2 ≤ t)) := by
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rcases le_or_gt (y 0) t with h0 | h0 <;> rcases le_or_gt (y 1) t with h1 | h1 <;>
        rcases le_or_gt (y 2) t with h2 | h2 <;>
        fin_cases a <;> fin_cases b <;> simp_all <;> linarith
    · rintro (⟨h0, h1⟩ | ⟨h0, -, h2⟩ | ⟨-, h1, h2⟩)
      · exact ⟨0, 1, by decide, h0, h1⟩
      · exact ⟨0, 2, by decide, h0, h2⟩
      · exact ⟨1, 2, by decide, h1, h2⟩
  rw [← two]
  constructor
  · intro h
    refine ⟨σ 0, σ 1, fun e => absurd (σ.injective e) (by decide), ?_, h⟩
    have := hm (show (0 : Fin 3) ≤ 1 by decide)
    exact this.trans h
  · rintro ⟨a, b, hab, ha, hb⟩
    have key : ∀ c : Fin 3, 1 ≤ σ.symm c → y c ≤ t → sorted y 1 ≤ t := by
      intro c hc hct
      have := hm hc
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      exact this.trans hct
    have hne : σ.symm a ≠ σ.symm b := fun e => hab (σ.symm.injective e)
    by_cases ha1 : 1 ≤ σ.symm a
    · exact key a ha1 ha
    · apply key b _ hb
      revert ha1 hne
      generalize σ.symm a = p
      generalize σ.symm b = q
      intro hne ha1
      fin_cases p <;> fin_cases q <;> simp_all <;> decide

lemma vol_Iic : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Icc]; norm_num

lemma vol_Ioi : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioi (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have : Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
  rw [this, Real.volume_Ioc]; norm_num

lemma vol_univ : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; simp

end ZetaAux

open MeasureTheory OMA.S_mo_280714 ZetaAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280714.main) := by
  intro h
  obtain ⟨f, hf, hint, hA⟩ := h 2 3 (by norm_num) (by norm_num)
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  set μ : Measure ℝ := ν.withDensity f with hμ
  have hμuniv : μ Set.univ = 1 := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hint
  haveI : IsFiniteMeasure μ := ⟨by rw [hμuniv]; exact ENNReal.one_lt_top⟩
  have hsum : μ (Set.Iic (1 / 2)) + μ (Set.Ioi (1 / 2)) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith) measurableSet_Ioi,
      Set.Iic_union_Ioi, hμuniv]
  have e1 := hA {z | (1 / 2 : ℝ) < z 0} (measurableSet_lt measurable_const (measurable_pi_apply 0))
  have e2 := hA {z | z 1 ≤ (1 / 2 : ℝ)} (measurableSet_le (measurable_pi_apply 1) measurable_const)
  have s1 : {x : Fin 2 → ℝ | sorted x ∈ {z : Fin 2 → ℝ | (1 / 2 : ℝ) < z 0}} =
      Set.univ.pi (fun _ => Set.Ioi (1 / 2)) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioi]; exact lt_sorted_zero x _
  have s1' : {y : Fin 3 → ℝ | smallest 2 (by norm_num) y ∈ {z : Fin 2 → ℝ | (1 / 2 : ℝ) < z 0}} =
      Set.univ.pi (fun _ => Set.Ioi (1 / 2)) := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioi]; exact lt_sorted_zero y _
  have s2 : {x : Fin 2 → ℝ | sorted x ∈ {z : Fin 2 → ℝ | z 1 ≤ (1 / 2 : ℝ)}} =
      Set.univ.pi (fun _ => Set.Iic (1 / 2)) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Iic]; exact sorted_last_le x _
  set P : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Iic (1 / 2), Set.Iic (1 / 2), Set.univ] with hP
  set Q : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Iic (1 / 2), Set.Ioi (1 / 2), Set.Iic (1 / 2)]
    with hQ
  set R : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Ioi (1 / 2), Set.Iic (1 / 2), Set.Iic (1 / 2)]
    with hR
  have s2' : {y : Fin 3 → ℝ | smallest 2 (by norm_num) y ∈ {z : Fin 2 → ℝ | z 1 ≤ (1 / 2 : ℝ)}} =
      P ∪ Q ∪ R := by
    ext y
    have hc : (Fin.castLE (by norm_num : 2 ≤ 3) (1 : Fin 2)) = (1 : Fin 3) := rfl
    show sorted y (Fin.castLE _ 1) ≤ 1 / 2 ↔ _
    rw [hc, median_le]
    simp only [Set.mem_union, hP, hQ, hR, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
    simp
    tauto
  have hPm : MeasurableSet P := MeasurableSet.univ_pi fun i => by
    fin_cases i <;> simp [measurableSet_Iic, measurableSet_Ioi]
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun i => by
    fin_cases i <;> simp [measurableSet_Iic, measurableSet_Ioi]
  have hRm : MeasurableSet R := MeasurableSet.univ_pi fun i => by
    fin_cases i <;> simp [measurableSet_Iic, measurableSet_Ioi]
  have dPQ : Disjoint P Q := Set.disjoint_left.mpr fun y h1 h2 => by
    have a := h1 1 (Set.mem_univ _); have b := h2 1 (Set.mem_univ _)
    simp at a b; linarith
  have dPR : Disjoint P R := Set.disjoint_left.mpr fun y h1 h2 => by
    have a := h1 0 (Set.mem_univ _); have b := h2 0 (Set.mem_univ _)
    simp at a b; linarith
  have dQR : Disjoint Q R := Set.disjoint_left.mpr fun y h1 h2 => by
    have a := h1 0 (Set.mem_univ _); have b := h2 0 (Set.mem_univ _)
    simp at a b; linarith
  rw [s1, s1', Measure.pi_pi, Measure.pi_pi] at e1
  rw [s2, s2', Measure.pi_pi, measure_union (Set.disjoint_union_left.mpr ⟨dPR, dQR⟩) hRm,
    measure_union dPQ hQm, hP, hQ, hR, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi] at e2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e1 e2
  rw [vol_Ioi] at e1
  rw [vol_Iic, vol_Ioi, vol_univ] at e2
  have hfin1 : μ (Set.Iic (1 / 2)) ≠ ⊤ := measure_ne_top _ _
  have hfin2 : μ (Set.Ioi (1 / 2)) ≠ ⊤ := measure_ne_top _ _
  have t1 := congrArg ENNReal.toReal e1
  have t2 := congrArg ENNReal.toReal e2
  have t3 := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfin1 hfin2] at t3
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 2),
    ENNReal.toReal_one] at t1 t2 t3
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness)] at t2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 2),
    ENNReal.toReal_one] at t2
  have ha := ENNReal.toReal_nonneg (a := μ (Set.Iic (1 / 2)))
  have hb' : (μ (Set.Ioi (1 / 2))).toReal = 1 - (μ (Set.Iic (1 / 2))).toReal := by linarith
  rw [hb'] at t1
  have h11 : (μ (Set.Iic (1 / 2))).toReal = 11 / 16 := by nlinarith
  rw [h11] at t2
  norm_num at t2

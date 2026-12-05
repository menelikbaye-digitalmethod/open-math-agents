import OMAStatements.S_mo_378284

open MeasureTheory Set Function OMA.S_mo_378284
open scoped ENNReal

namespace OMA

private abbrev Atoms (E : Type*) [MeasurableSpace E] :=
  range (measurableAtom : E → Set E)

private theorem atoms_disjoint {E : Type*} [MeasurableSpace E] :
    Pairwise (Disjoint on ((↑) : Atoms E → Set E)) := by
  intro a b hab
  rcases a with ⟨_, x, rfl⟩
  rcases b with ⟨_, y, rfl⟩
  exact disjoint_measurableAtom_of_notMem fun h =>
    hab (Subtype.ext (measurableAtom_eq_of_mem h))

private theorem atom_nonempty {E : Type*} [MeasurableSpace E] (a : Atoms E) :
    (a : Set E).Nonempty := by
  rcases a with ⟨_, x, rfl⟩
  exact ⟨x, mem_measurableAtom_self x⟩

private theorem atoms_of_approximation {E : Type*} [MeasurableSpace E]
    {T : ℕ → Measure E → Measure E} (hT : finiteApproximations T) :
    (∀ x : E, MeasurableSet (measurableAtom x)) ∧ (Atoms E).Countable := by
  let m : ℕ → Measure E := fun n => T n ⊤
  have (n : ℕ) : IsFiniteMeasure (m n) :=
    ⟨(hT.2.1 n ⊤).trans_lt (ENNReal.natCast_lt_top n)⟩
  obtain ⟨ν, hfin, hcont, _⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (Measure.sum m)
  have := hfin
  have hfaith {s : Set E} (hs : MeasurableSet s) (hne : s.Nonempty) : 0 < ν s := by
    apply pos_iff_ne_zero.mpr
    intro hh
    have hz := hcont hh
    rw [Measure.sum_apply _ hs] at hz
    have hm (n : ℕ) : m n s = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.le_tsum n).trans_eq hz)
    have htop : (⊤ : Measure E) s = ⊤ := OuterMeasure.top_apply hne
    have he := hT.2.2 ⊤ s hs
    change (⊤ : Measure E) s = ⨆ n, m n s at he
    rw [htop] at he
    simp [hm] at he
  have hAtom (x : E) : MeasurableSet (measurableAtom x) := by
    let S := toMeasurable ν {x}
    have hS : MeasurableSet S := measurableSet_toMeasurable _ _
    have hx : x ∈ S := subset_toMeasurable ν {x} (mem_singleton x)
    have he : measurableAtom x = S := by
      refine (measurableAtom_subset hS hx).antisymm ?_
      intro y hy
      simp only [measurableAtom, mem_iInter]
      intro s hxs hs
      have hz : ν (S ∩ sᶜ) = 0 := by
        rw [Measure.measure_toMeasurable_inter hs.compl (measure_ne_top ν _)]
        simp [hxs]
      by_contra hys
      exact (hfaith (hS.inter hs.compl) ⟨y, hy, hys⟩).ne' hz
    rw [he]
    exact hS
  refine ⟨hAtom, ?_⟩
  have ha (a : Atoms E) : MeasurableSet (a : Set E) := by
    rcases a with ⟨_, x, rfl⟩
    exact hAtom x
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) ha atoms_disjoint
  have he : {a : Atoms E | 0 < ν (a : Set E)} = univ := by
    ext a
    exact iff_true_intro (hfaith (ha a) (atom_nonempty a))
  rw [he] at hc
  exact countable_univ_iff.mp hc

private theorem approximations_of_atoms {E : Type*} [MeasurableSpace E]
    (hm : ∀ x : E, MeasurableSet (measurableAtom x)) (hc : (Atoms E).Countable) :
    ∃ T : ℕ → Measure E → Measure E, finiteApproximations T ∧
      ∀ (n : ℕ) (μ : Measure E), μ univ ≤ (n : ℝ≥0∞) → T n μ = μ := by
  classical
  let : Countable (Atoms E) := hc.to_subtype
  let : MeasurableSpace (Atoms E) := ⊤
  let : MeasurableSingletonClass (Atoms E) := ⟨fun _ => trivial⟩
  let p (a : Atoms E) : E := (atom_nonempty a).some
  have hp (a : Atoms E) : p a ∈ (a : Set E) := (atom_nonempty a).some_mem
  have hpa (a : Atoms E) : measurableAtom (p a) = (a : Set E) := by
    obtain ⟨x, hx⟩ := a.2
    have h : p a ∈ measurableAtom x := by simpa only [hx] using hp a
    exact (measurableAtom_eq_of_mem h).trans hx
  have ha (a : Atoms E) : MeasurableSet (a : Set E) := hpa a ▸ hm (p a)
  obtain ⟨w, hw, hws⟩ := ENNReal.exists_pos_sum_of_countable'
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) (Atoms E)
  let cap (n : ℕ) (μ : Measure E) (a : Atoms E) := min (μ a) (n * w a)
  let R (n : ℕ) (μ : Measure E) := Measure.sum (fun a => cap n μ a • Measure.dirac (p a))
  have hR (n : ℕ) (μ : Measure E) (s : Set E) (hs : MeasurableSet s) :
      R n μ s = ∑' a, cap n μ a * Measure.dirac (p a) s := by
    simp [R, Measure.sum_apply, hs]
  let T (n : ℕ) (μ : Measure E) := if μ univ ≤ (n : ℝ≥0∞) then μ else R n μ
  have hmeas (n : ℕ) : Measurable (R n) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [hR n _ s hs]
    exact Measurable.tsum fun a => ((Measure.measurable_coe (ha a)).min
      measurable_const).mul_const _
  have hbound (n : ℕ) (μ : Measure E) : R n μ univ ≤ n := by
    rw [hR n μ univ MeasurableSet.univ]
    simp only [measure_univ, mul_one]
    calc
      _ ≤ ∑' a, (n : ℝ≥0∞) * w a := ENNReal.tsum_le_tsum fun a => min_le_right _ _
      _ = n * ∑' a, w a := ENNReal.tsum_mul_left
      _ ≤ n := by simpa using mul_le_mul_of_nonneg_left hws.le (show 0 ≤ (n : ℝ≥0∞) from bot_le)
  refine ⟨T, ⟨fun n => Measurable.ite
    (measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_id (hmeas n), ?_, ?_⟩, fun n μ h => if_pos h⟩
  · intro n μ
    unfold T
    split_ifs with h
    · exact h
    · exact hbound n μ
  intro μ s hs
  have hdecomp : μ s = ∑' a : Atoms E, μ a * Measure.dirac (p a) s := by
    have he : s = ⋃ a : Atoms E, (a : Set E) ∩ s := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hx => ⟨⟨measurableAtom x, mem_range_self x⟩, mem_measurableAtom_self x, hx⟩,
        fun ⟨_, _, hx⟩ => hx⟩
    conv_lhs => rw [he]
    rw [measure_iUnion (fun a b hab =>
      (atoms_disjoint hab).mono inter_subset_left inter_subset_left) (fun a => (ha a).inter hs)]
    congr 1
    funext a
    rw [Measure.dirac_apply' _ hs]
    by_cases h : p a ∈ s
    · have hh : (a : Set E) ⊆ s := hpa a ▸ measurableAtom_subset hs h
      simp [inter_eq_left.mpr hh, h]
    · have hh : (a : Set E) ⊆ sᶜ := hpa a ▸ measurableAtom_subset hs.compl h
      have hz : (a : Set E) ∩ s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hh hx.1 hx.2
      simp [h, hz]
  have hre (n : ℕ) : R n μ s ≤ μ s := by
    rw [hR n μ s hs, hdecomp]
    exact ENNReal.tsum_le_tsum fun a => by gcongr; exact min_le_left _ _
  have hlim (a : Atoms E) : (⨆ n : ℕ, cap n μ a * Measure.dirac (p a) s) =
      μ a * Measure.dirac (p a) s := by
    rw [← ENNReal.iSup_mul]
    change (⨆ n : ℕ, μ a ⊓ (n * w a)) * _ = _
    rw [← inf_iSup_eq, ← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul (hw a).ne', inf_top_eq]
  have hcon : (⨆ n : ℕ, R n μ s) = μ s := by
    rw [hdecomp]
    simp_rw [hR _ μ s hs, ← lintegral_count, ← hlim]
    apply (lintegral_iSup (fun _ => measurable_of_countable _) ?_).symm
    intro n k hnk a
    dsimp [cap]
    gcongr
  apply le_antisymm
  · rw [← hcon]
    apply iSup_mono
    intro n
    unfold T
    split_ifs <;> simp_all
  · apply iSup_le
    intro n
    unfold T
    split_ifs <;> simp_all

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_378284.main := by
  intro E _
  dsimp
  have hretract (h : (∀ x : E, MeasurableSet (measurableAtom x)) ∧ (Atoms E).Countable) :=
    approximations_of_atoms h.1 h.2
  refine ⟨⟨?_, ?_⟩, hretract⟩
  · rintro ⟨T, hT⟩
    exact atoms_of_approximation hT
  · intro h
    obtain ⟨T, hT, _⟩ := hretract h
    exact ⟨T, hT⟩

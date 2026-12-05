import OMAStatements.S_mo_463366

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ProbabilityTheory
open OMA.S_mo_463366

private theorem indepExcept {ι Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : ι → Ω → E) (k : ι)
    (hc : ∀ i, i ≠ k → ∃ c, τ i = fun _ => c) : iIndepFun τ μ := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S U _
  by_cases bad : ∃ i ∈ S, i ≠ k ∧ τ i ⁻¹' U i = ∅
  · obtain ⟨i,hi,_,he⟩ := bad
    have hempty : (⋂ j ∈ S, τ j ⁻¹' U j) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hm := mem_iInter₂.mp hx i hi
        simpa [he] using hm
    rw [hempty, measure_empty, Finset.prod_eq_zero hi (by rw [he, measure_empty])]
  have full (i : ι) (hi : i ∈ S) (h : i ≠ k) : τ i ⁻¹' U i = univ := by
    obtain ⟨c,eq⟩ := hc i h
    by_cases mem : c ∈ U i
    · ext; simp [eq,mem]
    · exact (bad ⟨i,hi,h,by ext; simp [eq,mem]⟩).elim
  by_cases hk : k ∈ S
  · rw [Finset.prod_eq_single_of_mem k hk (fun i hi h => by rw [full i hi h, measure_univ])]
    congr 1
    ext x
    simp only [mem_iInter]
    exact ⟨fun h => h k hk, fun h i hi => by
      by_cases eq : i = k
      · simpa [eq] using h
      · rw [full i hi eq]; trivial⟩
  · rw [Finset.prod_eq_one (fun i hi => by rw [full i hi (by rintro rfl; contradiction),measure_univ])]
    convert! (measure_univ : μ univ = 1) using 1
    congr 1
    ext x
    simp only [mem_iInter, mem_univ, iff_true]
    intro i hi
    rw [full i hi (by rintro rfl; contradiction)]
    trivial

private def level (n : ℕ+) (w : Bool) : ℕ :=
  n.val + if 1 < n.val ∧ ¬ (n.val = 2 ∧ w = true) then 1 else 0

private theorem fullInfo {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (f : Bool → E) (h : Function.Injective f) :
    MeasurableSpace.comap f inferInstance = ⊤ :=
  (show MeasurableEmbedding f from ⟨h, Measurable.of_discrete,
    fun {s} _ => ((s.toFinite).image f).measurableSet⟩).comap_eq

theorem OMA.solution : type_of% @OMA.S_mo_463366.main := by
  classical
  intro hall
  let μ := (PMF.uniformOfFintype Bool).toMeasure
  let X (t : ℝ≥0) (w : Bool) := t + if w then 1 else 0
  let τ (n : ℕ+) (w : Bool) : ℝ≥0 := level n w
  have inj (t : ℝ≥0) : Function.Injective (X t) := by
    intro a b e
    have v := add_left_cancel (a := t) e
    cases a <;> cases b <;> first | rfl | norm_num at v
  have px (t : ℝ≥0) : past X t = ⊤ := by
    apply top_unique
    rw [← fullInfo (X t) (inj t)]
    exact
      (le_iSup (fun s : {s : ℝ≥0 // s ≤ t} => MeasurableSpace.comap (X s.val) (inferInstance : MeasurableSpace ℝ≥0)) ⟨t,le_rfl⟩)
  have mx : markov μ X := by
    refine ⟨fun _ => Measurable.of_discrete, ?_⟩
    intro s t _ B _
    rw [px, fullInfo (X s) (inj s)]
  have indep : iIndepFun τ μ := indepExcept μ τ 2 (by
    intro n hn
    have hval : n.val ≠ 2 := fun e => hn (Subtype.ext e)
    exact ⟨τ n false, funext (fun w => by simp [τ,level,hval])⟩)
  have mono : ∀ᵐ w ∂μ, Monotone (fun n => τ n w) := by
    apply Eventually.of_forall
    intro w i j hij
    change (i.val : ℕ) ≤ j.val at hij
    change (level i w : ℝ≥0) ≤ (level j w : ℝ≥0)
    apply Nat.cast_le.mpr
    by_cases e : i = j
    · subst j; rfl
    have lt : i.val < j.val := lt_of_le_of_ne hij (fun h => e (Subtype.ext h))
    unfold level
    split_ifs <;> omega
  have stop (n : ℕ+) (t : ℝ≥0) : MeasurableSet[past X t] {w | τ n w ≤ t} := by
    rw [px]; trivial
  let Y (n : ℕ+) (w : Bool) := X (τ n w) w
  have my : markov μ Y := hall Bool ℝ≥0 μ X τ mx indep mono stop
  have y1 : Function.Injective (Y 1) := by
    intro a b eq
    cases a <;> cases b <;> first | rfl | norm_num [Y,X,τ,level] at eq
  have hist : past Y 2 = ⊤ := by
    apply top_unique
    rw [← fullInfo (Y 1) y1]
    exact
      (le_iSup (fun s : {s : ℕ+ // s ≤ 2} => MeasurableSpace.comap (Y s.val) (inferInstance : MeasurableSpace ℝ≥0))
        ⟨1,by decide⟩)
  have now : MeasurableSpace.comap (Y 2) inferInstance = ⊥ := by
    have hc : Y 2 = fun _ => 3 := by funext w; cases w <;> norm_num [Y,X,τ,level]
    rw [hc, MeasurableSpace.comap_const]
  let g := ({5} : Set ℝ≥0).indicator (fun _ => (1 : ℝ)) ∘ Y 3
  have he := my.2 2 3 (by decide) {5} (measurableSet_singleton _)
  change μ[g | past Y 2] =ᵐ[μ] μ[g | MeasurableSpace.comap (Y 2) _] at he
  have eg : μ[g | ⊤] = g := condExp_of_stronglyMeasurable (μ := μ) (m := Bool.instMeasurableSpace)
    (le_refl _) (Measurable.of_discrete (f := g)).stronglyMeasurable Integrable.of_finite
  rw [hist, now, condExp_bot, eg] at he
  have mass (w : Bool) : μ {w} ≠ 0 := by
    simp [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
  have H := ae_iff_of_countable.mp he
  have eq := (H false (mass false)).trans (H true (mass true)).symm
  norm_num [g,Y,X,τ,level,Function.comp_def,Set.indicator_apply] at eq

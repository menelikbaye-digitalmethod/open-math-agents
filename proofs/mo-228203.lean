import OMAStatements.S_mo_228203

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Function
open scoped ProbabilityTheory ENNReal
open OMA.S_mo_228203

namespace OMA.X_mo_228203

local instance : TopologicalSpace (ZMod 2) := ⊥
local instance : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance : MeasurableSpace (ZMod 2) := ⊤
local instance : BorelSpace (ZMod 2) := ⟨borel_eq_top_of_discrete.symm⟩
local instance : IsTopologicalAddGroup (ZMod 2) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

abbrev Bit := ZMod 2
abbrev Index := Draw 1 ⊕ Unit
abbrev Sample := Index → Bit
abbrev sampleMS : MeasurableSpace Sample := inferInstance

noncomputable def fair : Measure Bit := uniformOn univ
local instance : IsProbabilityMeasure fair := instIsProbabilityMeasure_uniformOn_univ

noncomputable def law : Measure Sample := Measure.infinitePi (fun _ => fair)
local instance : IsProbabilityMeasure law := by unfold law; infer_instance

noncomputable def digit (x : Bit) : Value :=
  ⟨x.val, Nat.cast_nonneg _, by exact_mod_cast (show x.val ≤ 1 from Nat.le_of_lt_succ (ZMod.val_lt x))⟩

theorem digit_injective : Injective digit := by
  intro x y h
  have he : (x.val : ℝ) = (y.val : ℝ) := congrArg Subtype.val h
  apply ZMod.val_injective 2
  exact_mod_cast he

theorem measurable_digit : Measurable digit := Measurable.of_discrete

abbrev base (i : Fin 2) : Index := .inl (.inl i)

def originalLabel : Position 1 → Index
  | .inl i => base i
  | .inr _ => .inr ()

def trialLabel (t : Trial 1) (j : Position 1) : Index := .inl (sampleLabel t j)

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide

def mask (t : Trial 1) : Index := .inl (.inr ⟨t, some ⟨other t.1, other_ne t.1⟩⟩)

theorem mask_injective : Injective mask := by
  intro t v h
  unfold mask at h
  exact congrArg Sigma.fst ((Sum.inr.inj (Sum.inl.inj h)))

theorem sampleLabel_injective (t : Trial 1) : Injective (sampleLabel t) := by
  rintro (j | ⟨⟩) (l | ⟨⟩) h
  · by_cases hj : j = t.1 <;> by_cases hl : l = t.1 <;> simp [sampleLabel, hj, hl] at h ⊢ <;>
      aesop
  · by_cases hj : j = t.1 <;> simp [sampleLabel, hj] at h
  · by_cases hl : l = t.1 <;> simp [sampleLabel, hl] at h
  · rfl

theorem originalLabel_injective : Injective originalLabel := by
  rintro (i | ⟨⟩) (j | ⟨⟩) h <;> simp_all [originalLabel]

noncomputable def read (l : Index) (ω : Sample) : Value := digit (ω l)

theorem measurable_read (l : Index) : Measurable (read l) :=
  measurable_digit.comp (measurable_pi_apply l)

theorem read_independent : iIndepFun read law :=
  iIndepFun_infinitePi (fun _ => measurable_digit)

theorem read_law (l : Index) : law.map (read l) = fair.map digit := by
  change law.map (digit ∘ fun ω : Sample => ω l) = _
  rw [← Measure.map_map measurable_digit (measurable_pi_apply l), law, Measure.infinitePi_map_eval]

theorem tuple_law (j : Position 1 → Index) (hj : Injective j) :
    law.map (fun ω p => read (j p) ω) = Measure.infinitePi (fun _ : Position 1 => fair.map digit) := by
  have hselect : Measurable (fun ω : Sample => fun p => ω (j p)) :=
    measurable_pi_lambda _ fun p => measurable_pi_apply (j p)
  have hd : Measurable (fun ω : Position 1 → Bit => fun p => digit (ω p)) :=
    measurable_pi_lambda _ fun p => measurable_digit.comp (measurable_pi_apply p)
  rw [show (fun ω p => read (j p) ω) =
      (fun ω : Position 1 → Bit => fun p => digit (ω p)) ∘ (fun ω : Sample => fun p => ω (j p)) by rfl,
    ← Measure.map_map hd hselect, law, Measure.map_infinitePi_infinitePi_of_inj hj,
    Measure.infinitePi_map_pi _ fun _ => measurable_digit]

noncomputable def parity (x : Position 1 → Value) : Value :=
  if x (.inl 0) = x (.inl 1) then digit 0 else digit 1

theorem measurable_parity : Measurable parity := by
  unfold parity
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))
    measurable_const measurable_const

theorem parity_digit (a b : Bit) :
    (if digit a = digit b then digit 0 else digit 1) = digit (a + b) := by
  have hb : ∀ a b : Bit, (if a = b then 0 else 1) = a + b := by decide
  by_cases h : a = b
  all_goals simpa [h, digit_injective.eq_iff] using congrArg digit (hb a b)

/-- Add the retained bit to each replacement a bit. This is a continuous
involution on the whole product of fair bits. -/
def shearFun (ω : Sample) (l : Index) : Bit :=
  match l with
  | .inl (.inr ⟨t, some _⟩) => ω l + ω (base t.1)
  | _ => ω l

def shear : Sample ≃+ Sample where
  toFun := shearFun
  invFun := shearFun
  left_inv ω := by
    funext l
    rcases l with ((i | ⟨t, _ | j⟩) | ⟨⟩) <;> simp [shearFun]
    rw [add_assoc, show ∀ x : Bit, x + x = 0 by decide, add_zero]
  right_inv ω := by
    funext l
    rcases l with ((i | ⟨t, _ | j⟩) | ⟨⟩) <;> simp [shearFun]
    rw [add_assoc, show ∀ x : Bit, x + x = 0 by decide, add_zero]
  map_add' ω w := by
    funext l
    rcases l with ((i | ⟨t, _ | j⟩) | ⟨⟩) <;> simp [shearFun]
    abel

theorem continuous_shear : Continuous shear := by
  apply continuous_pi
  rintro ((i | ⟨t, _ | j⟩) | ⟨⟩)
  all_goals first | exact continuous_apply _ | exact (continuous_apply _).add (continuous_apply _)

theorem measurable_shear : Measurable shear := continuous_shear.measurable

local instance : IsAddLeftInvariant fair where
  map_add_left_eq_self g := by
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs, fair, uniformOn_univ, uniformOn_univ]
    rw [← Measure.map_apply Measurable.of_discrete hs, map_add_left_eq_self]

local instance : IsAddLeftInvariant law where
  map_add_left_eq_self g := by
    change (Measure.infinitePi (fun _ => fair)).map (fun x i => g i + x i) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete), law]
    congrm Measure.infinitePi (fun i => ?_)
    exact map_add_left_eq_self fair (g i)

theorem shear_preserves : law.map shear = law := by
  haveI : IsAddHaarMeasure law :=
    isAddHaarMeasure_of_isCompact_nonempty_interior law univ isCompact_univ (by simp)
      (by simp) (by simp)
  haveI : IsAddHaarMeasure (law.map shear) :=
    isAddHaarMeasure_map_of_isFiniteMeasure law shear.toAddMonoidHom continuous_shear shear.surjective
  haveI : IsProbabilityMeasure (law.map shear) := isProbabilityMeasure_map measurable_shear.aemeasurable
  exact isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem sheared_independent : iIndepFun (fun l ω => read l (shear ω)) law := by
  have hread : Measurable (fun ω l => read l ω) := measurable_pi_lambda _ measurable_read
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fun l => (measurable_read l).comp
    measurable_shear)).mpr ?_
  change law.map ((fun ω l => read l ω) ∘ shear) = _
  rw [← Measure.map_map hread measurable_shear, shear_preserves,
    (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_read).mp read_independent]
  congrm Measure.infinitePi fun l => ?_
  rw [← Measure.map_map (measurable_read l) measurable_shear, shear_preserves]

noncomputable abbrev X (j : Draw 1) : Sample → Value := read (.inl j)
noncomputable abbrev extra : Sample → Value := read (.inr ())
noncomputable abbrev A (ω : Sample) (i : Fin 2) : Value := X (.inl i) ω
noncomputable abbrev Y (ω : Sample) (t : Trial 1) : Value := parity (sampleInput X t ω)
noncomputable abbrev Z : Sample → Value := parity ∘ originalInput X extra

theorem Y_eq (ω : Sample) (t : Trial 1) : Y ω t = read (mask t) (shear ω) := by
  rcases t with ⟨i, n⟩
  fin_cases i
  · change (if digit (ω (base 0)) = digit (ω (mask (0, n))) then digit 0 else digit 1) =
      digit (ω (mask (0, n)) + ω (base 0))
    rw [parity_digit, add_comm]
  · change (if digit (ω (mask (1, n))) = digit (ω (base 1)) then digit 0 else digit 1) =
      digit (ω (mask (1, n)) + ω (base 1))
    exact parity_digit _ _

theorem Z_eq (ω : Sample) : Z ω = digit (ω (base 0) + ω (base 1)) := parity_digit _ _

theorem measurable_A : Measurable A :=
  measurable_pi_lambda _ fun i => measurable_read (base i)

theorem measurable_Y : Measurable Y := by
  apply measurable_pi_lambda
  intro t
  simp_rw [Y_eq]
  exact (measurable_read (mask t)).comp measurable_shear

theorem flip_preserves (v : Sample) : law.map (v + ·) = law :=
  map_add_left_eq_self law v

theorem measurable_flip (v : Sample) : Measurable (v + ·) := measurable_const.add measurable_id

theorem generated_independent : Indep (MeasurableSpace.comap A inferInstance)
    (MeasurableSpace.comap Y inferInstance) law := by
  let m (l : Index) : MeasurableSpace Sample := MeasurableSpace.comap (fun ω => read l (shear ω)) inferInstance
  have hm (l : Index) : m l ≤ sampleMS := ((measurable_read l).comp measurable_shear).comap_le
  have hfamily : iIndep m law := (iIndepFun_iff_iIndep _ _ _).mp sheared_independent
  have hdisj : Disjoint (range base) (range mask) := by
    refine disjoint_left.mpr ?_
    rintro l ⟨i, rfl⟩ ⟨t, ht⟩
    simp [mask, base] at ht
  have hA : MeasurableSpace.comap A inferInstance = ⨆ i, m (base i) :=
    MeasurableSpace.comap_process_pi (fun i ω => read (base i) (shear ω))
  have hY : MeasurableSpace.comap Y inferInstance = ⨆ t, m (mask t) := by
    rw [show Y = (fun ω t => read (mask t) (shear ω)) from funext fun ω => funext (Y_eq ω)]
    exact MeasurableSpace.comap_process_pi (fun t ω => read (mask t) (shear ω))
  rw [hA, hY]
  refine indep_of_indep_of_le (indep_iSup_of_disjoint hm hfamily hdisj) ?_ ?_
  · exact iSup_le fun i => le_iSup_of_le (base i) (le_iSup_of_le (mem_range_self i) le_rfl)
  · exact iSup_le fun t => le_iSup_of_le (mask t) (le_iSup_of_le (mem_range_self t) le_rfl)

noncomputable abbrev sigma_A : MeasurableSpace Sample := MeasurableSpace.comap A inferInstance
noncomputable abbrev sigma_Y : MeasurableSpace Sample := MeasurableSpace.comap Y inferInstance

theorem parity_not_conditionally_independent :
    ¬ conditionallyIndependent law (MeasurableSpace.comap Y inferInstance) Z A := by
  intro h
  have hmA : sigma_A ≤ sampleMS := measurable_A.comap_le
  have hmY : sigma_Y ≤ sampleMS := measurable_Y.comap_le
  let S : Set Value := {digit 1}
  let T : Set (Fin 2 → Value) := {v | v 0 ≠ v 1}
  let E : Set Sample := A ⁻¹' T
  have hT : MeasurableSet T := (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
  have hEgen : MeasurableSet[sigma_A] E := ⟨T, hT, rfl⟩
  have hE : @MeasurableSet Sample sampleMS E := hmA _ hEgen
  have hsame : Z ⁻¹' S = E := by
    ext ω
    change parity (originalInput X extra ω) = digit 1 ↔ A ω 0 ≠ A ω 1
    have h01 := digit_injective.ne (by decide : (0 : Bit) ≠ 1)
    by_cases heq : A ω 0 = A ω 1 <;> simp [parity, originalInput, heq, h01]
  have hpar (ω : Sample) : ω ∈ E ↔ ω (base 0) + ω (base 1) = 1 := by
    rw [← hsame]
    change Z ω = digit 1 ↔ _
    rw [Z_eq, digit_injective.eq_iff]
  let flip : Sample := fun l => if l = base 0 then 1 else 0
  have hflip : (fun ω => flip + ω) ⁻¹' E = Eᶜ := by
    ext ω
    change (flip + ω) ∈ E ↔ ω ∉ E
    rw [hpar, hpar]
    have f0 : flip (base 0) = 1 := if_pos rfl
    have f1 : flip (base 1) = 0 := if_neg (by decide)
    simp only [Pi.add_apply, f0, f1, zero_add, add_assoc]
    exact (show ∀ x : Bit, 1 + x = 1 ↔ x ≠ 1 by decide) _
  have hmass : law E = law Eᶜ := by
    calc
      _ = law.map (flip + ·) E :=
        congrArg (fun ν : @Measure Sample sampleMS => ν E) (flip_preserves flip).symm
      _ = _ := by rw [Measure.map_apply (measurable_flip flip) hE, hflip]
  have htot := measure_add_measure_compl (μ := law) hE
  rw [← hmass, measure_univ] at htot
  have hhalf : law.real E = (1 / 2 : ℝ) := by
    have hh := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hh
    exact (show (law E).toReal = 1 / 2 by linarith)
  have hc : (law⟦E | sigma_Y⟧) =ᵐ[law] fun _ => (1 / 2 : ℝ) := by
    refine (condExp_indep_eq hmA hmY (stronglyMeasurable_const.indicator hEgen) generated_independent).trans ?_
    filter_upwards with ω
    simpa [integral_indicator hE, setIntegral_const, hhalf]
  have hs := h S T (measurableSet_singleton _) hT
  rw [hsame, inter_self] at hs
  have hfalse : ∀ᵐ ω ∂law, False := by
    filter_upwards [hc, hs] with ω hω hω'
    change (law⟦E | sigma_Y⟧) ω = _ at hω
    change (law⟦E | sigma_Y⟧) ω = (law⟦E | sigma_Y⟧) ω * (law⟦E | sigma_Y⟧) ω at hω'
    rw [hω] at hω'
    norm_num at hω'
  have hzero : law = 0 := by simpa using hfalse
  have hone : law univ = 1 := measure_univ
  exact zero_ne_one (by simpa [hzero] using hone : (0 : ℝ≥0∞) = 1)

theorem refute : ¬ (type_of% @OMA.S_mo_228203.main) := by
  intro h
  have hx : iIndepFun X law := read_independent.precomp (g := Sum.inl) Sum.inl_injective
  have hident (j j' : Draw 1) : law.map (X j) = law.map (X j') := by
    exact (read_law (.inl j)).trans (read_law (.inl j')).symm
  have hjoint (t : Trial 1) : law.map (originalInput X extra) = law.map (sampleInput X t) := by
    have ho : originalInput X extra = fun ω j => read (originalLabel j) ω := by
      funext ω j
      cases j <;> rfl
    have ht : sampleInput X t = fun ω j => read (trialLabel t j) ω := rfl
    rw [ho, ht, tuple_law originalLabel originalLabel_injective,
      tuple_law (trialLabel t) (Sum.inl_injective.comp (sampleLabel_injective t))]
  have hobs : iIndepFun (fun t ω => Y ω t) law := by
    simp_rw [Y_eq]
    exact sheared_independent.precomp mask_injective
  exact parity_not_conditionally_independent
    ((h 1 Sample law parity X extra measurable_parity (fun _ => measurable_read _)
      (measurable_read _) hx hident hjoint).2 hobs)

end OMA.X_mo_228203

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228203.main) := by
  exact OMA.X_mo_228203.refute

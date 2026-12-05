import OMAStatements.S_mo_146323

/-
Crux: for every measurable space Ω, probability measure P on Ω, and sequence
ε : ℕ → Ω → ℝ of measurable, jointly independent random variables with
P.map (ε i) = gaussianReal 0 1 for every i : ℕ, and every n : ℕ with n > 0,
the law under P of ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ε i ω
is gaussianReal 0 1.
-/

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_146323
open scoped Topology NNReal

private noncomputable def walk {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ i ∈ Finset.range n, ε i

private theorem walk_succ {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walk ε (n + 1) ω = walk ε n ω + ε n ω := by
  simp [walk, Finset.sum_range_succ]

private theorem measurable_walk {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (ε i)) (n : ℕ) :
    Measurable (walk ε n) := by
  induction n with
  | zero =>
    rw [walk, Finset.sum_range_zero]
    exact (measurable_const : Measurable (fun _ : Ω ↦ (0 : ℝ)))
  | succ n ih =>
    rw [walk, Finset.sum_range_succ]
    exact ih.add (hm n)

private theorem standardizedWalk_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (ε i))
    (hi : iIndepFun ε P) (hl : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P)
    (n : ℕ) (hn : 0 < n) :
    HasLaw (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * walk ε n ω) (gaussianReal 0 1) P := by
  have hwalk (j : ℕ) : P.map (walk ε j) = gaussianReal 0 (j : ℝ≥0) := by
    induction j with
    | zero =>
      rw [walk, Finset.sum_range_zero, Nat.cast_zero, gaussianReal_zero_var]
      change P.map (fun _ : Ω ↦ (0 : ℝ)) = _
      simp [Measure.map_const]
    | succ j ih =>
      have hj : IndepFun (walk ε j) (ε j) P :=
        hi.indepFun_finsetSum_of_notMem hm (Finset.notMem_range_self (n := j))
      simpa [walk, Finset.sum_range_succ] using
        gaussianReal_add_gaussianReal_of_indepFun hj ih (hl j).map_eq
  have hscaled :=
    gaussianReal_const_mul
      (show HasLaw (walk ε n) (gaussianReal 0 (n : ℝ≥0)) P from
        ⟨(measurable_walk hm n).aemeasurable, hwalk n⟩)
      (Real.sqrt (n : ℝ))⁻¹
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvar : NNReal.mk ((Real.sqrt (n : ℝ))⁻¹ ^ 2) (sq_nonneg _) * (n : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    push_cast
    rw [inv_pow, Real.sq_sqrt hn'.le, inv_mul_cancel₀ hn'.ne']
  simpa only [mul_zero, hvar] using hscaled

private theorem walk_squares_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (ε i))
    (hi : iIndepFun ε P) (hl : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ε i ω ^ 2) atTop (𝓝 1) := by
  let Y (i : ℕ) (ω : Ω) : ℝ := ε i ω ^ 2
  have hsq : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have hε₀ : MemLp (ε 0) 2 P :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      ((hl 0).measurePreserving (hm 0))
  have hInt : Integrable (Y 0) P :=
    (memLp_two_iff_integrable_sq (hm 0).aestronglyMeasurable).mp hε₀
  have hInd : iIndepFun Y P := hi.comp (fun _ x ↦ x ^ 2) (fun _ ↦ hsq)
  have hIdent (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    (show IdentDistrib (ε i) (ε 0) P P from
      ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hl i).map_eq.trans (hl 0).map_eq.symm⟩).comp hsq
  have hGaussian : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h
  have hmean : (∫ ω, Y 0 ω ∂P) = 1 :=
    ((hl 0).integral_comp hsq.aestronglyMeasurable).trans hGaussian
  simpa only [Y, smul_eq_mul, hmean] using
    strong_law_ae Y hInt (fun _ _ hij ↦ hInd.indepFun hij) hIdent

private theorem not_ae_eventually_small_walk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (ε i)) (hi : iIndepFun ε P)
    (hl : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) :
    ¬ (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (Real.sqrt (n : ℝ))⁻¹ * walk ε n ω < 2) := by
  intro hae
  let Z (n : ℕ) (ω : Ω) := (Real.sqrt (n : ℝ))⁻¹ * walk ε n ω
  let A (n : ℕ) := {ω | 2 ≤ Z n ω}
  let p := gaussianReal 0 1 (Set.Ici 2)
  have hp : 0 < p := by
    refine pos_iff_ne_zero.mpr fun h ↦ ?_
    have hzero := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    have hle : volume (Set.Ioi (2 : ℝ)) ≤ volume (Set.Ici (2 : ℝ)) :=
      measure_mono Set.Ioi_subset_Ici_self
    rw [Real.volume_Ioi, hzero] at hle
    simp at hle
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le measurable_const ((measurable_walk hm n).const_mul _)
  have hmass (n : ℕ) (hn : 0 < n) : P (A n) = p :=
    (standardizedWalk_law hm hi hl n hn).measure_eq measurableSet_Ici
  let B (m : ℕ) := ⋃ j : ℕ, A (m + j + 1)
  have hB : Antitone B := by
    intro m n hmn ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
    refine Set.mem_iUnion.mpr ⟨n + j - m, ?_⟩
    convert hj using 2 <;> omega
  have hmeas (m : ℕ) : MeasurableSet (B m) :=
    MeasurableSet.iUnion fun j ↦ hA (m + j + 1)
  have hpos : p ≤ P (⋂ m, B m) := by
    rw [hB.measure_iInter (fun m ↦ (hmeas m).nullMeasurableSet) ⟨0, measure_ne_top P _⟩]
    refine le_iInf fun m ↦ ?_
    rw [← hmass (m + 0 + 1) (by omega)]
    exact measure_mono (Set.subset_iUnion (fun j ↦ A (m + j + 1)) 0)
  have hmiss : ∀ᵐ ω ∂P, ω ∉ ⋂ m, B m := by
    filter_upwards [hae] with ω hω
    intro hmem
    obtain ⟨m, hm⟩ := eventually_atTop.mp hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hmem m)
    exact (not_lt_of_ge hj) (hm (m + j + 1) (by omega))
  have hzero : P (⋂ m, B m) = 0 := by
    simpa only [not_not, Set.setOf_mem_eq] using ae_iff.mp hmiss
  exact (not_le_of_gt hp) (hzero ▸ hpos)

private theorem normalization_bound (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      0 < Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
      a * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := ht.eventually (Real.isLittleO_log_id_atTop.bound (inv_pos.mpr (sq_pos_of_pos ha)))
  filter_upwards [hlog, (Real.tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (0 : ℕ)] with n hn hlogn hnpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlogn' : 1 < Real.log (n : ℝ) := hlogn
  have hlogle : Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) / a ^ 2 := by
    calc
      _ ≤ Real.log (n : ℝ) := Real.log_le_self (by linarith)
      _ ≤ (n : ℝ) / a ^ 2 := by
        simpa [Real.norm_eq_abs, abs_of_pos hn', abs_of_pos (by linarith : 0 < Real.log (n : ℝ)),
          div_eq_mul_inv, mul_comm] using hn
  refine ⟨Real.sqrt_pos.2 (mul_pos hn' (Real.log_pos hlogn')), ?_⟩
  rw [mul_comm, ← le_div_iff₀ ha, Real.sqrt_le_iff]
  refine ⟨div_nonneg hn'.le ha.le, ?_⟩
  calc
    _ ≤ (n : ℝ) * ((n : ℝ) / a ^ 2) := mul_le_mul_of_nonneg_left hlogle hn'.le
    _ = _ := by ring

private theorem normalized_walk {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    normalizedSum 1 (fun _ ↦ 1) (fun j : ℤ ↦ walk ε j.toNat) 1 n ω =
      (walk ε n ω ^ 2 - ∑ i ∈ Finset.range n, ε i ω ^ 2) /
        2 / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  unfold normalizedSum
  congr 1
  have hp (j : ℤ) :
      predictor 1 (fun _ ↦ 1) (fun i : ℤ ↦ walk ε i.toNat) j ω =
        walk ε (j - 1).toNat ω := by simp [predictor]
  simp only [hp, Nat.cast_one]
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    have hcast : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
    rw [ih, hcast, Int.toNat_natCast, walk_succ]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146323.main) := by
  intro h
  -- Place the index type in the universe of sample spaces quantified by h.
  let I := ULift ℕ
  have hUniverse := h (I → ℝ)
  obtain ⟨Ω, mΩ, P, ξ, hξm, hξl, hξi, hP⟩ := exists_iid I (gaussianReal 0 1)
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  let ε (n : ℕ) := ξ (ULift.up n : I)
  have hm (n : ℕ) : Measurable (ε n) := hξm _
  have hl (n : ℕ) : HasLaw (ε n) (gaussianReal 0 1) P := hξl _
  have hi : iIndepFun ε P := hξi.precomp ULift.up_injective
  let X (j : ℤ) := walk ε j.toNat
  have hrec (n : ℕ) (ω : Ω) :
      X ((n : ℤ) + 1) ω = predictor 1 (fun _ ↦ 1) X ((n : ℤ) + 1) ω + ε n ω := by
    have hn : ((n : ℤ) + 1).toNat = n + 1 := by omega
    simp [predictor, X, hn, walk_succ]
  obtain ⟨c, hc, hlim⟩ :=
    h Ω P 1 (fun _ ↦ 1) X ε (by decide) (fun j ↦ measurable_walk hm j.toNat)
      hm hi (fun i ↦ (hl i).map_eq) hrec 1 (by simp)
  apply not_ae_eventually_small_walk hm hi hl
  filter_upwards [hlim, walk_squares_law hm hi hl] with ω hω hQ
  have hlimlt :
      limsup (fun n : ℕ ↦ (normalizedSum 1 (fun _ ↦ 1) X 1 n ω : EReal)) atTop <
        ((c + 1 : ℝ) : EReal) := by
    rw [hω, EReal.coe_lt_coe_iff]
    linarith
  have hQlt := hQ.eventually (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [eventually_lt_of_limsup_lt hlimlt, hQlt, normalization_bound (c + 1) (by linarith),
    eventually_gt_atTop (0 : ℕ)] with n hsmall hQn hnorm hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ε i ω ^ 2) < 2 at hQn
  rw [← div_eq_inv_mul, div_lt_iff₀ hn'] at hQn
  rw [EReal.coe_lt_coe_iff] at hsmall
  change normalizedSum 1 (fun _ ↦ 1) (fun j : ℤ ↦ walk ε j.toNat) 1 n ω < c + 1 at hsmall
  rw [normalized_walk, div_lt_iff₀ hnorm.1] at hsmall
  have hSq : walk ε n ω ^ 2 < 4 * (n : ℝ) := by linarith [hnorm.2]
  by_contra! hlarge
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  rw [← div_eq_inv_mul, le_div_iff₀ hs] at hlarge
  have hs2 := Real.sq_sqrt hn'.le
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ)) hlarge 2
  nlinarith

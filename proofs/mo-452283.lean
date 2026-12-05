import OMAStatements.S_mo_452283

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace OMA.MO452283

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private noncomputable def coord : Line ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private noncomputable def realWell (u x : ℝ) : ℝ :=
  (x * (1 - u * x)) ^ 2

private noncomputable def well (u : ℝ) (x : Line) : ℝ :=
  realWell u (coord x)

private noncomputable def lengthAt (j : ℕ) : ℝ := (j : ℝ) + 8

private lemma eight_le_lengthAt (j : ℕ) : 8 ≤ lengthAt j := by
  unfold lengthAt
  exact le_add_of_nonneg_left (Nat.cast_nonneg j)

private lemma inv_lengthAt_tendsto :
    Tendsto (fun j => (lengthAt j)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (8 : ℝ) tendsto_natCast_atTop_atTop)

private lemma well_smooth (u : ℝ) : ContDiff ℝ 1 (well u) := by
  have hcoord : ContDiff ℝ 1 (coord : Line → ℝ) := coord.toContinuousLinearMap.contDiff
  unfold well realWell
  fun_prop

private lemma well_joint_smooth :
    ContDiff ℝ 1 (fun p : ℝ × Line => well p.1 p.2) := by
  have hcoord : ContDiff ℝ 1 (coord : Line → ℝ) := coord.toContinuousLinearMap.contDiff
  unfold well realWell
  fun_prop

private lemma well_derivative_joint_continuous :
    Continuous (fun p : ℝ × Line => fderiv ℝ (well p.1) p.2) := by
  have h : ContDiff ℝ 0 (fun p : ℝ × Line => fderiv ℝ (well p.1) p.2) :=
    ContDiff.fderiv (f := fun p : ℝ × Line => well p.1)
      (g := Prod.snd)
      (by
        change ContDiff ℝ 1 (fun p : (ℝ × Line) × Line => well p.1.1 p.2)
        have hproj : ContDiff ℝ 1 (fun p : (ℝ × Line) × Line => (p.1.1, p.2)) := by
          fun_prop
        exact well_joint_smooth.comp hproj)
      (by fun_prop) (by norm_num)
  exact h.continuous

/-- A jointly continuous family converges uniformly on compact sets as its parameter converges. -/
private lemma uniform_on_compacts {Y : Type*} [UniformSpace Y] (F : ℝ → Line → Y)
    (hF : Continuous (fun p : ℝ × Line => F p.1 p.2))
    (K : Set Line) (hK : IsCompact K) :
    TendstoUniformlyOn (fun j => F (lengthAt j)⁻¹) (F 0) atTop K := by
  let G : C(ℝ × Line, Y) := ⟨_, hF⟩
  have hG : Tendsto (fun j => G.curry (lengthAt j)⁻¹) atTop (𝓝 (G.curry 0)) :=
    G.curry.continuous.continuousAt.tendsto.comp inv_lengthAt_tendsto
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hG K hK

private lemma square_sublevel {t : ℝ} (ht : 0 ≤ t) :
    {x : ℝ | x ^ 2 ≤ t} = Icc (-Real.sqrt t) (Real.sqrt t) := by
  ext x
  change x ^ 2 ≤ t ↔ -Real.sqrt t ≤ x ∧ x ≤ Real.sqrt t
  calc
    x ^ 2 ≤ t ↔ x ^ 2 ≤ (Real.sqrt t) ^ 2 := by rw [Real.sq_sqrt ht]
    _ ↔ _ := by rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg t), abs_le]

private lemma complete_square {L : ℝ} (hL : 0 < L) (x : ℝ) :
    x * (1 - L⁻¹ * x) = L / 4 - (x - L / 2) ^ 2 / L := by
  field_simp [ne_of_gt hL]
  ring

private lemma realWell_sublevel_iff {L t x : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    realWell L⁻¹ x ≤ t ↔
      L * (L / 4 - Real.sqrt t) ≤ (x - L / 2) ^ 2 ∧
        (x - L / 2) ^ 2 ≤ L * (L / 4 + Real.sqrt t) := by
  have hq : realWell L⁻¹ x ≤ t ↔ x * (1 - L⁻¹ * x) ∈
      Icc (-Real.sqrt t) (Real.sqrt t) := by
    rw [← square_sublevel ht]
    rfl
  rw [hq, complete_square hL, mem_Icc]
  constructor
  · rintro ⟨hl, hr⟩
    have hl' : (x - L / 2) ^ 2 ≤ (L / 4 + Real.sqrt t) * L :=
      (div_le_iff₀ hL).mp (by linarith)
    have hr' : (L / 4 - Real.sqrt t) * L ≤ (x - L / 2) ^ 2 :=
      (le_div_iff₀ hL).mp (by linarith)
    simpa only [mul_comm L] using And.intro hr' hl'
  · rintro ⟨hl, hr⟩
    rw [mul_comm L] at hl hr
    have hl' := (le_div_iff₀ hL).mpr hl
    have hr' := (div_le_iff₀ hL).mpr hr
    exact ⟨by linarith, by linarith⟩

private lemma realWell_compact (L : ℝ) (hL : 0 < L) (t : ℝ) :
    IsCompact {x : ℝ | realWell L⁻¹ x ≤ t} := by
  let R := Real.sqrt (L * (L / 4 + Real.sqrt (max t 0)))
  refine (isCompact_Icc (a := L / 2 - R) (b := L / 2 + R)).of_isClosed_subset ?_ ?_
  · apply isClosed_le _ continuous_const
    unfold realWell
    fun_prop
  · intro x hx
    have hsq := ((realWell_sublevel_iff (x := x) hL (le_max_right t 0)).mp
      ((show realWell L⁻¹ x ≤ t from hx).trans (le_max_left t 0))).2
    have hR : R ^ 2 = L * (L / 4 + Real.sqrt (max t 0)) := by
      apply Real.sq_sqrt
      positivity
    have habs := abs_le_of_sq_le_sq (hsq.trans_eq hR.symm) (Real.sqrt_nonneg _)
    obtain ⟨hl, hr⟩ := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩

private lemma well_compact (u : ℝ) (t : ℝ) (h : IsCompact {x : ℝ | realWell u x ≤ t}) :
    IsCompact {x : Line | well u x ≤ t} :=
  coord.toHomeomorph.isCompact_preimage.mpr h

private lemma base_eq (x : ℝ) : realWell 0 x = x ^ 2 := by simp [realWell]

private lemma base_compact (t : ℝ) : IsCompact {x : ℝ | realWell 0 x ≤ t} := by
  simp_rw [base_eq]
  by_cases ht : 0 ≤ t
  · rw [square_sublevel ht]
    exact isCompact_Icc
  · have he : {x : ℝ | x ^ 2 ≤ t} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ht ((sq_nonneg x).trans hx)
    rw [he]
    exact isCompact_empty

private lemma base_range {t : ℝ} (ht : 0 ≤ t) : t ∈ range (well 0) := by
  use coord.symm (Real.sqrt t)
  simp [well, base_eq, Real.sq_sqrt ht]

private lemma well_range {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    t ∈ range (well L⁻¹) := by
  let R := Real.sqrt (L * (L / 4 + Real.sqrt t))
  have hR : R ^ 2 = L * (L / 4 + Real.sqrt t) := by
    apply Real.sq_sqrt
    positivity
  use coord.symm (L / 2 - R)
  simp only [well, ContinuousLinearEquiv.apply_symm_apply, realWell, complete_square hL]
  have hx : L / 2 - R - L / 2 = -R := by ring
  rw [hx, neg_sq, hR, mul_comm L, mul_div_cancel_right₀ _ hL.ne']
  rw [show L / 4 - (L / 4 + Real.sqrt t) = -Real.sqrt t by ring, neg_sq, Real.sq_sqrt ht]

/-- At heights in the chosen interval, the two wells have separated closed sublevels. -/
private lemma two_intervals {L t : ℝ} (hL : 8 ≤ L) (ht : t ∈ Icc (1 : ℝ) 2) :
    ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧
      {x : ℝ | realWell L⁻¹ x ≤ t} = Icc a b ∪ Icc c d := by
  have hLpos : 0 < L := by linarith
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hslt : Real.sqrt t < L / 4 := by
    calc
      Real.sqrt t ≤ Real.sqrt 2 := Real.sqrt_le_sqrt ht.2
      _ < 2 := by
        have h := Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (2 : ℝ))
          (by norm_num : (2 : ℝ) < 2 ^ 2)
        simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))] using h
      _ ≤ L / 4 := by linarith
  let r := Real.sqrt (L * (L / 4 - Real.sqrt t))
  let R := Real.sqrt (L * (L / 4 + Real.sqrt t))
  have hi : 0 < L * (L / 4 - Real.sqrt t) := mul_pos hLpos (sub_pos.mpr hslt)
  have ho : 0 ≤ L * (L / 4 + Real.sqrt t) := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hi
  have hrR : r < R :=
    Real.sqrt_lt_sqrt hi.le (mul_lt_mul_of_pos_left (by linarith) hLpos)
  refine ⟨L / 2 - R, L / 2 - r, L / 2 + r, L / 2 + R,
    by linarith, by linarith, by linarith, ?_⟩
  ext x
  change realWell L⁻¹ x ≤ t ↔ x ∈ Icc (L / 2 - R) (L / 2 - r) ∪ Icc (L / 2 + r) (L / 2 + R)
  rw [realWell_sublevel_iff hLpos htpos.le, ← Real.sq_sqrt hi.le, ← Real.sq_sqrt ho]
  rw [sq_le_sq, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), le_abs, abs_le]
  change (r ≤ x - L / 2 ∨ r ≤ -(x - L / 2)) ∧ (-R ≤ x - L / 2 ∧ x - L / 2 ≤ R) ↔ _
  simp only [mem_union, mem_Icc]
  constructor
  · rintro ⟨h | h, hl, hu⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨hl, hu⟩ | ⟨hl, hu⟩)
    · exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
    · exact ⟨Or.inl (by linarith), by linarith, by linarith⟩

private lemma frontier_closed_union {s t : Set ℝ}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    frontier (s ∪ t) = frontier s ∪ frontier t := by
  have hi : interior (s ∪ t) = interior s ∪ interior t :=
    interior_union_of_disjoint_closure (by rwa [hs.closure_eq, ht.closure_eq])
  rw [(hs.union ht).frontier_eq, hs.frontier_eq, ht.frontier_eq, hi]
  ext x
  have hx : ¬ (x ∈ s ∧ x ∈ t) := fun h => (Set.disjoint_left.mp hd h.1) h.2
  have hsx : x ∈ interior s → x ∈ s := fun h => interior_subset h
  have htx : x ∈ interior t → x ∈ t := fun h => interior_subset h
  simp only [Set.mem_sdiff, mem_union]
  tauto

private lemma interval_frontier_mass {a b : ℝ} (hab : a < b) :
    Measure.hausdorffMeasure 0 (frontier (Icc a b)) = 2 := by
  rw [frontier_Icc hab.le]
  change Measure.hausdorffMeasure 0 ({a} ∪ {b} : Set ℝ) = 2
  rw [measure_union (by simp [hab.ne]) (measurableSet_singleton b),
    Measure.hausdorffMeasure_zero_singleton, Measure.hausdorffMeasure_zero_singleton]
  norm_num

private lemma two_intervals_frontier_mass {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Measure.hausdorffMeasure 0 (frontier (Icc a b ∪ Icc c d)) = 4 := by
  have hd : Disjoint (Icc a b) (Icc c d) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (not_lt_of_ge (hy.1.trans hx.2)) hbc
  have hdf : Disjoint (frontier (Icc a b)) (frontier (Icc c d)) :=
    hd.mono (by simpa only [isClosed_Icc.closure_eq] using
      (frontier_subset_closure : frontier (Icc a b) ⊆ closure (Icc a b)))
      (by simpa only [isClosed_Icc.closure_eq] using
        (frontier_subset_closure : frontier (Icc c d) ⊆ closure (Icc c d)))
  rw [frontier_closed_union isClosed_Icc isClosed_Icc hd,
    measure_union hdf isClosed_frontier.measurableSet,
    interval_frontier_mass hab, interval_frontier_mass hcd]
  norm_num

private lemma coord_isometry : Isometry (coord : Line → ℝ) := by
  apply AddMonoidHomClass.isometry_of_norm coord
  intro x
  change ‖x.ofLp 0‖ = ‖x‖
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private lemma boundaryMeasure_in_coord (u t : ℝ) :
    OMA.S_mo_452283.boundaryMeasure (well u) t =
      Measure.hausdorffMeasure 0 (frontier {x : ℝ | realWell u x ≤ t}) := by
  unfold OMA.S_mo_452283.boundaryMeasure
  norm_num only [Nat.cast_one, sub_self]
  change Measure.hausdorffMeasure 0
    (frontier (coord.toHomeomorph ⁻¹' {x : ℝ | realWell u x ≤ t})) = _
  rw [← coord.toHomeomorph.preimage_frontier]
  change Measure.hausdorffMeasure 0
    ((coord : Line → ℝ) ⁻¹' frontier {x : ℝ | realWell u x ≤ t}) = _
  rw [coord_isometry.hausdorffMeasure_preimage (Or.inl le_rfl),
    coord.surjective.range_eq, inter_univ]

private lemma well_boundary_mass (j : ℕ) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    OMA.S_mo_452283.boundaryMeasure (well (lengthAt j)⁻¹) t = 4 := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, h⟩ := two_intervals (eight_le_lengthAt j) ht
  rw [boundaryMeasure_in_coord, h]
  exact two_intervals_frontier_mass hab hbc hcd

private lemma base_boundary_mass {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    OMA.S_mo_452283.boundaryMeasure (well 0) t = 2 := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  rw [boundaryMeasure_in_coord]
  simp_rw [base_eq]
  rw [square_sublevel htpos.le]
  exact interval_frontier_mass (by linarith)

end OMA.MO452283

open OMA.MO452283 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452283.main) := by
  intro h
  have hL (j : ℕ) : 0 < lengthAt j := lt_of_lt_of_le (by norm_num) (eight_le_lengthAt j)
  have hAE := h 1 (by norm_num) (fun j => well (lengthAt j)⁻¹) (well 0) 1 2
    (fun j => well_smooth _) (well_smooth _) (fun K hK =>
      ⟨uniform_on_compacts well well_joint_smooth.continuous K hK,
       uniform_on_compacts (fun u => fderiv ℝ (well u)) well_derivative_joint_continuous K hK⟩)
    (fun j M => well_compact _ M (realWell_compact _ (hL j) M))
    (fun M => well_compact 0 M (base_compact M)) (by norm_num)
    ⟨base_range (by norm_num), base_range (by norm_num)⟩
    (fun j => ⟨well_range (hL j) (by norm_num), well_range (hL j) (by norm_num)⟩)
  have hIcc : ∀ᵐ t ∂(volume.restrict (Icc (1 : ℝ) 2)), t ∈ Icc (1 : ℝ) 2 :=
    ae_restrict_mem measurableSet_Icc
  have hvol : (volume : Measure ℝ) (Icc 1 2) ≠ 0 := by
    rw [Real.volume_Icc]
    norm_num
  have : (ae (volume.restrict (Icc (1 : ℝ) 2))).NeBot := ae_restrict_neBot.mpr hvol
  obtain ⟨t, ht, hlim⟩ := (hIcc.and hAE).exists
  simp only [well_boundary_mass _ ht, base_boundary_mass ht] at hlim
  have he : (4 : ℝ≥0∞) = 2 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at he

import OMAStatements.S_mo_335301

open OMA.S_mo_335301
open Filter Set
open scoped Topology ENNReal NNReal

private noncomputable def unitVector (j : ℕ) : Sequence :=
  lp.single 1 j 1

private theorem norm_unitVector (j : ℕ) : ‖unitVector j‖ = 1 := by
  simp [unitVector, lp.norm_single]

private theorem unitVector_apply (j i : ℕ) :
    unitVector j i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i
    simp [unitVector]
  · simp [unitVector, h]

private theorem ofReal_norm_as_nnnorm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = (‖x‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]

private theorem summable_norm_entries (x : Sequence) : Summable (fun i => ‖x i‖) :=
  by simpa using (lp.memℓp x).summable (p := 1) (by simp)

private theorem norm_eq_sum (x : Sequence) : ‖x‖ = ∑' i : ℕ, ‖x i‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) x

private theorem hasSum_norm_entries (x : Sequence) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  rw [norm_eq_sum]
  exact (summable_norm_entries x).hasSum

private theorem single_eq_smul (j : ℕ) (z : ℂ) :
    lp.single (E := fun _ : ℕ => ℂ) 1 j z = z • unitVector j := by
  simpa only [smul_eq_mul, mul_one, unitVector] using
    (lp.single_smul (E := fun _ : ℕ => ℂ) 1 j z (1 : ℂ))

private theorem norm_le_of_column_bound (T : Operator) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖T (unitVector j)‖ ≤ c) : ‖T‖ ≤ c := by
  apply T.opNorm_le_bound hc
  intro x
  have hx : HasSum (fun j => x j • T (unitVector j)) (T x) := by
    have hs : HasSum (fun j : ℕ => T (lp.single 1 j (x j))) (T x) :=
      (lp.hasSum_single (by simp) x).map T T.continuous
    simpa only [single_eq_smul, map_smul] using hs
  rw [← hx.tsum_eq, mul_comm]
  apply tsum_of_norm_bounded ((hasSum_norm_entries x).mul_right c)
  intro j
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

private theorem norm_column (T : Operator) (j : ℕ) : ‖T (unitVector j)‖ ≤ ‖T‖ := by
  simpa [norm_unitVector] using T.le_opNorm (unitVector j)

private theorem ofReal_norm_eq (T : Operator) :
    ENNReal.ofReal ‖T‖ = ⨆ j : ℕ, ENNReal.ofReal ‖T (unitVector j)‖ := by
  apply le_antisymm
  · let c : ℝ≥0∞ := ⨆ j : ℕ, ENNReal.ofReal ‖T (unitVector j)‖
    have hle : c ≤ ENNReal.ofReal ‖T‖ :=
      iSup_le fun j => ENNReal.ofReal_le_ofReal (norm_column T j)
    have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    change ENNReal.ofReal ‖T‖ ≤ c
    rw [← ENNReal.ofReal_toReal hc]
    apply ENNReal.ofReal_le_ofReal
    apply norm_le_of_column_bound T ENNReal.toReal_nonneg
    intro j
    have hj : ENNReal.ofReal ‖T (unitVector j)‖ ≤ c :=
      le_iSup (fun k => ENNReal.ofReal ‖T (unitVector k)‖) j
    simpa using ENNReal.toReal_mono hc hj
  · exact iSup_le fun j => ENNReal.ofReal_le_ofReal (norm_column T j)

private noncomputable def coordinateProjection (i : ℕ) : Operator :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 1 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 1 i)

private noncomputable def prefixProjection (N : ℕ) : Operator :=
  ∑ i ∈ Finset.range N, coordinateProjection i

private noncomputable def tailProjection (N : ℕ) : Operator :=
  1 - prefixProjection N

private theorem prefix_apply (N : ℕ) (x : Sequence) (i : ℕ) :
    (prefixProjection N x) i = if i < N then x i else 0 := by
  calc
    (prefixProjection N x) i =
        ∑ j ∈ Finset.range N, (Pi.single j (x j) : ℕ → ℂ) i := by
      rw [prefixProjection, sum_apply, lp.coeFn_sum, Finset.sum_apply]
      rfl
    _ = _ := by simp [Finset.sum_pi_single, Finset.mem_range]

private theorem tail_apply (N : ℕ) (x : Sequence) (i : ℕ) :
    (tailProjection N x) i = if N ≤ i then x i else 0 := by
  simp only [tailProjection, sub_apply, one_apply_eq_self,
    lp.coeFn_sub, Pi.sub_apply, prefix_apply]
  by_cases h : N ≤ i
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

private theorem norm_tail_eq (N : ℕ) (x : Sequence) :
    ‖tailProjection N x‖ = ∑' k : ℕ, ‖x (k + N)‖ := by
  rw [norm_eq_sum, ← (summable_norm_entries (tailProjection N x)).sum_add_tsum_nat_add N]
  have hz : ∑ i ∈ Finset.range N, ‖(tailProjection N x) i‖ = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [tail_apply, Nat.not_le_of_lt (Finset.mem_range.mp hi)]
  rw [hz, zero_add]
  exact tsum_congr fun k => by simp [tail_apply]

private theorem norm_tail_le (N M : ℕ) (h : N ≤ M) (x : Sequence) :
    ‖tailProjection M x‖ ≤ ‖tailProjection N x‖ := by
  apply lp.norm_mono (by simp)
  intro i
  by_cases hi : M ≤ i
  · simp [tail_apply, hi, h.trans hi]
  · simp [tail_apply, hi]

private theorem norm_tail_le_self (N : ℕ) (x : Sequence) :
    ‖tailProjection N x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by simp)
  intro i
  simp only [tail_apply]
  split_ifs <;> simp

private theorem compact_prefix (N : ℕ) : IsCompactOperator (prefixProjection N) := by
  classical
  change prefixProjection N ∈ compactOperator (RingHom.id ℂ) Sequence Sequence
  unfold prefixProjection
  apply Submodule.sum_mem
  intro i _
  change IsCompactOperator (coordinateProjection i)
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 1 i)).clm_comp
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 1 i)

private theorem compact_tail_small {K : Operator} (hK : IsCompactOperator K)
    {ε : ℝ} (hε : 0 < ε) : ∃ N, ‖(tailProjection N).comp K‖ ≤ ε := by
  obtain ⟨C, hC, hKC⟩ := hK.image_closedBall_subset_compact 1
  let U (N : ℕ) : Set Sequence := {x | ‖tailProjection N x‖ < ε}
  have hU (N : ℕ) : IsOpen (U N) :=
    isOpen_lt (tailProjection N).continuous.norm continuous_const
  have hcover : C ⊆ ⋃ N, U N := by
    intro x _
    have hx : Tendsto (fun N : ℕ => ‖tailProjection N x‖) atTop (𝓝 0) := by
      simpa only [norm_tail_eq] using tendsto_sum_nat_add (fun i => ‖x i‖)
    have he := hx.eventually (gt_mem_nhds hε)
    obtain ⟨N, hN⟩ := he.exists
    exact mem_iUnion.2 ⟨N, hN⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU hcover
  refine ⟨s.sup id, ContinuousLinearMap.opNorm_le_of_unit_norm hε.le ?_⟩
  intro x hxnorm
  have hx : K x ∈ C := hKC ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hxnorm.le, rfl⟩
  obtain ⟨N, hNs, hN⟩ := mem_iUnion₂.1 (hs hx)
  have hh := (norm_tail_le N (s.sup id) (Finset.le_sup (f := id) hNs) (K x)).trans_lt hN
  exact hh.le

private theorem column_tail_norm (T : Operator) (N : ℕ) :
    (‖(tailProjection N).comp T‖₊ : ℝ≥0∞) =
      ⨆ j : ℕ, ENNReal.ofReal (columnTail T N j) := by
  rw [← ofReal_norm_as_nnnorm, ofReal_norm_eq]
  simp only [ContinuousLinearMap.comp_apply, norm_tail_eq, columnTail, entry, unitVector]

private theorem all_columns_norm (T : Operator) :
    (‖T‖₊ : ℝ≥0∞) = ⨆ j : ℕ, ENNReal.ofReal (columnTail T 0 j) := by
  rw [← ofReal_norm_as_nnnorm, ofReal_norm_eq]
  simp only [columnTail, entry, unitVector, add_zero, ← norm_eq_sum]

private theorem operatorRadius_le_norm (T : Operator) :
    operatorSpectralRadius T ≤ (‖T‖₊ : ℝ≥0∞) := by
  unfold operatorSpectralRadius
  exact (iInf_le _ 0).trans (by simp)

private theorem radius_eq_columns (T : Operator) :
    operatorSpectralRadius T =
      ⨅ n : ℕ, (⨆ j : ℕ, ENNReal.ofReal (columnTail (T ^ (n + 1)) 0 j)) ^
        (1 / ((n + 1 : ℕ) : ℝ)) := by
  simp only [operatorSpectralRadius, all_columns_norm]

private theorem root_lt_iff (x r : ℝ≥0∞) (n : ℕ) :
    x ^ (1 / ((n + 1 : ℕ) : ℝ)) < r ↔ x < r ^ (n + 1) := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [one_div, ← ENNReal.rpow_lt_rpow_iff hn, ← ENNReal.rpow_mul, inv_mul_cancel₀ hn.ne',
    ENNReal.rpow_one, ENNReal.rpow_natCast]

private theorem quasiCompact_iff_columns (T : Operator) :
    essentialSpectralRadius T < operatorSpectralRadius T ↔
        ∃ n N : ℕ, (⨆ j : ℕ, ENNReal.ofReal (columnTail (T ^ (n + 1)) N j)) <
          operatorSpectralRadius T ^ (n + 1) := by
  simp only [essentialSpectralRadius, iInf_lt_iff, root_lt_iff, ← column_tail_norm]
  constructor
  · rintro ⟨n, ⟨K, hK⟩, hlt⟩
    let S := T ^ (n + 1)
    let r := operatorSpectralRadius T ^ (n + 1)
    have hr : r ≠ ⊤ := by
      exact ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top
        (operatorRadius_le_norm T))
    have hd : ‖S - K‖ < r.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hr).2 hlt
    obtain ⟨N, hN⟩ := compact_tail_small hK (by linarith : 0 < (r.toReal - ‖S - K‖) / 2)
    refine ⟨n, N, ?_⟩
    have htail : ‖(tailProjection N).comp S‖ < r.toReal := by
      apply lt_of_le_of_lt _ (by linarith : ‖S - K‖ + (r.toReal - ‖S - K‖) / 2 < r.toReal)
      have hid : (tailProjection N).comp S =
          (tailProjection N).comp (S - K) + (tailProjection N).comp K := by
        ext x
        simp
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
          (norm_tail_le_self N _).trans ((S - K).le_opNorm x)
      · exact hN
    change (‖(tailProjection N).comp S‖₊ : ℝ≥0∞) < r
    rw [← ofReal_norm_as_nnnorm, ← ENNReal.ofReal_toReal hr]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg _).trans_lt htail)).2 htail
  · rintro ⟨n, N, h⟩
    let S := T ^ (n + 1)
    have hId : S - (prefixProjection N).comp S = (tailProjection N).comp S := by
      ext x
      simp [tailProjection]
    refine ⟨n, ⟨(prefixProjection N).comp S, (compact_prefix N).comp_clm S⟩, ?_⟩
    change (‖S - (prefixProjection N).comp S‖₊ : ℝ≥0∞) < _
    rwa [hId]

/- The reflecting nearest-neighbor walk preserves mass and has finite propagation. -/

private noncomputable def walkColumn : ℕ → Sequence
  | 0 => unitVector 1
  | j + 1 => (1 / 2 : ℂ) • unitVector j + (1 / 2 : ℂ) • unitVector (j + 2)

private theorem norm_walkColumn_le (j : ℕ) : ‖walkColumn j‖ ≤ 1 := by
  cases j with
  | zero => simp [walkColumn, norm_unitVector]
  | succ j =>
    refine (norm_add_le _ _).trans ?_
    norm_num [norm_smul, norm_unitVector, norm_div]

private noncomputable def walkLift (x : Sequence) : lp (fun _ : ℕ => Sequence) 1 :=
  ⟨fun j => x j • walkColumn j, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (summable_norm_entries x).of_nonneg_of_le (fun j => norm_nonneg (x j • walkColumn j))
        (fun j => by
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_walkColumn_le j))⟩

private noncomputable def walk : Operator := by
  let lift : Sequence →ₗ[ℂ] lp (fun _ : ℕ => Sequence) 1 :=
    { toFun := walkLift
      map_add' x y := by
        apply lp.ext
        funext j
        exact add_smul (x j) (y j) (walkColumn j)
      map_smul' a x := by
        apply lp.ext
        funext j
        exact mul_smul a (x j) (walkColumn j) }
  exact (lp.tsumCLM (α := ℕ) (𝕜 := ℂ) (E := Sequence)).comp <|
    lift.mkContinuous 1 fun x => by
      rw [one_mul]
      apply lp.norm_mono (by simp)
      intro j
      change ‖x j • walkColumn j‖ ≤ ‖x j‖
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_walkColumn_le j)

private theorem walk_unitVector (j : ℕ) : walk (unitVector j) = walkColumn j := by
  change (∑' k : ℕ, unitVector j k • walkColumn k) = _
  rw [tsum_eq_single j]
  · simp [unitVector]
  · intro k hk
    simp [unitVector_apply, hk]

private theorem walk_pow_zero (n : ℕ) :
    (walk ^ (n + 1)) (unitVector 0) = (walk ^ n) (unitVector 1) := by
  rw [pow_succ, mul_apply_eq_comp, walk_unitVector]
  rfl

private theorem walk_pow_succ (n j : ℕ) :
    (walk ^ (n + 1)) (unitVector (j + 1)) =
      (1 / 2 : ℂ) • (walk ^ n) (unitVector j) +
        (1 / 2 : ℂ) • (walk ^ n) (unitVector (j + 2)) := by
  rw [pow_succ, mul_apply_eq_comp, walk_unitVector, walkColumn, map_add, map_smul,
    map_smul]

private noncomputable def mass : Sequence →L[ℂ] ℂ :=
  lp.tsumCLM (α := ℕ) (𝕜 := ℂ) (E := ℂ)

private theorem mass_unitVector (j : ℕ) : mass (unitVector j) = 1 := by
  change (∑' i : ℕ, unitVector j i) = 1
  rw [tsum_eq_single j]
  · simp [unitVector]
  · intro i hi
    simp [unitVector_apply, hi]

private theorem real_half_mul (a b : ℂ) :
    (((1 / 2 : ℂ) * a + (1 / 2 : ℂ) * b).re = a.re / 2 + b.re / 2) ∧
    (((1 / 2 : ℂ) * a + (1 / 2 : ℂ) * b).im = a.im / 2 + b.im / 2) := by
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hh]
  constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem walk_power_properties (n j : ℕ) :
    (∀ i, 0 ≤ ((walk ^ n) (unitVector j) i).re ∧ ((walk ^ n) (unitVector j) i).im = 0) ∧
    mass ((walk ^ n) (unitVector j)) = 1 ∧
    (∀ i, i + n < j → (walk ^ n) (unitVector j) i = 0) := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, one_apply_eq_self]
    refine ⟨?_, mass_unitVector j, ?_⟩
    · intro i
      rw [unitVector_apply]
      split_ifs <;> simp
    · intro i hi
      rw [unitVector_apply, if_neg (by omega)]
  | succ n ih =>
    cases j with
    | zero =>
      rw [walk_pow_zero]
      exact ⟨(ih 1).1, (ih 1).2.1, fun i hi => by omega⟩
    | succ j =>
      rw [walk_pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [(real_half_mul _ _).1, (real_half_mul _ _).2, (ih j).1 i |>.2,
          (ih (j + 2)).1 i |>.2]
        constructor
        · exact add_nonneg (div_nonneg ((ih j).1 i).1 (by norm_num))
            (div_nonneg ((ih (j + 2)).1 i).1 (by norm_num))
        · norm_num
      · rw [map_add, map_smul, map_smul, (ih j).2.1, (ih (j + 2)).2.1]
        norm_num [smul_eq_mul]
      · intro i hi
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
          (ih j).2.2 i (by omega), (ih (j + 2)).2.2 i (by omega), smul_zero, add_zero]

private theorem norm_eq_mass {x : Sequence} (hx : ∀ i, 0 ≤ (x i).re ∧ (x i).im = 0) :
    ‖x‖ = (mass x).re := by
  have h := ((lp.memℓp x).summable_of_one.hasSum).map Complex.reCLM Complex.reCLM.continuous
  change HasSum (fun i => (x i).re) (mass x).re at h
  rw [norm_eq_sum, ← h.tsum_eq]
  apply tsum_congr
  intro i
  have hi : x i = ((x i).re : ℂ) := by
    apply Complex.ext <;> simp [(hx i).2]
  calc
    ‖x i‖ = ‖((x i).re : ℂ)‖ := congrArg norm hi
    _ = (x i).re := by simp [Complex.norm_real, abs_of_nonneg (hx i).1]

private theorem walk_pow_column_norm (n j : ℕ) : ‖(walk ^ n) (unitVector j)‖ = 1 := by
  rw [norm_eq_mass (walk_power_properties n j).1, (walk_power_properties n j).2.1]
  simp

private theorem walk_pow_norm (n : ℕ) : ‖walk ^ n‖ = 1 :=
  le_antisymm (norm_le_of_column_bound _ zero_le_one fun j => (walk_pow_column_norm n j).le)
    ((walk_pow_column_norm n 0) ▸ norm_column (walk ^ n) 0)

private theorem walk_neighbor_step {n i j k : ℕ} (hjk : j + 1 = k ∨ k + 1 = j)
    (h : 0 < ((walk ^ n) (unitVector k) i).re) :
    0 < ((walk ^ (n + 1)) (unitVector j) i).re := by
  cases j with
  | zero =>
    have hk : k = 1 := by omega
    simpa only [hk, walk_pow_zero] using h
  | succ j =>
    rw [walk_pow_succ]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(real_half_mul _ _).1]
    rcases hjk with hk | hk
    · have hk' : k = j + 2 := by omega
      rw [hk'] at h
      exact add_pos_of_nonneg_of_pos (div_nonneg ((walk_power_properties n j).1 i).1 (by norm_num))
        (div_pos h (by norm_num))
    · have hk' : k = j := by omega
      rw [hk'] at h
      exact add_pos_of_pos_of_nonneg (div_pos h (by norm_num))
        (div_nonneg ((walk_power_properties n (j + 2)).1 i).1 (by norm_num))

private theorem walk_pow_right (d j : ℕ) :
    0 < ((walk ^ d) (unitVector j) (j + d)).re := by
  induction d generalizing j with
  | zero => simp [unitVector_apply]
  | succ d ih =>
    apply walk_neighbor_step (k := j + 1) (Or.inl rfl)
    convert ih (j + 1) using 3
    omega

private theorem walk_pow_left (d i : ℕ) :
    0 < ((walk ^ d) (unitVector (i + d)) i).re := by
  induction d with
  | zero => simp [unitVector_apply]
  | succ d ih => exact walk_neighbor_step (k := i + d) (Or.inr rfl) ih

private theorem walk_irreducible (i j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 0 < (entry (walk ^ n) i j).re := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · refine ⟨j - i, by omega, ?_⟩
    have h := walk_pow_left (j - i) i
    rw [show i + (j - i) = j by omega] at h
    exact h
  · refine ⟨2, by omega, ?_⟩
    exact walk_neighbor_step (k := i + 1) (Or.inl rfl) (walk_pow_left 1 i)
  · refine ⟨i - j, by omega, ?_⟩
    have h := walk_pow_right (i - j) j
    rw [show j + (i - j) = i by omega] at h
    exact h

private theorem walk_entry_pos_iff (i j : ℕ) :
    0 < (entry walk i j).re ↔ i + 1 = j ∨ j + 1 = i := by
  change 0 < (walk (unitVector j) i).re ↔ _
  rw [walk_unitVector]
  cases j with
  | zero =>
    simp [walkColumn, unitVector_apply]
    split_ifs <;> simp_all [eq_comm]
  | succ j =>
    simp only [walkColumn, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(real_half_mul _ _).1, unitVector_apply, unitVector_apply]
    split_ifs <;> norm_num <;> omega

private theorem walk_pow_nnnorm (n : ℕ) : ‖walk ^ n‖₊ = 1 :=
  NNReal.eq (walk_pow_norm n)

private theorem walk_radius : operatorSpectralRadius walk = 1 := by
  unfold operatorSpectralRadius
  simp [walk_pow_nnnorm]

private theorem walk_essential_radius : essentialSpectralRadius walk = 1 := by
  apply le_antisymm
  · refine (iInf_le _ 0).trans ((iInf_le _ ⟨0, isCompactOperator_zero⟩).trans ?_)
    have h := walk_pow_nnnorm 1
    simp only [pow_one] at h
    simp [h]
  · rw [← not_lt]
    intro h
    rw [← walk_radius] at h
    obtain ⟨n, N, hn⟩ := (quasiCompact_iff_columns walk).mp h
    rw [walk_radius, one_pow, ← column_tail_norm] at hn
    let j := N + (n + 1)
    have htail : tailProjection N ((walk ^ (n + 1)) (unitVector j)) =
        (walk ^ (n + 1)) (unitVector j) := by
      apply lp.ext
      funext i
      rw [tail_apply]
      by_cases hi : N ≤ i
      · rw [if_pos hi]
      · rw [if_neg hi, (walk_power_properties (n + 1) j).2.2 i (by dsimp [j]; omega)]
    have hnorm : 1 ≤ ‖(tailProjection N).comp (walk ^ (n + 1))‖ := by
      have hj := norm_column ((tailProjection N).comp (walk ^ (n + 1))) j
      rw [ContinuousLinearMap.comp_apply, htail, walk_pow_column_norm] at hj
      exact hj
    rw [← ofReal_norm_as_nnnorm] at hn
    exact hn.not_ge (by simpa using ENNReal.ofReal_le_ofReal hnorm)

theorem OMA.solution : type_of% @OMA.S_mo_335301.main := by
  refine ⟨radius_eq_columns, quasiCompact_iff_columns, walk, ?_, walk_entry_pos_iff,
    walk_irreducible, walk_essential_radius, walk_radius⟩
  intro i j
  simpa only [entry, pow_one, unitVector] using (walk_power_properties 1 j).1 i

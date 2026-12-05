import OMAStatements.S_mo_221989

namespace MO221989

open MeasureTheory ENNReal

noncomputable def E : Set ℝ :=
  ⋃ k : ℕ, Set.Ioo (k : ℝ) (k + (2 : ℝ) ^ (-(k + 1 : ℤ)))

lemma measurableSet_E : MeasurableSet E :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma volume_E_le_one : volume E ≤ 1 := by
  have hsum : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1 : ℤ)))) = 1 := by
    have h1 : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1 : ℤ))) =
        (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ k := by
        rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_succ', mul_inv, inv_pow]
      rw [hpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [show (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = 2 by
      rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc
    volume E ≤ ∑' k : ℕ, volume (Set.Ioo (k : ℝ) (k + (2 : ℝ) ^ (-(k + 1 : ℤ)))) :=
      measure_iUnion_le _
    _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1 : ℤ))) := by
      congr 1; ext k; rw [Real.volume_Ioo, add_sub_cancel_left]
    _ = 1 := hsum

noncomputable def bumpCenter (k : ℕ) : ℝ :=
  (k : ℝ) + (2 : ℝ) ^ (-(k + 2 : ℤ))

noncomputable def bump (k : ℕ) : ContDiffBump (bumpCenter k) where
  rIn := (2 : ℝ) ^ (-(k + 3 : ℤ))
  rOut := (2 : ℝ) ^ (-(k + 2 : ℤ))
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr <;> norm_num

lemma support_bump (k : ℕ) :
    Function.support (bump k) = Set.Ioo (k : ℝ) (k + (2 : ℝ) ^ (-(k + 1 : ℤ))) := by
  rw [ContDiffBump.support_eq, Real.ball_eq_Ioo]
  have h1 : bumpCenter k - (2 : ℝ) ^ (-(k + 2 : ℤ)) = k := by
    simp [bumpCenter]
  have h2 : bumpCenter k + (2 : ℝ) ^ (-(k + 2 : ℤ)) = k + (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
    have hp : (2 : ℝ) ^ (-(k + 2 : ℤ)) + (2 : ℝ) ^ (-(k + 2 : ℤ)) =
        (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      rw [← two_mul, show (-(k + 1 : ℤ)) = 1 + (-(k + 2 : ℤ)) by ring,
        zpow_add₀ (by norm_num), zpow_one]
    unfold bumpCenter
    rw [add_assoc, hp]
  change Set.Ioo (bumpCenter k - (2 : ℝ) ^ (-(k + 2 : ℤ)))
      (bumpCenter k + (2 : ℝ) ^ (-(k + 2 : ℤ))) = _
  rw [h1, h2]

lemma support_bump_subset_E (k : ℕ) : Function.support (bump k) ⊆ E := by
  rw [support_bump]
  exact Set.subset_iUnion (fun j : ℕ => Set.Ioo (j : ℝ) (j + (2 : ℝ) ^ (-(j + 1 : ℤ)))) k

lemma bump_disjoint {j k : ℕ} (hjk : j ≠ k) {x y : ℝ}
    (hx : x ∈ Function.support (bump j)) (hy : y ∈ Function.support (bump k)) :
    1 / 2 ≤ |x - y| := by
  rw [support_bump] at hx hy
  have hle : ∀ m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) ≤ 1 / 2 := by
    intro m
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rcases lt_or_gt_of_ne hjk with h | h
  · have hjm : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    have hx' : x < (j : ℝ) + 1 / 2 := by linarith [hx.2, hle j]
    have hxy : (1 / 2 : ℝ) < y - x := by linarith [hy.1]
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact le_of_lt hxy
  · have hkm : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hy' : y < (k : ℝ) + 1 / 2 := by linarith [hy.2, hle k]
    have hxy : (1 / 2 : ℝ) < x - y := by linarith [hx.1]
    rw [abs_of_pos (by linarith)]
    exact le_of_lt hxy

lemma bump_at_center (j k : ℕ) : (bump k) (bumpCenter j) = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst h
    simp only [↓reduceIte]
    exact (bump k).one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt (bump k).rIn_pos))
  · simp only [h, ↓reduceIte]
    by_contra hne
    have hmem : bumpCenter j ∈ Function.support (bump k) := hne
    have hjmem : bumpCenter j ∈ Function.support (bump j) := by
      rw [Function.mem_support,
        (bump j).one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt (bump j).rIn_pos))]
      exact one_ne_zero
    have := bump_disjoint (Ne.symm h) hjmem hmem
    simp at this
    linarith

lemma bump_memLp (k : ℕ) : MemLp (bump k) 4 volume := by
  have hind : (bump k : ℝ → ℝ) = E.indicator (bump k) := by
    ext x
    by_cases hx : x ∈ E
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      by_contra hne
      exact hx (support_bump_subset_E k hne)
  refine ⟨(bump k).continuous.aestronglyMeasurable, ?_⟩
  rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_E]
  have hbd : ∀ᵐ x ∂(volume.restrict E), ‖(bump k) x‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (bump k).nonneg]
      exact (bump k).le_one
  refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound hbd) ?_
  rw [ENNReal.ofReal_one, mul_one, Measure.restrict_apply_univ]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt volume_E_le_one ENNReal.one_lt_top).ne

noncomputable def f0 (x : ℝ) : ℝ := ∑' k : ℕ, (bump k) x

lemma f0_eq_on_ball (x : ℝ) :
    (∀ y ∈ Metric.ball x (1 / 4), f0 y = 0) ∨
      ∃ k : ℕ, ∀ y ∈ Metric.ball x (1 / 4), f0 y = (bump k) y := by
  have hsingle : ∀ y, (∃ k, (bump k) y ≠ 0) → ∃! k, (bump k) y ≠ 0 := by
    rintro y ⟨k, hk⟩
    refine ⟨k, hk, fun j hj => ?_⟩
    by_contra hne
    have := bump_disjoint hne hj hk
    simp at this
    linarith
  have hf0_at : ∀ y k, (bump k) y ≠ 0 → f0 y = (bump k) y := by
    intro y k hk
    have huniq : ∀ j, j ≠ k → (bump j) y = 0 := by
      intro j hj
      by_contra hne
      exact hj ((hsingle y ⟨k, hk⟩).unique hne hk)
    simp only [f0]
    exact tsum_eq_single k huniq
  have hf0_zero : ∀ y, (∀ k, (bump k) y = 0) → f0 y = 0 := by
    intro y hy
    simp [f0, hy]
  by_cases h : ∃ y ∈ Metric.ball x (1 / 4), ∃ k, (bump k) y ≠ 0
  · rcases h with ⟨y₀, hy₀, k, hk⟩
    right
    refine ⟨k, fun y hy => ?_⟩
    by_cases hyk : (bump k) y = 0
    · rw [hyk]
      apply hf0_zero
      intro j
      by_cases hjk : j = k
      · exact hjk ▸ hyk
      · by_contra hne
        have hdist := bump_disjoint hjk hne hk
        have h1 : |y - x| < 1 / 4 := by simpa [Real.dist_eq] using hy
        have h2 : |y₀ - x| < 1 / 4 := by simpa [Real.dist_eq] using hy₀
        have h3 : |y - y₀| ≤ |y - x| + |y₀ - x| := by
          simpa [abs_sub_comm y₀ x] using abs_sub_le y x y₀
        linarith
    · exact hf0_at y k hyk
  · left
    push Not at h
    intro y hy
    exact hf0_zero y (h y hy)

lemma contDiff_f0 : ContDiff ℝ (⊤ : ℕ∞) f0 := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases f0_eq_on_ball x with h0 | ⟨k, hk⟩
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num)) h0
  · refine ((bump k).contDiff.contDiffAt).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds x (by norm_num)) hk

lemma support_f0_subset_E : Function.support f0 ⊆ E := by
  intro x hx
  by_contra hnot
  have hzero : ∀ k, (bump k) x = 0 := by
    intro k
    by_contra hne
    exact hnot (support_bump_subset_E k hne)
  exact hx (by simp [f0, hzero])

lemma f0_norm_le_one (x : ℝ) : ‖f0 x‖ ≤ 1 := by
  rcases f0_eq_on_ball x with h0 | ⟨k, hk⟩
  · rw [h0 x (Metric.mem_ball_self (by norm_num))]
    norm_num
  · rw [hk x (Metric.mem_ball_self (by norm_num)), Real.norm_of_nonneg (bump k).nonneg]
    exact (bump k).le_one

lemma memLp_f0 : MemLp f0 4 volume := by
  have hind : f0 = E.indicator f0 := by
    ext x
    by_cases hx : x ∈ E
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      by_contra hne
      exact hx (support_f0_subset_E hne)
  refine ⟨contDiff_f0.continuous.aestronglyMeasurable, ?_⟩
  rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_E]
  have hbd : ∀ᵐ x ∂(volume.restrict E), ‖f0 x‖ ≤ (1 : ℝ) :=
    ae_of_all _ f0_norm_le_one
  refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound hbd) ?_
  rw [ENNReal.ofReal_one, mul_one, Measure.restrict_apply_univ]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt volume_E_le_one ENNReal.one_lt_top).ne

lemma not_hasCompactSupport_f0 : ¬ HasCompactSupport f0 := by
  intro hcs
  rcases hcs.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have hf : f0 (bumpCenter k) = 1 := by
    simp only [f0]
    exact (tsum_eq_single k fun j hj => by rw [bump_at_center, if_neg hj]).trans
      (by rw [bump_at_center, if_pos rfl])
  have hmem : bumpCenter k ∈ tsupport f0 :=
    subset_tsupport f0 (by simp [hf])
  have hle := hR hmem
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
  have hpos : (k : ℝ) < bumpCenter k := by
    simp only [bumpCenter, lt_add_iff_pos_right]
    positivity
  linarith [le_abs_self (bumpCenter k)]

noncomputable def X : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ MemLp f 4 volume ∧ Function.support f ⊆ E}
  zero_mem' := ⟨contDiff_const, MemLp.zero, by simp⟩
  add_mem' hf hg :=
    ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      Set.Subset.trans (Function.support_add _ _) (Set.union_subset hf.2.2 hg.2.2)⟩
  smul_mem' c f hf :=
    ⟨hf.1.const_smul c, hf.2.1.const_smul c,
      Set.Subset.trans (Function.support_const_smul_subset c f) hf.2.2⟩

end MO221989

open MeasureTheory ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_221989.main := by
  refine ⟨MO221989.X, 1, one_pos, ?_, fun f hf => hf.1, ⟨MO221989.f0, ?_, MO221989.not_hasCompactSupport_f0⟩, ?_⟩
  · intro hfin
    let n := Module.finrank ℝ MO221989.X + 1
    let v : Fin n → MO221989.X := fun i =>
      ⟨MO221989.bump i.1, (MO221989.bump i.1).contDiff, MO221989.bump_memLp i.1,
        MO221989.support_bump_subset_E i.1⟩
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hev := congr_fun (congr_arg Subtype.val hc) (MO221989.bumpCenter j.1)
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
        MO221989.bump_at_center, Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hev
      exact hev
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  · exact ⟨MO221989.contDiff_f0, MO221989.memLp_f0, MO221989.support_f0_subset_E⟩
  · intro f hf
    have hind : f = MO221989.E.indicator f := by
      ext x
      by_cases hx : x ∈ MO221989.E
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        by_contra hne
        exact hx (hf.2.2 hne)
    have h4 : eLpNorm f 4 (volume.restrict MO221989.E) = eLpNorm f 4 volume := by
      conv_rhs => rw [hind]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict MO221989.measurableSet_E]
    have h2 : eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict MO221989.E) := by
      conv_lhs => rw [hind]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict MO221989.measurableSet_E]
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4)
      (by norm_num) hf.1.continuous.aestronglyMeasurable
      (μ := volume.restrict MO221989.E)
    have hpow : (volume.restrict MO221989.E Set.univ) ^
        (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) ≤ 1 := by
      rw [Measure.restrict_apply_univ]
      have hvol := MO221989.volume_E_le_one
      have hexp : (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal := by norm_num
      calc
        (volume MO221989.E) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)
            ≤ (1 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) :=
          ENNReal.rpow_le_rpow hvol hexp
        _ = 1 := ENNReal.one_rpow _
    have hle : eLpNorm f 2 volume ≤ eLpNorm f 4 volume := by
      rw [h2, ← h4]
      calc
        eLpNorm f 2 (volume.restrict MO221989.E)
            ≤ eLpNorm f 4 (volume.restrict MO221989.E) *
                (volume.restrict MO221989.E Set.univ) ^
                  (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) := hholder
        _ ≤ eLpNorm f 4 (volume.restrict MO221989.E) * 1 := by gcongr
        _ = eLpNorm f 4 (volume.restrict MO221989.E) := mul_one _
    refine ⟨⟨hf.1.continuous.aestronglyMeasurable, lt_of_le_of_lt hle hf.2.1.eLpNorm_lt_top⟩,
      hf.2.1, ?_⟩
    rw [one_mul]
    exact ENNReal.toReal_mono hf.2.1.eLpNorm_lt_top.ne hle

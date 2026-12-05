import OMAStatements.S_mo_419328
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Topology

namespace MO419328

lemma ico_measure_ne_top (a b : ℝ) : (volume : Measure ℝ) (Set.Ico a b) ≠ ⊤ := by
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

noncomputable def e (k : ℤ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_Ico (ico_measure_ne_top (k : ℝ) ((k : ℝ) + 1)) (1 : ℝ)

lemma shift_e (k m : ℤ) : OMA.S_mo_419328.shift k (e m) = e (m + k) := by
  have hset : (fun x : ℝ => x - (k : ℝ)) ⁻¹' Set.Ico (m : ℝ) ((m : ℝ) + 1) =
      Set.Ico ((m + k : ℤ) : ℝ) (((m + k : ℤ) : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, Int.cast_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [OMA.S_mo_419328.shift, e, Lp.indicatorConstLp_compMeasurePreserving]
  ext1
  refine indicatorConstLp_coeFn.trans ?_
  rw [hset]
  exact indicatorConstLp_coeFn.symm

lemma inner_e (i j : ℤ) :
    @inner ℝ (Lp ℝ 2 (volume : Measure ℝ)) _ (e i) (e j) = if i = j then 1 else 0 := by
  rw [e, e, L2.inner_indicatorConstLp_one,
    setIntegral_indicatorConstLp measurableSet_Ico measurableSet_Ico]
  simp only [smul_eq_mul, mul_one]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Set.inter_self, measureReal_def, Real.volume_Ico]
    simp
  · rw [if_neg hij]
    have hdisj : Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ Set.Ico (i : ℝ) ((i : ℝ) + 1) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (j : ℝ) ≥ (i : ℝ) + 1 := by exact_mod_cast Int.add_one_le_of_lt hlt
        linarith
      · have : (i : ℝ) ≥ (j : ℝ) + 1 := by exact_mod_cast Int.add_one_le_of_lt hgt
        linarith
    rw [hdisj, measureReal_empty]

lemma orthonormal_e : Orthonormal ℝ e :=
  orthonormal_iff_ite.mpr inner_e

lemma orthonormal_e_succ : Orthonormal ℝ (fun k : ℤ => e (k + 1)) :=
  orthonormal_iff_ite.mpr fun i j => by
    rw [inner_e]
    by_cases h : i = j
    · simp [h]
    · simp [h, show i + 1 ≠ j + 1 by omega]

lemma summable_smul_of_orthonormal {v : ℤ → Lp ℝ 2 (volume : Measure ℝ)}
    (hv : Orthonormal ℝ v) {c : ℤ → ℝ} (hc : Summable (fun k => c k ^ 2)) :
    Summable (fun k => c k • v k) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hc) (ε ^ 2) hε2
  refine ⟨s, fun t ht => ?_⟩
  have hnorm2 : ‖∑ k ∈ t, c k • v k‖ ^ 2 = ∑ k ∈ t, c k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sq]
  have hsum_nonneg : 0 ≤ ∑ k ∈ t, c k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlt : ∑ k ∈ t, c k ^ 2 < ε ^ 2 := by
    have := hs t ht
    rwa [Real.norm_of_nonneg hsum_nonneg] at this
  nlinarith [norm_nonneg (∑ k ∈ t, c k • v k)]

lemma shift_phi (k : ℤ) : OMA.S_mo_419328.shift k (e 0 - e 1) = e k - e (k + 1) := by
  rw [OMA.S_mo_419328.shift, map_sub]
  change OMA.S_mo_419328.shift k (e 0) - OMA.S_mo_419328.shift k (e 1) = e k - e (k + 1)
  rw [shift_e, shift_e, zero_add, add_comm 1 k]

lemma tendsto_approx (φ : Lp ℝ 2 (volume : Measure ℝ)) (hφ : φ = e 0 - e 1) :
    Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
        (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) • OMA.S_mo_419328.shift (k : ℤ) φ)
      atTop (nhds (e 0)) := by
  have hshift (k : ℤ) : OMA.S_mo_419328.shift k φ = e k - e (k + 1) := by
    rw [hφ]; exact shift_phi k
  have heq (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1),
        (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) • OMA.S_mo_419328.shift (k : ℤ) φ) - e 0 =
      - ∑ k ∈ Finset.range (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) • e ((k : ℤ) + 1) := by
    simp_rw [hshift, smul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ' (fun k => (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) • e (k : ℤ)) n]
    rw [Finset.sum_range_succ (fun k => (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) • e ((k : ℤ) + 1)) n]
    rw [Nat.cast_zero, zero_div, sub_zero, one_smul, Int.ofNat_zero]
    rw [Finset.sum_range_succ (fun k => (1 / ((n + 1 : ℕ) : ℝ)) • e ((k : ℤ) + 1)) n]
    have hsum_diff :
        (∑ k ∈ Finset.range n, (1 - ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • e ((k + 1 : ℕ) : ℤ)) -
          (∑ k ∈ Finset.range n, (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) • e ((k : ℤ) + 1)) =
        - ∑ k ∈ Finset.range n, (1 / ((n + 1 : ℕ) : ℝ)) • e ((k : ℤ) + 1) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [← sub_smul, ← neg_smul]
      congr 1
      ring
    have hlast : (1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := by
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    rw [hlast]
    push_cast at hsum_diff ⊢
    calc
      (∑ k ∈ Finset.range n, (1 - ((k : ℝ) + 1) / ((n : ℝ) + 1)) • e ((k : ℤ) + 1) + e 0) -
          (∑ k ∈ Finset.range n, (1 - (k : ℝ) / ((n : ℝ) + 1)) • e ((k : ℤ) + 1) +
            (1 / ((n : ℝ) + 1)) • e ((n : ℤ) + 1)) - e 0
        = ((∑ k ∈ Finset.range n, (1 - ((k : ℝ) + 1) / ((n : ℝ) + 1)) • e ((k : ℤ) + 1)) -
            (∑ k ∈ Finset.range n, (1 - (k : ℝ) / ((n : ℝ) + 1)) • e ((k : ℤ) + 1))) -
            (1 / ((n : ℝ) + 1)) • e ((n : ℤ) + 1) := by abel
      _ = (- ∑ k ∈ Finset.range n, (1 / ((n : ℝ) + 1)) • e ((k : ℤ) + 1)) -
            (1 / ((n : ℝ) + 1)) • e ((n : ℤ) + 1) := by
          rw [hsum_diff]
      _ = - (∑ k ∈ Finset.range n, (1 / ((n : ℝ) + 1)) • e ((k : ℤ) + 1) +
            (1 / ((n : ℝ) + 1)) • e ((n : ℤ) + 1)) := by abel
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (n : ℕ) :
      ‖(∑ k ∈ Finset.range (n + 1),
          (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) • OMA.S_mo_419328.shift (k : ℤ) φ) - e 0‖ =
        Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) := by
    rw [heq n, norm_neg]
    have horth_nat : Orthonormal ℝ (fun k : ℕ => e ((k : ℤ) + 1)) :=
      orthonormal_iff_ite.mpr fun i j => by
        rw [inner_e]
        by_cases h : i = j
        · simp [h]
        · simp [h, show (i : ℤ) + 1 ≠ (j : ℤ) + 1 by omega]
    have hsq : ‖∑ k ∈ Finset.range (n + 1),
        (1 / ((n + 1 : ℕ) : ℝ)) • e ((k : ℤ) + 1)‖ ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, horth_nat.inner_sum]
      simp only [conj_trivial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  simp_rw [hnorm]
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hinv

lemma e0_not_mem (φ : Lp ℝ 2 (volume : Measure ℝ)) (hφ : φ = e 0 - e 1) :
    e 0 ∉ OMA.S_mo_419328.shiftSeriesSpace φ := by
  rintro ⟨c, hc, hsum⟩
  have hshift (k : ℤ) : OMA.S_mo_419328.shift k φ = e k - e (k + 1) := by
    rw [hφ]; exact shift_phi k
  have hrel (m : ℤ) : c m - c (m - 1) = if m = 0 then 1 else 0 := by
    have hinner := hsum.mapL (innerSL ℝ (e m))
    have hfun : (fun k : ℤ => innerSL ℝ (e m) (c k • OMA.S_mo_419328.shift k φ)) =
        fun k : ℤ => if k = m then c m else if k = m - 1 then -c (m - 1) else 0 := by
      ext k
      rw [innerSL_apply_apply, hshift k, inner_smul_right, inner_sub_right, inner_e, inner_e]
      by_cases hkm : k = m
      · subst hkm
        rw [if_pos rfl, if_neg (show k ≠ k + 1 by omega), if_pos rfl, sub_zero, mul_one]
      · by_cases hkm1 : k = m - 1
        · subst hkm1
          rw [if_neg (show m ≠ m - 1 by omega), if_pos (show m = m - 1 + 1 by omega),
            if_neg hkm, if_pos rfl]
          ring
        · rw [if_neg (Ne.symm hkm), if_neg (show m ≠ k + 1 by omega), if_neg hkm, if_neg hkm1]
          ring
    rw [hfun] at hinner
    have hs : HasSum (fun k : ℤ => if k = m then c m else if k = m - 1 then -c (m - 1) else 0)
        (c m - c (m - 1)) := by
      have hfin : (∑ k ∈ ({m, m - 1} : Finset ℤ),
          (if k = m then c m else if k = m - 1 then -c (m - 1) else 0)) = c m - c (m - 1) := by
        rw [Finset.sum_pair (show m ≠ m - 1 by omega), if_pos rfl,
          if_neg (show m - 1 ≠ m by omega), if_pos rfl]
        ring
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero (fun k hk => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [if_neg hk.1, if_neg hk.2]
    have heq := hinner.unique hs
    rw [innerSL_apply_apply, inner_e] at heq
    exact heq.symm
  have hneg : ∀ n : ℕ, c (-1 - (n : ℤ)) = c (-1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : c (-1 - (n : ℤ)) - c (-1 - ((n + 1 : ℕ) : ℤ)) = 0 := by
        have h := hrel (-1 - (n : ℤ))
        rw [if_neg (show (-1 - (n : ℤ)) ≠ 0 by omega)] at h
        have hid : (-1 - (n : ℤ)) - 1 = -1 - ((n + 1 : ℕ) : ℤ) := by
          push_cast
          omega
        rwa [hid] at h
      linarith
  have hc_neg : Summable (fun n : ℕ => c (-1 - (n : ℤ)) ^ 2) :=
    hc.comp_injective (fun a b hab => by omega)
  have htend_neg : Tendsto (fun n : ℕ => c (-1 - (n : ℤ)) ^ 2) atTop (nhds 0) := by
    simpa only [Nat.cofinite_eq_atTop] using hc_neg.tendsto_cofinite_zero
  have hcm1_sq : c (-1) ^ 2 = 0 := by
    have hconst : Tendsto (fun _ : ℕ => c (-1) ^ 2) atTop (nhds 0) := by
      simpa only [hneg] using htend_neg
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hcm1 : c (-1) = 0 := sq_eq_zero_iff.mp hcm1_sq
  have hc0 : c 0 = 1 := by
    have h0 := hrel 0
    rw [zero_sub, if_pos rfl] at h0
    linarith
  have hpos : ∀ n : ℕ, c (n : ℤ) = 1 := by
    intro n
    induction n with
    | zero => simpa using hc0
    | succ n ih =>
      have h := hrel ((n : ℤ) + 1)
      have hne : (n : ℤ) + 1 ≠ 0 := by omega
      rw [if_neg hne] at h
      have hsub : ((n : ℤ) + 1) - 1 = (n : ℤ) := by omega
      rw [hsub, ih] at h
      push_cast
      linarith
  have hc_pos : Summable (fun n : ℕ => c (n : ℤ) ^ 2) :=
    hc.comp_injective (fun a b hab => by omega)
  have htend_pos : Tendsto (fun n : ℕ => c (n : ℤ) ^ 2) atTop (nhds 0) := by
    simpa only [Nat.cofinite_eq_atTop] using hc_pos.tendsto_cofinite_zero
  have h10 : (1 : ℝ) = 0 := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 0) := by
      simpa only [hpos, one_pow] using htend_pos
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at h10

end MO419328

theorem OMA.solution : type_of% @OMA.S_mo_419328.main := by
  let φ : Lp ℝ 2 (volume : Measure ℝ) := MO419328.e 0 - MO419328.e 1
  have hnot : MO419328.e 0 ∉ OMA.S_mo_419328.shiftSeriesSpace φ :=
    MO419328.e0_not_mem φ rfl
  have he0_mem_span : MO419328.e 0 ∈ (OMA.S_mo_419328.shiftClosedSpan φ : Set _) := by
    rw [OMA.S_mo_419328.shiftClosedSpan]
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (MO419328.tendsto_approx φ rfl) ?_
    filter_upwards with n
    refine Submodule.le_topologicalClosure _ ?_
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℤ), rfl⟩)
  have he0_mem_cl : MO419328.e 0 ∈ closure (OMA.S_mo_419328.shiftSeriesSpace φ) := by
    refine mem_closure_of_tendsto (MO419328.tendsto_approx φ rfl) ?_
    filter_upwards with n
    let s : Finset ℤ := (Finset.range (n + 1)).image Int.ofNat
    let c : ℤ → ℝ := fun k =>
      if k ∈ s then 1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ) else 0
    refine ⟨c, ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := s) fun k hk => ?_
      simp [c, hk]
    · have hsum_eq :
          (∑ k ∈ s, c k • OMA.S_mo_419328.shift k φ) =
          ∑ k ∈ Finset.range (n + 1),
            (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) • OMA.S_mo_419328.shift (k : ℤ) φ := by
        rw [Finset.sum_image (fun a _ b _ hab => Int.ofNat.inj hab)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmem : (k : ℤ) ∈ s := Finset.mem_image_of_mem Int.ofNat hk
        simp [c, hmem]
      rw [← hsum_eq]
      refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
      simp [c, hk]
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro c hc
    have h1 := MO419328.summable_smul_of_orthonormal MO419328.orthonormal_e hc
    have h2 := MO419328.summable_smul_of_orthonormal MO419328.orthonormal_e_succ hc
    have hfun : (fun k : ℤ => c k • OMA.S_mo_419328.shift k φ) =
        (fun k : ℤ => c k • MO419328.e k - c k • MO419328.e (k + 1)) := by
      ext1 k
      have hk : OMA.S_mo_419328.shift k φ = MO419328.e k - MO419328.e (k + 1) :=
        MO419328.shift_phi k
      rw [hk, smul_sub]
    rw [hfun]
    exact h1.sub h2
  · intro hclosed
    rw [hclosed.closure_eq] at he0_mem_cl
    exact hnot he0_mem_cl
  · intro heq
    rw [heq] at hnot
    exact hnot he0_mem_span

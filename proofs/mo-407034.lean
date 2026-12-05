import OMAStatements.S_mo_407034
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

namespace OMA.Proof_mo_407034

open OMA.S_mo_407034 MeasureTheory Filter

private noncomputable def cSeq (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((k : ℝ) ^ (2 / 3 : ℝ))⁻¹

private noncomputable def aSeq (n : ℤ) : ℝ :=
  if 0 ≤ n then cSeq n.toNat else 0

private noncomputable def fFun (x : ℝ) : ℝ :=
  if 1 ≤ x then cSeq ⌊x⌋₊ else 0

private lemma cSeq_nonneg (k : ℕ) : 0 ≤ cSeq k := by
  dsimp [cSeq]
  split_ifs <;> positivity

private lemma cSeq_antitone {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : cSeq k ≤ cSeq j := by
  dsimp [cSeq]
  rw [if_neg (by omega), if_neg (by omega)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hjk) (by norm_num))

private lemma cSeq_cube_pow (M : ℕ) (hM : 1 ≤ M) :
    cSeq (M ^ 3) = ((M : ℝ) ^ 2)⁻¹ := by
  dsimp [cSeq]
  rw [if_neg (by positivity)]
  congr 1
  push_cast
  rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul (by positivity)]
  norm_num [Real.rpow_ofNat]

private lemma summable_cSeq_sq : Summable (fun k : ℕ => (cSeq k) ^ 2) := by
  have hbound : Summable (fun k : ℕ => ((k : ℝ) ^ (4 / 3 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine hbound.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
  dsimp [cSeq]
  split_ifs with hk
  · subst hk; norm_num
  · rw [inv_pow, ← Real.rpow_natCast ((k : ℝ) ^ (2 / 3 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num

private lemma summable_aSeq_sq : Summable (fun n : ℤ => (aSeq n) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa [aSeq] using summable_cSeq_sq
  · have h0 : ∀ n : ℕ, (aSeq (-(n : ℤ))) ^ 2 = if n = 0 then (cSeq 0) ^ 2 else 0 := by
      intro n
      rcases n with _ | n
      · simp [aSeq]
      · have hn : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
        dsimp [aSeq]
        rw [if_neg hn, zero_pow (by decide : 2 ≠ 0)]
    have hs : Summable (fun n : ℕ => if n = 0 then (cSeq 0) ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => if_neg (Finset.mem_singleton.not.mp hn))
    simpa [h0] using hs

private lemma memLp_fFun : MemLp fFun 2 (volume : Measure ℝ) := by
  have hfl_meas : Measurable (fun x : ℝ => ⌊x⌋₊) :=
    Monotone.measurable (fun _ _ h => Nat.floor_mono h)
  have hc_meas : Measurable cSeq := measurable_from_top
  have hmeas : Measurable fFun :=
    Measurable.ite measurableSet_Ici (hc_meas.comp hfl_meas) measurable_const
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  let g : ℕ → ℝ → ENNReal := fun k x =>
    (Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)).indicator
      (fun _ => ENNReal.ofReal ((cSeq (k + 1)) ^ 2)) x
  have hle : ∀ x : ℝ, ‖fFun x‖ₑ ^ (2 : ℝ) ≤ ∑' k : ℕ, g k x := by
    intro x
    by_cases hx : 1 ≤ x
    · have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
      let k := ⌊x⌋₊ - 1
      have hk1 : k + 1 = ⌊x⌋₊ := Nat.sub_add_cancel hfl
      have hx_mem : x ∈ Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
        refine ⟨?_, ?_⟩
        · rw [hk1]; exact Nat.floor_le (by linarith)
        · rw [show k + 2 = ⌊x⌋₊ + 1 by omega]; push_cast; exact Nat.lt_floor_add_one x
      have hg_val : g k x = ‖fFun x‖ₑ ^ (2 : ℝ) := by
        dsimp [g]
        rw [Set.indicator_of_mem hx_mem]
        simp only [fFun, if_pos hx, hk1]
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (cSeq_nonneg _), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (cSeq_nonneg _) 2]
      rw [← hg_val]
      exact ENNReal.le_tsum k
    · simp [fFun, hx]
  have hmeas_g : ∀ k : ℕ, Measurable (g k) := fun k =>
    measurable_const.indicator measurableSet_Ico
  have hint_le : ∫⁻ x, ‖fFun x‖ₑ ^ (2 : ℝ) ∂volume ≤
      ∑' k : ℕ, ENNReal.ofReal ((cSeq (k + 1)) ^ 2) := by
    calc ∫⁻ x, ‖fFun x‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ x, ∑' k : ℕ, g k x ∂volume := lintegral_mono hle
      _ = ∑' k : ℕ, ∫⁻ x, g k x ∂volume := lintegral_tsum fun k => (hmeas_g k).aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal ((cSeq (k + 1)) ^ 2) := by
          refine tsum_congr fun k => ?_
          dsimp [g]
          rw [lintegral_indicator measurableSet_Ico, lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
          have hsub : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [hsub, ENNReal.ofReal_one, mul_one]
  have hsum_succ : Summable (fun k : ℕ => (cSeq (k + 1)) ^ 2) :=
    summable_cSeq_sq.comp_injective Nat.succ_injective
  have hfin : ∑' k : ℕ, ENNReal.ofReal ((cSeq (k + 1)) ^ 2) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hsum_succ]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt hint_le hfin

private lemma coeFn_sum_Lp (s : Finset ℤ)
    (F : ℤ → Lp ℝ 2 (volume : Measure ℝ)) :
    (↑(∑ n ∈ s, F n) : ℝ → ℝ) =ᵐ[volume] fun x => ∑ n ∈ s, (F n : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (F a) (∑ n ∈ s, F n)
    filter_upwards [hadd, ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma disproof_proof : ¬ (type_of% @OMA.S_mo_407034.main) := by
  intro hmain
  let f : Lp ℝ 2 (volume : Measure ℝ) := memLp_fFun.toLp fFun
  obtain ⟨g, hg⟩ := hmain f aSeq summable_aSeq_sq
  have hbound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n • translateLp n f‖ ≤ ‖g‖ + 1 := by
    have ht := Metric.tendsto_atTop.mp hg.norm 1 zero_lt_one
    obtain ⟨N₀, hN₀⟩ := ht
    refine ⟨N₀, fun N hN => ?_⟩
    have hd := hN₀ N hN
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨N₀, hN₀⟩ := hbound
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (N₀ : ℝ) 1) (16 * (‖g‖ + 1) ^ 2))
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    exact_mod_cast this.le
  have hMN₀ : N₀ ≤ M := by
    have : (N₀ : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    exact_mod_cast this.le
  have hMg : 16 * (‖g‖ + 1) ^ 2 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  let N : ℕ := M ^ 3
  have hN_ge : N₀ ≤ N := le_trans hMN₀ (Nat.le_self_pow (by decide : 3 ≠ 0) M)
  have hnorm_le := hN₀ N hN_ge
  let SN : Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n • translateLp n f
  let F_N : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 N, cSeq n * fFun (x - (n : ℝ))
  have hf_ae : (f : ℝ → ℝ) =ᵐ[volume] fFun := memLp_fFun.coeFn_toLp
  have htrans_ae : ∀ n : ℤ,
      (translateLp n f : ℝ → ℝ) =ᵐ[volume] fun x : ℝ => fFun (x - (n : ℝ)) := by
    intro n
    have h1 := ((Lp.memLp f).comp_measurePreserving
      (measurePreserving_sub_right volume (n : ℝ))).coeFn_toLp
    have h2 : (fun x : ℝ => (f : ℝ → ℝ) (x - (n : ℝ))) =ᵐ[volume]
        fun x : ℝ => fFun (x - (n : ℝ)) :=
      (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving.ae_eq_comp hf_ae
    exact h1.trans h2
  have hSN_ae : (SN : ℝ → ℝ) =ᵐ[volume] F_N := by
    have hsum_ae := coeFn_sum_Lp (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n => aSeq n • translateLp n f)
    have hterm_ae : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (↑(aSeq n • translateLp n f) : ℝ → ℝ) =ᵐ[volume]
          fun x => aSeq n * fFun (x - (n : ℝ)) := by
      intro n _
      filter_upwards [Lp.coeFn_smul (aSeq n) (translateLp n f), htrans_ae n] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    have hfin_ae : ∀ᵐ x ∂volume, ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (↑(aSeq n • translateLp n f) : ℝ → ℝ) x = aSeq n * fFun (x - (n : ℝ)) :=
      (ae_ball_iff (Finset.finite_toSet _).countable).mpr hterm_ae
    filter_upwards [hsum_ae, hfin_ae] with x hxs hxt
    rw [hxs, Finset.sum_congr rfl hxt]
    have hsplit : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n * fFun (x - (n : ℝ)) =
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), aSeq n * fFun (x - (n : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot
      have hle0 : n ≤ 0 := by omega
      rcases lt_or_eq_of_le hle0 with hlt | rfl
      · have hnot0 : ¬ (0 : ℤ) ≤ n := by omega
        simp [aSeq, hnot0]
      · simp [aSeq, cSeq]
    rw [hsplit]
    dsimp [F_N]
    symm
    refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; exact_mod_cast h
    · intro z hz
      simp only [Finset.mem_Icc] at hz
      refine ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      simp [aSeq, hn0]
  let A : Set ℝ := ⋃ m ∈ Finset.Icc (N + 1) (2 * N), Set.Ico ((m : ℝ)) ((m : ℝ) + 1)
  have hA_meas : MeasurableSet A :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hdisj : (Finset.Icc (N + 1) (2 * N) : Set ℕ).PairwiseDisjoint
      (fun m : ℕ => Set.Ico ((m : ℝ)) ((m : ℝ) + 1)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : ⌊x⌋₊ = m₁ :=
      Nat.floor_eq_iff (by have : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _; linarith [hx1.1]) |>.mpr hx1
    have h2 : ⌊x⌋₊ = m₂ :=
      Nat.floor_eq_iff (by have : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _; linarith [hx2.1]) |>.mpr hx2
    exact hne (h1.symm.trans h2)
  have hvolA : volume A = (N : ENNReal) := by
    dsimp [A]
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
    have h1 : ∀ m ∈ Finset.Icc (N + 1) (2 * N), volume (Set.Ico (m : ℝ) ((m : ℝ) + 1)) = 1 := by
      intro m _
      rw [Real.volume_Ico]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : 2 * N + 1 - (N + 1) = N := by omega
    rw [hcard]
  have hF_lb : ∀ x ∈ A, (1 : ℝ) / (4 * (M : ℝ)) ≤ F_N x := by
    intro x hx
    simp only [A, Set.mem_iUnion, Finset.mem_Icc] at hx
    rcases hx with ⟨m, hm, hxm⟩
    have hterm_lb : ∀ n ∈ Finset.Icc 1 N,
        ((M : ℝ) ^ 2)⁻¹ * (((2 * M : ℕ) : ℝ) ^ 2)⁻¹ ≤ cSeq n * fFun (x - (n : ℝ)) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hx_sub : (x - (n : ℝ)) ∈ Set.Ico ((m - n : ℕ) : ℝ) (((m - n : ℕ) : ℝ) + 1) := by
        have hm_sub : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hm_sub]
        exact ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
      have hfl : ⌊x - (n : ℝ)⌋₊ = m - n :=
        (Nat.floor_eq_iff (by have : ((m - n : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _; linarith [hx_sub.1])).mpr hx_sub
      have h1sub : (1 : ℝ) ≤ x - (n : ℝ) := by
        have hmn1 : 1 ≤ m - n := by omega
        have : (1 : ℝ) ≤ ((m - n : ℕ) : ℝ) := Nat.one_le_cast.mpr hmn1
        linarith [hx_sub.1]
      have hf_val : fFun (x - (n : ℝ)) = cSeq (m - n) := by
        simp [fFun, h1sub, hfl]
      rw [hf_val]
      have hcn : cSeq (M ^ 3) ≤ cSeq n := cSeq_antitone hn.1 hn.2
      have hmn_le : m - n ≤ (2 * M) ^ 3 := by
        have : m - n ≤ 2 * M ^ 3 := by omega
        have : 2 * M ^ 3 ≤ (2 * M) ^ 3 := by ring_nf; nlinarith
        omega
      have hcmn : cSeq ((2 * M) ^ 3) ≤ cSeq (m - n) := cSeq_antitone (by omega) hmn_le
      rw [cSeq_cube_pow M hM1] at hcn
      rw [cSeq_cube_pow (2 * M) (by omega)] at hcmn
      exact mul_le_mul hcn hcmn (by positivity) (cSeq_nonneg _)
    have hsum_ge : ∑ _n ∈ Finset.Icc 1 N, ((M : ℝ) ^ 2)⁻¹ * (((2 * M : ℕ) : ℝ) ^ 2)⁻¹ ≤ F_N x :=
      Finset.sum_le_sum hterm_lb
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul] at hsum_ge
    have heq_lb : (N : ℝ) * (((M : ℝ) ^ 2)⁻¹ * (((2 * M : ℕ) : ℝ) ^ 2)⁻¹) = 1 / (4 * (M : ℝ)) := by
      dsimp [N]
      push_cast
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    linarith
  have hind_le : ∀ x : ℝ,
      ‖A.indicator (fun _ => (1 : ℝ) / (4 * (M : ℝ))) x‖ ≤ F_N x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
      exact hF_lb x hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact Finset.sum_nonneg fun n _ => mul_nonneg (cSeq_nonneg _) (by
        dsimp [fFun]; split_ifs <;> [exact cSeq_nonneg _; exact le_rfl])
  have hel_le : eLpNorm (A.indicator (fun _ => (1 : ℝ) / (4 * (M : ℝ)))) 2 volume ≤
      eLpNorm F_N 2 volume :=
    eLpNorm_mono_real hind_le
  rw [eLpNorm_indicator_const hA_meas (by norm_num) (by norm_num), hvolA] at hel_le
  have hnorm_eq : (eLpNorm F_N 2 volume).toReal = ‖SN‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hSN_ae]
  have hel_fin : eLpNorm F_N 2 volume ≠ ⊤ := by
    rw [← eLpNorm_congr_ae hSN_ae]
    exact (Lp.memLp SN).eLpNorm_ne_top
  have hleft_eq : (‖(1 : ℝ) / (4 * (M : ℝ))‖ₑ * (N : ENNReal) ^ (1 / (2 : ENNReal).toReal)).toReal =
      (1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ) := by
    rw [ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    simp only [ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
      Real.sqrt_eq_rpow]
  have hreal_le : (1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ) ≤ ‖SN‖ := by
    rw [← hleft_eq, ← hnorm_eq]
    exact ENNReal.toReal_mono hel_fin hel_le
  have hsq_le : ((1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ)) ^ 2 ≤ ‖SN‖ ^ 2 :=
    sq_le_sq' (by linarith [show 0 ≤ (1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ) by positivity, norm_nonneg SN]) hreal_le
  have hsq_eq : ((1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ)) ^ 2 = (M : ℝ) / 16 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    dsimp [N]
    push_cast
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  have hnorm_sq : ‖SN‖ ^ 2 ≤ (‖g‖ + 1) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg SN, norm_nonneg g]) hnorm_le
  linarith

end OMA.Proof_mo_407034

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407034.main) :=
  OMA.Proof_mo_407034.disproof_proof

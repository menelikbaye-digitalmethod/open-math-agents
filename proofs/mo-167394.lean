import OMAStatements.S_mo_167394

open MeasureTheory

namespace MO167394

noncomputable abbrev L2 := Lp ℝ 2 (volume : Measure ℝ)

noncomputable def k (p : ℝ × ℝ) : ℝ :=
  Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ)) p.2

lemma k_measurable : Measurable k :=
  (measurable_const.indicator measurableSet_Ico).comp measurable_snd

noncomputable def indIco (a b : ℝ) : L2 :=
  indicatorConstLp 2 (s := Set.Ico a b) measurableSet_Ico
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℝ)

lemma indIco_coeFn (a b : ℝ) :
    (indIco a b : ℝ → ℝ) =ᵐ[volume] Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

lemma indIco_integrable (a b : ℝ) : Integrable (indIco a b : ℝ → ℝ) volume := by
  have h : Integrable (Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  exact h.congr (indIco_coeFn a b).symm

lemma indIco_integral (a b : ℝ) (hab : a ≤ b) : ∫ x, (indIco a b : ℝ → ℝ) x = b - a := by
  rw [integral_congr_ae (indIco_coeFn a b), integral_indicator_const _ measurableSet_Ico,
    Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul, mul_one]

lemma norm_indIco (a b : ℝ) (hab : a ≤ b) : ‖indIco a b‖ = Real.sqrt (b - a) := by
  rw [indIco, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

noncomputable def shiftedStep (c : ℝ) : Submodule ℝ L2 :=
  Submodule.span ℝ {f : L2 | ∃ q r : ℚ, f = indIco ((q : ℝ) + c) ((r : ℝ) + c)}

lemma shiftedStep_integrable (c : ℝ) {f : L2} (hf : f ∈ shiftedStep c) :
    Integrable (f : ℝ → ℝ) volume := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨q, r, rfl⟩
    exact indIco_integrable _ _
  | zero =>
    exact (integrable_zero ℝ ℝ volume).congr (Lp.coeFn_zero ℝ 2 volume).symm
  | add x y _ _ ihx ihy =>
    exact (ihx.add ihy).congr (Lp.coeFn_add x y).symm
  | smul a x _ ihx =>
    exact (ihx.smul a).congr (Lp.coeFn_smul a x).symm

noncomputable def S₀ : Submodule ℝ L2 := shiftedStep 0

noncomputable def S₂ : Submodule ℝ L2 := shiftedStep (Real.sqrt 2)

noncomputable def S₁ : Submodule ℝ L2 where
  carrier := {f : L2 | f ∈ S₀ ∧ ∫ x, (f : ℝ → ℝ) x = 0}
  add_mem' {x y} hx hy := by
    refine ⟨S₀.add_mem hx.1 hy.1, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_add x y)]
    change ∫ z, ((x : ℝ → ℝ) z + (y : ℝ → ℝ) z) = 0
    rw [integral_add (shiftedStep_integrable 0 hx.1) (shiftedStep_integrable 0 hy.1),
      hx.2, hy.2, add_zero]
  zero_mem' := by
    refine ⟨S₀.zero_mem, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 volume)]
    exact integral_zero ℝ ℝ
  smul_mem' a {x} hx := by
    refine ⟨S₀.smul_mem a hx.1, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_smul a x)]
    change ∫ z, a • (x : ℝ → ℝ) z = 0
    rw [integral_smul, hx.2, smul_zero]

private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (u : ι → L2) :
    ((∑ i ∈ s, u i : L2) : ℝ → ℝ) =ᵐ[volume] fun x => ∑ i ∈ s, (u i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx
    rw [hx]
    simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ t, u i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert hat]

lemma dense_shiftedStep (c : ℝ) : Dense (shiftedStep c : Set L2) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  rcases MemLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
      (Lp.memLp f) hε2 with ⟨g, hg_supp, hg_dist, hg_cont, hg_lp⟩
  have hfg : ‖f - hg_lp.toLp g‖ ≤ ε / 2 := by
    rw [Lp.norm_def]
    have hcoe : ((f - hg_lp.toLp g : L2) : ℝ → ℝ) =ᵐ[volume] (f : ℝ → ℝ) - g := by
      filter_upwards [Lp.coeFn_sub f (hg_lp.toLp g), hg_lp.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
      rfl
    rw [eLpNorm_congr_ae hcoe]
    calc (eLpNorm ((f : ℝ → ℝ) - g) 2 volume).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
      _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
  have hbdd : Bornology.IsBounded (tsupport g) := hg_supp.isBounded
  rcases hbdd.subset_closedBall c with ⟨R, hR⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max R 0)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right R 0) hM
    exact Nat.cast_pos.mp this
  have hg_zero_out : ∀ x : ℝ, x ∉ Set.Ico (-(M : ℝ) + c) ((M : ℝ) + c) → g x = 0 := by
    intro x hx
    by_contra hgx
    have hx_mem : x ∈ tsupport g := subset_tsupport g hgx
    have hx_ball : dist x c ≤ R := Metric.mem_closedBall.mp (hR hx_mem)
    rw [Real.dist_eq, abs_le] at hx_ball
    have hRM : R < (M : ℝ) := lt_of_le_of_lt (le_max_left R 0) hM
    exact hx ⟨by linarith, by linarith⟩
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  set η : ℝ := (ε / 2) / Real.sqrt (2 * (M : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  rcases Metric.uniformContinuous_iff.mp huc η hη_pos with ⟨δ, hδ_pos, hδ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
    exact Nat.cast_pos.mp this
  have hN_inv : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  let K : ℕ := 2 * M * N
  let qLeft : Fin K → ℚ := fun k => (-(M : ℚ) * (N : ℚ) + (k.1 : ℚ)) / (N : ℚ)
  let qRight : Fin K → ℚ := fun k => (-(M : ℚ) * (N : ℚ) + ((k.1 + 1 : ℕ) : ℚ)) / (N : ℚ)
  let a : Fin K → ℝ := fun k => (qLeft k : ℝ) + c
  let b : Fin K → ℝ := fun k => (qRight k : ℝ) + c
  let s : L2 := ∑ k : Fin K, g (a k) • indIco (a k) (b k)
  have hs_mem : s ∈ shiftedStep c := by
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨qLeft k, qRight k, rfl⟩
  let sFun : ℝ → ℝ := fun x =>
    ∑ k : Fin K, Set.indicator (Set.Ico (a k) (b k)) (fun _ => g (a k)) x
  have hs_coe : (s : ℝ → ℝ) =ᵐ[volume] sFun := by
    have h1 := coeFn_finset_sum Finset.univ (fun k : Fin K => g (a k) • indIco (a k) (b k))
    have h2 : ∀ k : Fin K,
        ((g (a k) • indIco (a k) (b k) : L2) : ℝ → ℝ) =ᵐ[volume]
        Set.indicator (Set.Ico (a k) (b k)) (fun _ => g (a k)) := by
      intro k
      filter_upwards [Lp.coeFn_smul (g (a k)) (indIco (a k) (b k)), indIco_coeFn (a k) (b k)] with
        x hsm hind
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, hind]
      by_cases hx : x ∈ Set.Ico (a k) (b k) <;> simp [hx]
    have h2all : ∀ᵐ x ∂volume, ∀ k : Fin K,
        ((g (a k) • indIco (a k) (b k) : L2) : ℝ → ℝ) x =
        Set.indicator (Set.Ico (a k) (b k)) (fun _ => g (a k)) x :=
      ae_all_iff.mpr h2
    filter_upwards [h1, h2all] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun k _ => hx2 k
  have ha_eq : ∀ k : Fin K, a k = -(M : ℝ) + c + (k.1 : ℝ) / (N : ℝ) := by
    intro k
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [a, qLeft]
    push_cast
    field_simp [hN0]
    ring
  have hb_eq : ∀ k : Fin K, b k = -(M : ℝ) + c + ((k.1 : ℝ) + 1) / (N : ℝ) := by
    intro k
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [b, qRight]
    push_cast
    field_simp [hN0]
    ring
  have hpt : ∀ x : ℝ,
      ‖g x - sFun x‖ ≤ Set.indicator (Set.Ico (-(M : ℝ) + c) ((M : ℝ) + c)) (fun _ => η) x := by
    intro x
    by_cases hx : x ∈ Set.Ico (-(M : ℝ) + c) ((M : ℝ) + c)
    · rw [Set.indicator_of_mem hx]
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have ht_nonneg : 0 ≤ (x - (-(M : ℝ) + c)) * (N : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hx.1) hNposR.le
      have ht_lt : (x - (-(M : ℝ) + c)) * (N : ℝ) < (K : ℝ) := by
        have hlt : x - (-(M : ℝ) + c) < 2 * (M : ℝ) := by linarith [hx.2]
        have : (K : ℝ) = (2 * (M : ℝ)) * (N : ℝ) := by
          simp only [K]; push_cast; ring
        rw [this]
        exact mul_lt_mul_of_pos_right hlt hNposR
      let idx : ℕ := ⌊(x - (-(M : ℝ) + c)) * (N : ℝ)⌋₊
      have hidx_lt : idx < K := (Nat.floor_lt ht_nonneg).mpr ht_lt
      let k₀ : Fin K := ⟨idx, hidx_lt⟩
      have hk₀_mem : x ∈ Set.Ico (a k₀) (b k₀) := by
        rw [ha_eq, hb_eq]
        have hfl1 : (idx : ℝ) ≤ (x - (-(M : ℝ) + c)) * (N : ℝ) := Nat.floor_le ht_nonneg
        have hfl2 : (x - (-(M : ℝ) + c)) * (N : ℝ) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
        constructor
        · have := (div_le_iff₀ hNposR).mpr hfl1
          linarith
        · have := (lt_div_iff₀ hNposR).mpr hfl2
          linarith
      have hother : ∀ k : Fin K, k ≠ k₀ → x ∉ Set.Ico (a k) (b k) := by
        intro k hk hmem
        rw [ha_eq, hb_eq] at hmem
        have h1 : (k.1 : ℝ) ≤ (x - (-(M : ℝ) + c)) * (N : ℝ) := by
          have := (div_le_iff₀ hNposR).mp (show (k.1 : ℝ) / (N : ℝ) ≤ x - (-(M : ℝ) + c) by
            linarith [hmem.1])
          exact this
        have h2 : (x - (-(M : ℝ) + c)) * (N : ℝ) < (k.1 : ℝ) + 1 := by
          have := (lt_div_iff₀ hNposR).mp (show x - (-(M : ℝ) + c) < ((k.1 : ℝ) + 1) / (N : ℝ) by
            linarith [hmem.2])
          exact this
        have heq : k.1 = idx := by
          symm
          exact (Nat.floor_eq_iff ht_nonneg).mpr ⟨h1, h2⟩
        exact hk (Fin.ext heq)
      have hsFun_eq : sFun x = g (a k₀) := by
        simp only [sFun]
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hk₀_mem _
        · intro k _ hk
          exact Set.indicator_of_notMem (hother k hk) _
        · intro h
          exact absurd (Finset.mem_univ k₀) h
      rw [hsFun_eq]
      have hdist : dist x (a k₀) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk₀_mem.1)]
        have hba : b k₀ - a k₀ = 1 / (N : ℝ) := by
          rw [ha_eq, hb_eq]
          ring
        linarith [hk₀_mem.2]
      exact (hδ hdist).le
    · rw [Set.indicator_of_notMem hx, hg_zero_out x hx]
      have hsFun0 : sFun x = 0 := by
        simp only [sFun]
        apply Finset.sum_eq_zero
        intro k _
        apply Set.indicator_of_notMem
        intro hmem
        apply hx
        rw [ha_eq, hb_eq] at hmem
        have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have hk_le : (k.1 : ℝ) + 1 ≤ (K : ℝ) := by
          exact_mod_cast k.2
        have h1 : 0 ≤ (k.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNposR.le
        have h2 : ((k.1 : ℝ) + 1) / (N : ℝ) ≤ 2 * (M : ℝ) := by
          rw [div_le_iff₀ hNposR]
          have : (K : ℝ) = 2 * (M : ℝ) * (N : ℝ) := by simp only [K]; push_cast; ring
          linarith
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [hsFun0, sub_self, norm_zero]
  have hgs : ‖hg_lp.toLp g - s‖ < ε / 2 := by
    rw [Lp.norm_def]
    have hcoe : ((hg_lp.toLp g - s : L2) : ℝ → ℝ) =ᵐ[volume] g - sFun := by
      filter_upwards [Lp.coeFn_sub (hg_lp.toLp g) s, hg_lp.coeFn_toLp, hs_coe] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      rfl
    rw [eLpNorm_congr_ae hcoe]
    have hmono : eLpNorm (g - sFun) 2 volume ≤
        eLpNorm (Set.indicator (Set.Ico (-(M : ℝ) + c) ((M : ℝ) + c)) (fun _ => η)) 2 volume :=
      eLpNorm_mono_real fun x => by simpa [Pi.sub_apply] using hpt x
    have hind : eLpNorm (Set.indicator (Set.Ico (-(M : ℝ) + c) ((M : ℝ) + c)) (fun _ => η))
        2 volume = ENNReal.ofReal (η * Real.sqrt (2 * (M : ℝ))) := by
      rw [eLpNorm_indicator_const measurableSet_Ico (by norm_num) (by norm_num),
        Real.volume_Ico, Real.enorm_eq_ofReal hη_pos.le,
        show ((M : ℝ) + c) - (-(M : ℝ) + c) = 2 * (M : ℝ) by ring,
        ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul hη_pos.le]
    rw [hind] at hmono
    have hle : (eLpNorm (g - sFun) 2 volume).toReal ≤ η * Real.sqrt (2 * (M : ℝ)) := by
      calc (eLpNorm (g - sFun) 2 volume).toReal
          ≤ (ENNReal.ofReal (η * Real.sqrt (2 * (M : ℝ)))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
        _ = η * Real.sqrt (2 * (M : ℝ)) := ENNReal.toReal_ofReal (by positivity)
    have hlt : η * Real.sqrt (2 * (M : ℝ)) < ε / 2 := by
      simp only [η]
      have hsq : Real.sqrt (2 * (M : ℝ)) < Real.sqrt (2 * (M : ℝ) + 1) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hden : 0 < Real.sqrt (2 * (M : ℝ) + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      exact mul_lt_mul_of_pos_left hsq (by linarith)
    exact lt_of_le_of_lt hle hlt
  refine ⟨s, ?_, hs_mem⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  calc ‖f - s‖ = ‖(f - hg_lp.toLp g) + (hg_lp.toLp g - s)‖ := by abel_nf
    _ ≤ ‖f - hg_lp.toLp g‖ + ‖hg_lp.toLp g - s‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hfg hgs
    _ = ε := add_halves ε

lemma dense_S₂ : Dense (S₂ : Set L2) := dense_shiftedStep (Real.sqrt 2)

lemma dense_S₁ : Dense (S₁ : Set L2) := by
  rw [Metric.dense_iff]
  intro f ε hε
  rcases (Metric.dense_iff.mp (dense_shiftedStep 0)) f (ε / 2) (by linarith) with
    ⟨s, hs_ball, hs_mem⟩
  set I : ℝ := ∫ x, (s : ℝ → ℝ) x
  obtain ⟨N, hN⟩ := exists_nat_gt ((|I| / (ε / 2)) ^ 2)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (sq_nonneg _) hN
    exact Nat.cast_pos.mp this
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let s' : L2 := s - (I / (N : ℝ)) • indIco 0 (N : ℝ)
  have hind_mem : indIco 0 (N : ℝ) ∈ S₀ := by
    refine Submodule.subset_span ⟨0, (N : ℚ), ?_⟩
    simp
  have hs'_S0 : s' ∈ S₀ := S₀.sub_mem hs_mem (S₀.smul_mem _ hind_mem)
  have hs'_int : ∫ x, (s' : ℝ → ℝ) x = 0 := by
    rw [integral_congr_ae (Lp.coeFn_sub s ((I / (N : ℝ)) • indIco 0 (N : ℝ)))]
    change ∫ x, ((s : ℝ → ℝ) x - (((I / (N : ℝ)) • indIco 0 (N : ℝ) : L2) : ℝ → ℝ) x) = 0
    rw [integral_sub (shiftedStep_integrable 0 hs_mem)
      (shiftedStep_integrable 0 (S₀.smul_mem _ hind_mem)),
      integral_congr_ae (Lp.coeFn_smul (I / (N : ℝ)) (indIco 0 (N : ℝ)))]
    change I - ∫ x, (I / (N : ℝ)) • (indIco 0 (N : ℝ) : ℝ → ℝ) x = 0
    rw [integral_smul, indIco_integral 0 (N : ℝ) hN_posR.le, sub_zero, smul_eq_mul,
      div_mul_cancel₀ _ hN_posR.ne', sub_self]
  have hs'_mem : s' ∈ S₁ := ⟨hs'_S0, hs'_int⟩
  have hss' : ‖s - s'‖ < ε / 2 := by
    have hsub : s - s' = (I / (N : ℝ)) • indIco 0 (N : ℝ) := by
      simp [s']
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_indIco 0 (N : ℝ) hN_posR.le, sub_zero,
      abs_div, abs_of_pos hN_posR]
    have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_posR).ne'
    have heq : |I| / (N : ℝ) * Real.sqrt (N : ℝ) = |I| / Real.sqrt (N : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hN_posR.ne' hsqN, mul_assoc,
        Real.mul_self_sqrt hN_posR.le]
    rw [heq, div_lt_iff₀ (Real.sqrt_pos.mpr hN_posR), mul_comm]
    have hsqrt : |I| / (ε / 2) < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ |I| / (ε / 2))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hN
    exact (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hsqrt
  refine ⟨s', ?_, hs'_mem⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hfs : ‖f - s‖ < ε / 2 := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs_ball
    exact hs_ball
  calc ‖f - s'‖ = ‖(f - s) + (s - s')‖ := by abel_nf
    _ ≤ ‖f - s‖ + ‖s - s'‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfs hss'
    _ = ε := add_halves ε

noncomputable def evalStep (c : ℝ) (L : List (ℝ × ℚ × ℚ)) (x : ℝ) : ℝ :=
  (L.map fun t => t.1 * Set.indicator (Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c))
    (fun _ => (1 : ℝ)) x).sum

private lemma evalStep_append (c : ℝ) (L₁ L₂ : List (ℝ × ℚ × ℚ)) (x : ℝ) :
    evalStep c (L₁ ++ L₂) x = evalStep c L₁ x + evalStep c L₂ x := by
  simp [evalStep]

private lemma evalStep_scale (c a : ℝ) (L : List (ℝ × ℚ × ℚ)) (x : ℝ) :
    evalStep c (L.map fun t => (a * t.1, t.2)) x = a * evalStep c L x := by
  induction L with
  | nil => simp [evalStep]
  | cons t tl ih =>
    simp only [evalStep, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private lemma mem_shiftedStep_exists_eval (c : ℝ) {f : L2} (hf : f ∈ shiftedStep c) :
    ∃ L : List (ℝ × ℚ × ℚ), (f : ℝ → ℝ) =ᵐ[volume] evalStep c L := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨q, r, rfl⟩
    refine ⟨[(1, q, r)], ?_⟩
    filter_upwards [indIco_coeFn ((q : ℝ) + c) ((r : ℝ) + c)] with y hy
    simp [evalStep, hy]
  | zero =>
    refine ⟨[], ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with y hy
    rw [hy]
    rfl
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨L₁, hL₁⟩
    rcases ihy with ⟨L₂, hL₂⟩
    refine ⟨L₁ ++ L₂, ?_⟩
    filter_upwards [Lp.coeFn_add x y, hL₁, hL₂] with z hz h1 h2
    rw [hz, Pi.add_apply, h1, h2, evalStep_append]
  | smul a x _ ihx =>
    rcases ihx with ⟨L, hL⟩
    refine ⟨L.map fun t => (a * t.1, t.2), ?_⟩
    filter_upwards [Lp.coeFn_smul a x, hL] with z hz h1
    rw [hz, Pi.smul_apply, smul_eq_mul, h1, evalStep_scale]

private noncomputable def stepPts (c : ℝ) (L : List (ℝ × ℚ × ℚ)) : Finset ℝ :=
  L.toFinset.biUnion fun t => {(t.2.1 : ℝ) + c, (t.2.2 : ℝ) + c}

private lemma evalStep_const_Ioo_left (c : ℝ) (L : List (ℝ × ℚ × ℚ)) {x₀ δ : ℝ}
    (hdisj : ∀ y ∈ stepPts c L, y ∉ Set.Ioo (x₀ - δ) x₀)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Ioo (x₀ - δ) x₀) (hx₂ : x₂ ∈ Set.Ioo (x₀ - δ) x₀) :
    evalStep c L x₁ = evalStep c L x₂ := by
  simp only [evalStep]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hu : (t.2.1 : ℝ) + c ∉ Set.Ioo (x₀ - δ) x₀ :=
    hdisj _ (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, by simp⟩)
  have hv : (t.2.2 : ℝ) + c ∉ Set.Ioo (x₀ - δ) x₀ :=
    hdisj _ (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, by simp⟩)
  have hiff : ∀ x ∈ Set.Ioo (x₀ - δ) x₀,
      x ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c) ↔
      (t.2.1 : ℝ) + c < x₀ ∧ x₀ ≤ (t.2.2 : ℝ) + c := by
    intro x hx
    constructor
    · intro h
      refine ⟨lt_of_le_of_lt h.1 hx.2, ?_⟩
      by_contra hlt
      exact hv ⟨lt_trans hx.1 h.2, not_le.mp hlt⟩
    · intro h
      refine ⟨?_, lt_of_lt_of_le hx.2 h.2⟩
      by_contra hlt
      exact hu ⟨lt_trans hx.1 (not_le.mp hlt), h.1⟩
  have h12 : x₁ ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c) ↔
      x₂ ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c) :=
    (hiff x₁ hx₁).trans (hiff x₂ hx₂).symm
  by_cases h : x₁ ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h12.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt h12.mpr h)]

private lemma evalStep_const_Ico_right (c : ℝ) (L : List (ℝ × ℚ × ℚ)) {x₀ δ : ℝ}
    (hdisj : ∀ y ∈ stepPts c L, y ∉ Set.Ioo x₀ (x₀ + δ))
    {x : ℝ} (hx : x ∈ Set.Ico x₀ (x₀ + δ)) :
    evalStep c L x = evalStep c L x₀ := by
  simp only [evalStep]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hu : (t.2.1 : ℝ) + c ∉ Set.Ioo x₀ (x₀ + δ) :=
    hdisj _ (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, by simp⟩)
  have hv : (t.2.2 : ℝ) + c ∉ Set.Ioo x₀ (x₀ + δ) :=
    hdisj _ (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, by simp⟩)
  have hiff : x ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c) ↔
      x₀ ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c) := by
    constructor
    · intro h
      refine ⟨?_, lt_of_le_of_lt hx.1 h.2⟩
      by_contra hlt
      exact hu ⟨not_le.mp hlt, lt_of_le_of_lt h.1 hx.2⟩
    · intro h
      refine ⟨le_trans h.1 hx.1, ?_⟩
      by_contra hlt
      exact hv ⟨h.2, lt_of_le_of_lt (not_lt.mp hlt) hx.2⟩
  by_cases h : x ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]

private lemma evalStep_const_Ioo (c : ℝ) (L : List (ℝ × ℚ × ℚ)) {x₀ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hdisj : ∀ y ∈ stepPts c L, y ∉ Set.Ioo (x₀ - δ) (x₀ + δ))
    {x : ℝ} (hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ)) :
    evalStep c L x = evalStep c L x₀ := by
  simp only [evalStep]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hu : (t.2.1 : ℝ) + c ∉ Set.Ioo (x₀ - δ) (x₀ + δ) :=
    hdisj _ (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, by simp⟩)
  have hv : (t.2.2 : ℝ) + c ∉ Set.Ioo (x₀ - δ) (x₀ + δ) :=
    hdisj _ (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, by simp⟩)
  have hiff : x ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c) ↔
      x₀ ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact hu ⟨by linarith, lt_of_le_of_lt h.1 hx.2⟩
      · by_contra hlt
        exact hv ⟨lt_trans hx.1 h.2, by linarith⟩
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact hu ⟨lt_trans hx.1 (not_le.mp hlt), by linarith [h.1]⟩
      · by_contra hlt
        exact hv ⟨by linarith [h.2], lt_of_le_of_lt (not_lt.mp hlt) hx.2⟩
  by_cases h : x ∈ Set.Ico ((t.2.1 : ℝ) + c) ((t.2.2 : ℝ) + c)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]

private lemma exists_gap_finset (F : Finset ℝ) (x₀ : ℝ) :
    ∃ δ > 0, ∀ y ∈ F, y ≠ x₀ → δ ≤ |y - x₀| := by
  classical
  let F' := F.erase x₀
  by_cases hne : F'.Nonempty
  · let D := F'.image fun y => |y - x₀|
    have hD : D.Nonempty := hne.image _
    refine ⟨D.min' hD, ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.min'_mem D hD) with ⟨y, hy, hyEq⟩
      rw [← hyEq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy))
    · intro y hy hyne
      exact Finset.min'_le D _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hyne, hy⟩))
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy hyne
    exact absurd ⟨y, Finset.mem_erase.mpr ⟨hyne, hy⟩⟩ hne

private lemma exists_mem_Ioo_ae_eq {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂)
    {u v : ℝ} (huv : u < v) : ∃ x ∈ Set.Ioo u v, f₁ x = f₂ x := by
  by_contra hnone
  push Not at hnone
  have hsub : Set.Ioo u v ⊆ {x | f₁ x ≠ f₂ x} := fun x hx => hnone x hx
  have hzero : volume {x | f₁ x ≠ f₂ x} = 0 := ae_iff.mp h
  have hle : volume (Set.Ioo u v) ≤ 0 := hzero ▸ measure_mono hsub
  have hpos : (0 : ENNReal) < volume (Set.Ioo u v) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact not_lt_of_ge hle hpos

private lemma rat_ne_rat_add_sqrt2 (q r : ℚ) : (q : ℝ) ≠ (r : ℝ) + Real.sqrt 2 := by
  intro h
  have hsq : Real.sqrt 2 = ((q - r : ℚ) : ℝ) := by
    push_cast
    linarith
  exact irrational_sqrt_two ⟨q - r, hsq.symm⟩

lemma S₁_inf_S₂_eq_bot : S₁ ⊓ S₂ = ⊥ := by
  rw [eq_bot_iff]
  intro f ⟨hf₁, hf₂⟩
  rcases mem_shiftedStep_exists_eval 0 hf₁.1 with ⟨L₁, hL₁⟩
  rcases mem_shiftedStep_exists_eval (Real.sqrt 2) hf₂ with ⟨L₂, hL₂⟩
  have hae : evalStep 0 L₁ =ᵐ[volume] evalStep (Real.sqrt 2) L₂ := hL₁.symm.trans hL₂
  let F₁ : Finset ℝ := stepPts 0 L₁
  let F₂ : Finset ℝ := stepPts (Real.sqrt 2) L₂
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_biUnion.mp hy₁ with ⟨t₁, _, ht₁⟩
    rcases Finset.mem_biUnion.mp hy₂ with ⟨t₂, _, ht₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, add_zero] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with h | h
    · exact rat_ne_rat_add_sqrt2 t₁.2.1 t₂.2.1 h
    · exact rat_ne_rat_add_sqrt2 t₁.2.1 t₂.2.2 h
    · exact rat_ne_rat_add_sqrt2 t₁.2.2 t₂.2.1 h
    · exact rat_ne_rat_add_sqrt2 t₁.2.2 t₂.2.2 h
  have hlc : IsLocallyConstant (evalStep 0 L₁) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    rcases exists_gap_finset (F₁ ∪ F₂) x₀ with ⟨δ, hδ_pos, hδ⟩
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)) ?_
    have hF₁_l : ∀ y ∈ F₁, y ∉ Set.Ioo (x₀ - δ) x₀ := by
      intro y hy hmem
      have hge := hδ y (Finset.mem_union_left _ hy) hmem.2.ne
      rw [abs_of_neg (sub_neg.mpr hmem.2)] at hge
      linarith [hmem.1]
    have hF₁_r : ∀ y ∈ F₁, y ∉ Set.Ioo x₀ (x₀ + δ) := by
      intro y hy hmem
      have hge := hδ y (Finset.mem_union_left _ hy) hmem.1.ne'
      rw [abs_of_pos (sub_pos.mpr hmem.1)] at hge
      linarith [hmem.2]
    by_cases hx₀ : x₀ ∈ F₁
    · have hx₀₂ : x₀ ∉ F₂ := Finset.disjoint_left.mp hdisj hx₀
      have hF₂ : ∀ y ∈ F₂, y ∉ Set.Ioo (x₀ - δ) (x₀ + δ) := by
        intro y hy hmem
        have hne : y ≠ x₀ := fun heq => hx₀₂ (heq ▸ hy)
        have hge := hδ y (Finset.mem_union_right _ hy) hne
        rcases le_or_gt y x₀ with hle | hgt
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hge
          linarith [hmem.1]
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hge
          linarith [hmem.2]
      rcases exists_mem_Ioo_ae_eq hae (by linarith : x₀ - δ < x₀) with ⟨y₁, hy₁, heq₁⟩
      rcases exists_mem_Ioo_ae_eq hae (by linarith : x₀ < x₀ + δ) with ⟨y₂, hy₂, heq₂⟩
      intro x hx
      rcases lt_or_ge x x₀ with hlt | hge
      · calc evalStep 0 L₁ x
            = evalStep 0 L₁ y₁ := evalStep_const_Ioo_left 0 L₁ hF₁_l ⟨hx.1, hlt⟩ hy₁
          _ = evalStep (Real.sqrt 2) L₂ y₁ := heq₁
          _ = evalStep (Real.sqrt 2) L₂ x₀ :=
              evalStep_const_Ioo (Real.sqrt 2) L₂ hδ_pos hF₂
                ⟨hy₁.1, lt_trans hy₁.2 (by linarith)⟩
          _ = evalStep (Real.sqrt 2) L₂ y₂ :=
              (evalStep_const_Ioo (Real.sqrt 2) L₂ hδ_pos hF₂
                ⟨lt_trans (by linarith) hy₂.1, hy₂.2⟩).symm
          _ = evalStep 0 L₁ y₂ := heq₂.symm
          _ = evalStep 0 L₁ x₀ :=
              evalStep_const_Ico_right 0 L₁ hF₁_r ⟨hy₂.1.le, hy₂.2⟩
      · exact evalStep_const_Ico_right 0 L₁ hF₁_r ⟨hge, hx.2⟩
    · have hF₁ : ∀ y ∈ F₁, y ∉ Set.Ioo (x₀ - δ) (x₀ + δ) := by
        intro y hy hmem
        have hne : y ≠ x₀ := fun heq => hx₀ (heq ▸ hy)
        have hge := hδ y (Finset.mem_union_left _ hy) hne
        rcases le_or_gt y x₀ with hle | hgt
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hge
          linarith [hmem.1]
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hge
          linarith [hmem.2]
      intro x hx
      exact evalStep_const_Ioo 0 L₁ hδ_pos hF₁ hx
  let M : ℝ := 1 + ∑ y ∈ F₁, |y|
  have hM0 : evalStep 0 L₁ M = 0 := by
    simp only [evalStep]
    apply List.sum_eq_zero
    intro z hz
    rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
    have hv_mem : (t.2.2 : ℝ) + 0 ∈ F₁ :=
      Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, by simp⟩
    have hv_lt : (t.2.2 : ℝ) + 0 < M := by
      have hle : |(t.2.2 : ℝ) + 0| ≤ ∑ y ∈ F₁, |y| :=
        Finset.single_le_sum (f := fun y => |y|) (fun _ _ => abs_nonneg _) hv_mem
      have : (t.2.2 : ℝ) + 0 ≤ |(t.2.2 : ℝ) + 0| := le_abs_self _
      linarith
    have hnot : M ∉ Set.Ico ((t.2.1 : ℝ) + 0) ((t.2.2 : ℝ) + 0) := fun h => not_lt_of_ge h.2.le hv_lt
    rw [Set.indicator_of_notMem hnot, mul_zero]
  have hall0 : ∀ x : ℝ, evalStep 0 L₁ x = 0 := fun x =>
    (hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ M)).trans hM0
  rw [Submodule.mem_bot]
  apply Lp.ext
  filter_upwards [hL₁, Lp.coeFn_zero ℝ 2 volume] with x hx h0
  rw [hx, hall0 x, h0]
  rfl

private lemma kernel_props_of_integrable {f : L2} (hf : Integrable (f : ℝ → ℝ) volume) :
    (∀ᵐ y ∂(volume : Measure ℝ), Integrable (fun x => k (x, y) * f x) volume) ∧
    MemLp (fun y => ∫ x, k (x, y) * f x) 2 volume := by
  refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
  · simp only [k]
    exact hf.const_mul _
  · have heq : (fun y => ∫ x, k (x, y) * f x) =
        Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => ∫ x, (f : ℝ → ℝ) x) := by
      funext y
      simp only [k]
      rw [integral_const_mul]
      by_cases hy : y ∈ Set.Ico (0 : ℝ) 1 <;> simp [hy]
    rw [heq]
    exact memLp_indicator_const 2 measurableSet_Ico _
      (Or.inr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

private lemma kernel_zero_on_S₁ {f : L2} (hf : f ∈ S₁) :
    (fun y => ∫ x, k (x, y) * f x) = fun _ => 0 := by
  funext y
  simp only [k]
  rw [integral_const_mul, hf.2, mul_zero]

theorem sol : type_of% @OMA.S_mo_167394.main := by
  refine ⟨k, S₁, S₂, k_measurable, dense_S₁, dense_S₂, S₁_inf_S₂_eq_bot, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact kernel_props_of_integrable (shiftedStep_integrable 0 hf.1)
  · intro f hf
    exact kernel_props_of_integrable (shiftedStep_integrable (Real.sqrt 2) hf)
  · refine ⟨0, fun f hf => ?_⟩
    rw [kernel_zero_on_S₁ hf]
    exact Lp.coeFn_zero ℝ 2 volume
  · intro Ttilde hTtilde
    have hEqOn : Set.EqOn Ttilde (0 : L2 →L[ℝ] L2) (S₁ : Set L2) := by
      intro f hf
      apply Lp.ext
      have h1 := hTtilde f hf
      rw [kernel_zero_on_S₁ hf] at h1
      exact h1.trans (Lp.coeFn_zero ℝ 2 volume).symm
    have hT0 : Ttilde = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      have hfun : (Ttilde : L2 → L2) = (0 : L2 →L[ℝ] L2) :=
        Continuous.ext_on dense_S₁ Ttilde.continuous continuous_const hEqOn
      exact congrFun hfun f
    let g : L2 := indIco ((0 : ℚ) + Real.sqrt 2) ((1 : ℚ) + Real.sqrt 2)
    have hg_mem : g ∈ S₂ := Submodule.subset_span ⟨0, 1, rfl⟩
    refine ⟨g, hg_mem, ?_⟩
    intro hagree
    have hg_int : ∫ x, (g : ℝ → ℝ) x = 1 := by
      have hle : ((0 : ℚ) : ℝ) + Real.sqrt 2 ≤ ((1 : ℚ) : ℝ) + Real.sqrt 2 := by
        push_cast; linarith
      rw [indIco_integral _ _ hle]
      push_cast
      ring
    have h0eq : (fun _ : ℝ => (0 : ℝ)) =ᵐ[volume]
        Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
      have hTg : (Ttilde g : ℝ → ℝ) =ᵐ[volume] fun _ => (0 : ℝ) := by
        rw [hT0]
        exact Lp.coeFn_zero ℝ 2 volume
      filter_upwards [hTg, hagree] with y hy1 hy2
      calc (0 : ℝ) = (Ttilde g : ℝ → ℝ) y := hy1.symm
        _ = ∫ x, k (x, y) * g x := hy2
        _ = Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ)) y := by
            simp only [k]
            rw [integral_const_mul, hg_int, mul_one]
    rcases exists_mem_Ioo_ae_eq h0eq (by norm_num : (0 : ℝ) < 1) with ⟨y, hy, hyEq⟩
    have hyIco : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    rw [Set.indicator_of_mem hyIco] at hyEq
    norm_num at hyEq

end MO167394

theorem OMA.solution : type_of% @OMA.S_mo_167394.main := MO167394.sol

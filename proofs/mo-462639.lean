import OMAStatements.S_mo_462639

open Filter MeasureTheory Topology OMA.S_mo_462639

namespace OMA.P_mo_462639

private lemma usc_to_strictTransfer (f : ℝ → ℝ) (S : Set ℝ) (hf : UpperSemicontinuousOn f S) :
    IsStrictTransferUSCOn f S := by
  intro x hx ⟨y, hy, hxy⟩
  have hmem : {z | f z < f y} ∈ 𝓝[S] x := hf x hx (f y) hxy
  rcases mem_nhdsWithin.mp hmem with ⟨U, hUo, hxU, hsub⟩
  exact ⟨U, hUo, hxU, y, hy, fun z ⟨hzS, hzU⟩ => hsub ⟨hzU, hzS⟩⟩

private lemma strictTransfer_not_usc :
    ∃ f : ℝ → ℝ, IsStrictTransferUSCOn f (Set.Icc 0 1) ∧
      ¬ UpperSemicontinuousOn f (Set.Icc 0 1) := by
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else if x = 1 / 2 then 0 else 1 / 2
  refine ⟨f, ?_, ?_⟩
  · intro x _ ⟨y, _, hxy⟩
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      have hy1 : f y ≤ 1 := by
        dsimp [f]
        split_ifs <;> norm_num
      dsimp [f] at hxy
      rw [if_pos rfl] at hxy
      linarith
    refine ⟨{0}ᶜ, isOpen_compl_singleton, hx0, 0, ⟨le_rfl, zero_le_one⟩, fun z ⟨_, hzU⟩ => ?_⟩
    have hz0 : z ≠ 0 := hzU
    dsimp [f]
    rw [if_neg hz0, if_pos rfl]
    split_ifs <;> norm_num
  · intro hf
    have hmem : {z | f z < 1 / 4} ∈ 𝓝[Set.Icc (0 : ℝ) 1] (1 / 2) := by
      apply hf (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 4)
      simp [f]
    rcases mem_nhdsWithin.mp hmem with ⟨U, hUo, hU, hsub⟩
    rcases Metric.isOpen_iff.mp hUo (1 / 2) hU with ⟨r, hr, hball⟩
    set d := min (r / 2) (1 / 4)
    have hd_pos : 0 < d := lt_min (half_pos hr) (by norm_num)
    have hd_le : d ≤ 1 / 4 := min_le_right _ _
    set z : ℝ := 1 / 2 + d
    have hz_eq : z = 1 / 2 + d := rfl
    have hzS : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hzU : z ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, show z - 1 / 2 = d by ring, abs_of_pos hd_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hfz : f z < 1 / 4 := hsub ⟨hzU, hzS⟩
    have hz0 : z ≠ 0 := by linarith
    have hz12 : z ≠ 1 / 2 := by linarith
    dsimp [f] at hfz
    rw [if_neg hz0, if_neg hz12] at hfz
    linarith

private lemma weakTransfer_attains (f : ℝ → ℝ) (hf : IsWeakTransferUSCOn f (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x := by
  by_contra hno
  push Not at hno
  have hchoice : ∀ x : ℝ, ∃ U : Set ℝ, IsOpen U ∧ (x ∈ Set.Icc (0 : ℝ) 1 → x ∈ U) ∧
      ∃ y : ℝ, (x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1 ∩ U, f z ≤ f y) := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rcases hf x hx (hno x hx) with ⟨U, hUo, hxU, y, hyS, hle⟩
      exact ⟨U, hUo, fun _ => hxU, y, fun _ => ⟨hyS, hle⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun h => absurd h hx, 0, fun h => absurd h hx⟩
  choose U hUo hxU y hy using hchoice
  have hcov_all : Set.Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ Set.Icc (0 : ℝ) 1, U x :=
    fun x hx => Set.mem_biUnion hx (hxU x hx)
  obtain ⟨t, htS, ht_fin, hcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun x _ => hUo x) hcov_all
  let F : Finset ℝ := ht_fin.toFinset
  have hFne : F.Nonempty := by
    have h0 := hcov ⟨le_rfl, zero_le_one⟩
    simp only [Set.mem_iUnion, exists_prop] at h0
    rcases h0 with ⟨x, hx, _⟩
    exact ⟨x, ht_fin.mem_toFinset.mpr hx⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F (fun x => f (y x)) hFne
  have hmS : m ∈ Set.Icc (0 : ℝ) 1 := htS (ht_fin.mem_toFinset.mp hm)
  obtain ⟨w, hwS, _⟩ := hno (y m) (hy m hmS).1
  have hw_cov := hcov hwS
  simp only [Set.mem_iUnion, exists_prop] at hw_cov
  rcases hw_cov with ⟨x, hx, hwx⟩
  have hxS : x ∈ Set.Icc (0 : ℝ) 1 := htS hx
  have h1 : f w ≤ f (y x) := (hy x hxS).2 w ⟨hwS, hwx⟩
  have h2 : f (y x) ≤ f (y m) := hmax x (ht_fin.mem_toFinset.mpr hx)
  linarith

private lemma strictTransfer_to_weak (f : ℝ → ℝ) (S : Set ℝ)
    (hf : IsStrictTransferUSCOn f S) : IsWeakTransferUSCOn f S := by
  intro x hx hex
  rcases hf x hx hex with ⟨U, hUo, hxU, y, hy, hlt⟩
  exact ⟨U, hUo, hxU, y, hy, fun z hz => (hlt z hz).le⟩

private lemma quasiContinuous_to_cliquish (f : ℝ → ℝ) (S : Set ℝ)
    (hf : IsQuasiContinuousOn f S) : IsCliquishOn f S := by
  intro x hx U hUo hxU ε hε
  rcases hf x hx U hUo hxU (ε / 2) (half_pos hε) with ⟨V, hVo, hVU, hne, hbd⟩
  refine ⟨V, hVo, hVU, hne, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  have h1 := hbd z₁ hz₁
  have h2 := hbd z₂ hz₂
  calc |f z₁ - f z₂| = |(f z₁ - f x) - (f z₂ - f x)| := by ring_nf
    _ ≤ |f z₁ - f x| + |f z₂ - f x| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma sin_neg_on_odd_pi (k : ℕ) {θ : ℝ}
    (h1 : (2 * (k : ℝ) + 1) * Real.pi < θ) (h2 : θ < (2 * (k : ℝ) + 2) * Real.pi) :
    Real.sin θ ≤ 0 := by
  have hθ : θ = (θ - (2 * (k : ℝ) + 1) * Real.pi) + Real.pi + k * (2 * Real.pi) := by ring
  rw [hθ, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, neg_nonpos]
  apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith

private lemma counterexample_fails :
    ∃ f : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x < 1) ∧
      IsBaireOneOn f (Set.Icc 0 1) ∧ IsQuasiContinuousOn f (Set.Icc 0 1) ∧
      IsCliquishOn f (Set.Icc 0 1) ∧
      sSup (f '' Set.Icc 0 1) = 1 ∧ essSupOn f (Set.Icc 0 1) = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x < 1 := by
  let f : ℝ → ℝ := fun x =>
    if x < 1 then x * max 0 (Real.sin (Real.pi / (1 - x))) else 0
  have hf_bounds : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x < 1 := by
    intro x ⟨hx0, _⟩
    dsimp [f]
    split_ifs with hx
    · have hmax0 : 0 ≤ max 0 (Real.sin (Real.pi / (1 - x))) := le_max_left _ _
      have hmax1 : max 0 (Real.sin (Real.pi / (1 - x))) ≤ 1 :=
        max_le zero_le_one (Real.sin_le_one _)
      constructor
      · exact mul_nonneg hx0 hmax0
      · calc x * max 0 (Real.sin (Real.pi / (1 - x))) ≤ x * 1 :=
            mul_le_mul_of_nonneg_left hmax1 hx0
          _ = x := mul_one x
          _ < 1 := hx
    · exact ⟨le_rfl, zero_lt_one⟩
  have hf_cont : ContinuousOn f (Set.Iio 1) := by
    have hEq : Set.EqOn f (fun x => x * max 0 (Real.sin (Real.pi / (1 - x)))) (Set.Iio 1) := by
      intro x hx
      dsimp [f]
      rw [if_pos (Set.mem_Iio.mp hx)]
    refine ContinuousOn.congr ?_ hEq
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    fun_prop (disch := exact hne)
  have hf_baire : IsBaireOneOn f (Set.Icc 0 1) := by
    let seq : ℕ → ℝ → ℝ := fun n x =>
      min 1 (max 0 (((n : ℝ) + 1) * (1 - x))) *
        (x * max 0 (Real.sin (Real.pi / (1 - min x (1 - 1 / ((n : ℝ) + 2))))))
    refine ⟨seq, ?_, ?_⟩
    · intro n x _
      refine ContinuousAt.continuousWithinAt ?_
      have hne : 1 - min x (1 - 1 / ((n : ℝ) + 2)) ≠ 0 := by
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith [min_le_right x (1 - 1 / ((n : ℝ) + 2))]
      fun_prop (disch := exact hne)
    · intro x hx
      by_cases hx1 : x = 1
      · subst hx1
        have hconst : (fun n : ℕ => seq n 1) = fun _ => 0 := by
          ext n
          simp [seq]
        rw [hconst]
        simp [f]
      · have hlt : x < 1 := lt_of_le_of_ne hx.2 hx1
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - x))
        have hN_ev : ∀ n ≥ N, seq n x = f x := by
          intro n hn
          have hn1 : 1 / (1 - x) < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
            linarith
          have h1nx : 1 ≤ ((n : ℝ) + 1) * (1 - x) := by
            have hsub : 0 < 1 - x := sub_pos.mpr hlt
            exact (div_lt_iff₀ hsub).mp hn1 |>.le
          have hmin1 : min 1 (max 0 (((n : ℝ) + 1) * (1 - x))) = 1 := by
            rw [max_eq_right (by linarith), min_eq_left h1nx]
          have h2nx : x ≤ 1 - 1 / ((n : ℝ) + 2) := by
            have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hlt2 : 1 / (1 - x) < (n : ℝ) + 2 := by linarith
            have hle2 : 1 / ((n : ℝ) + 2) ≤ 1 - x := by
              rw [div_le_iff₀ hpos]
              have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hlt2
              linarith
            linarith
          dsimp [seq, f]
          rw [hmin1, one_mul, min_eq_left h2nx, if_pos hlt]
        rw [Filter.tendsto_atTop']
        intro s hs
        refine ⟨N, fun n hn => ?_⟩
        rw [hN_ev n hn]
        exact mem_of_mem_nhds hs
  have hf_quasi : IsQuasiContinuousOn f (Set.Icc 0 1) := by
    intro x hx U hUo hxU ε hε
    by_cases hx1 : x = 1
    · subst hx1
      have hf1 : f 1 = 0 := by simp [f]
      rcases Metric.isOpen_iff.mp hUo 1 hxU with ⟨δ, hδ, hball⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / δ) 2)
      have hk1 : 1 / δ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have hk2 : (2 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
      have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      have h2k2_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
      let a : ℝ := 1 - 1 / (2 * (k : ℝ) + 1)
      let b : ℝ := 1 - 1 / (2 * (k : ℝ) + 2)
      have hab : a < b := by
        dsimp [a, b]
        have : 1 / (2 * (k : ℝ) + 2) < 1 / (2 * (k : ℝ) + 1) := by
          gcongr
          linarith
        linarith
      have ha0 : 0 < a := by
        dsimp [a]
        have : 1 / (2 * (k : ℝ) + 1) < 1 := by
          rw [div_lt_one h2k1_pos]
          linarith
        linarith
      have hb1 : b < 1 := by
        dsimp [b]
        linarith [show (0 : ℝ) < 1 / (2 * (k : ℝ) + 2) by positivity]
      have ha_delta : 1 - a < δ := by
        dsimp [a]
        rw [sub_sub_cancel, div_lt_iff₀ h2k1_pos]
        have := (div_lt_iff₀ hδ).mp hk1
        nlinarith
      let V : Set ℝ := Set.Ioo a b
      refine ⟨V, isOpen_Ioo, fun z hz => hball ?_, ⟨(a + b) / 2, ?_, ?_⟩, fun z hz => ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hz.2])]
        linarith [hz.1]
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · have hz1 : z < 1 := lt_trans hz.2.2 hb1
        have h1z_pos : 0 < 1 - z := sub_pos.mpr hz1
        have hlo : 2 * (k : ℝ) + 1 < 1 / (1 - z) := by
          rw [lt_div_iff₀ h1z_pos]
          have h1 : 1 - z < 1 / (2 * (k : ℝ) + 1) := by dsimp [V, a] at hz; linarith [hz.2.1]
          have := (lt_div_iff₀ h2k1_pos).mp h1
          linarith
        have hhi : 1 / (1 - z) < 2 * (k : ℝ) + 2 := by
          rw [div_lt_iff₀ h1z_pos]
          have h1 : 1 / (2 * (k : ℝ) + 2) < 1 - z := by dsimp [V, b] at hz; linarith [hz.2.2]
          have := (div_lt_iff₀ h2k2_pos).mp h1
          linarith
        have hsin : Real.sin (Real.pi / (1 - z)) ≤ 0 := by
          refine sin_neg_on_odd_pi k ?_ ?_
          · rw [div_eq_mul_one_div, mul_comm Real.pi _]
            exact mul_lt_mul_of_pos_right hlo Real.pi_pos
          · rw [div_eq_mul_one_div, mul_comm Real.pi _]
            exact mul_lt_mul_of_pos_right hhi Real.pi_pos
        have hfz : f z = 0 := by
          dsimp [f]
          rw [if_pos hz1, max_eq_left hsin, mul_zero]
        rw [hfz, hf1, sub_zero, abs_zero]
        exact hε
    · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hcont_at : ContinuousAt f x := hf_cont.continuousAt (isOpen_Iio.mem_nhds hx_lt)
      rcases Metric.continuousAt_iff.mp hcont_at ε hε with ⟨δ, hδ, hbd⟩
      let V : Set ℝ := U ∩ Metric.ball x δ
      refine ⟨V, hUo.inter Metric.isOpen_ball, Set.inter_subset_left,
        ⟨x, hx, hxU, Metric.mem_ball_self hδ⟩, fun z ⟨_, _, hz⟩ => hbd hz⟩
  have hf_cliquish : IsCliquishOn f (Set.Icc 0 1) :=
    quasiContinuous_to_cliquish f (Set.Icc 0 1) hf_quasi
  have hf_above : ∀ c < (1 : ℝ), ∃ z ∈ Set.Icc (0 : ℝ) 1, c < f z ∧
      0 < volume {w ∈ Set.Icc (0 : ℝ) 1 | c < f w} := by
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - max c 0))
    let z : ℝ := 1 - 1 / (2 * (k : ℝ) + 1 / 2)
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 / 2 := by positivity
    have h1mc : 0 < 1 - max c 0 := sub_pos.mpr (max_lt hc zero_lt_one)
    have hzk_gt : max c 0 < z := by
      have hk' : 1 / (1 - max c 0) < 2 * (k : ℝ) + 1 / 2 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hle : 1 / (2 * (k : ℝ) + 1 / 2) < 1 - max c 0 := by
        rw [div_lt_iff₀ h2k_pos]
        have := (div_lt_iff₀ h1mc).mp hk'
        linarith
      dsimp [z]
      linarith
    have hz0 : 0 < z := lt_of_le_of_lt (le_max_right _ _) hzk_gt
    have hz1 : z < 1 := by
      dsimp [z]
      linarith [show (0 : ℝ) < 1 / (2 * (k : ℝ) + 1 / 2) by positivity]
    have hfz : f z = z := by
      have h1z : 1 - z = 1 / (2 * (k : ℝ) + 1 / 2) := by dsimp [z]; ring
      have harg : Real.pi / (1 - z) = Real.pi / 2 + k * (2 * Real.pi) := by
        rw [h1z, one_div, div_inv_eq_mul]
        ring
      have hsin : Real.sin (Real.pi / (1 - z)) = 1 := by
        rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      dsimp [f]
      rw [if_pos hz1, hsin, max_eq_right zero_le_one, mul_one]
    have hfzc : c < f z := by
      rw [hfz]
      exact lt_of_le_of_lt (le_max_left _ _) hzk_gt
    have hcont_at : ContinuousAt f z := hf_cont.continuousAt (isOpen_Iio.mem_nhds hz1)
    have hmem : Set.Ioo (0 : ℝ) 1 ∩ f ⁻¹' Set.Ioi c ∈ 𝓝 z :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨hz0, hz1⟩) (hcont_at (isOpen_Ioi.mem_nhds hfzc))
    rcases Metric.mem_nhds_iff.mp hmem with ⟨r, hr, hsub⟩
    refine ⟨z, ⟨hz0.le, hz1.le⟩, hfzc, ?_⟩
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume z hr) (measure_mono fun w hw => ?_)
    have hw' := hsub hw
    exact ⟨⟨hw'.1.1.le, hw'.1.2.le⟩, hw'.2⟩
  have hf_sup : sSup (f '' Set.Icc 0 1) = 1 := by
    apply le_antisymm
    · refine csSup_le (Set.image_nonempty.mpr ⟨0, le_rfl, zero_le_one⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hf_bounds x hx).2.le
    · by_contra hlt
      push Not at hlt
      obtain ⟨z, hzS, hfzc, _⟩ := hf_above _ hlt
      have hbdd : BddAbove (f '' Set.Icc (0 : ℝ) 1) :=
        ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact (hf_bounds w hw).2.le⟩
      have := le_csSup hbdd ⟨z, hzS, rfl⟩
      linarith
  have hf_ess : essSupOn f (Set.Icc 0 1) = 1 := by
    let T : Set ℝ := {c : ℝ | volume {w ∈ Set.Icc (0 : ℝ) 1 | c < f w} = 0}
    have h1T : (1 : ℝ) ∈ T := by
      have hempty : {w ∈ Set.Icc (0 : ℝ) 1 | (1 : ℝ) < f w} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hw
        exact (hf_bounds w hw).2.le
      dsimp [T]
      rw [hempty, measure_empty]
    have hT_lb : ∀ c ∈ T, (1 : ℝ) ≤ c := by
      intro c hc
      by_contra hlt
      push Not at hlt
      obtain ⟨_, _, _, hvol⟩ := hf_above c hlt
      exact hvol.ne' hc
    exact le_antisymm (csInf_le ⟨1, hT_lb⟩ h1T) (le_csInf ⟨1, h1T⟩ hT_lb)
  exact ⟨f, hf_bounds, hf_baire, hf_quasi, hf_cliquish, hf_sup, hf_ess,
    fun x hx => (hf_bounds x hx).2⟩

private lemma usc_to_essUSC (f : ℝ → ℝ) (S : Set ℝ) (hf : UpperSemicontinuousOn f S) :
    IsEssUSCOn f S := by
  intro x hx c hfc
  rcases mem_nhdsWithin.mp (hf x hx c hfc) with ⟨U, hUo, hxU, hsub⟩
  have hempty : {z ∈ S ∩ U | c ≤ f z} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    rintro ⟨hzS, hzU⟩
    exact hsub ⟨hzU, hzS⟩
  refine ⟨U, hUo, hxU, ?_⟩
  rw [hempty, measure_empty]

open Classical in
private lemma essUSC_not_usc :
    ∃ f : ℝ → ℝ, IsEssUSCOn f (Set.Icc 0 1) ∧
      ¬ UpperSemicontinuousOn f (Set.Icc 0 1) := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let f : ℝ → ℝ := fun x => if x ∈ Q then 1 else 0
  have hQ_null : volume Q = 0 := (Set.countable_range _).measure_zero volume
  refine ⟨f, ?_, ?_⟩
  · intro x _ c hfc
    by_cases hc1 : 1 < c
    · refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, ?_⟩
      have hempty : {z ∈ Set.Icc (0 : ℝ) 1 ∩ Set.univ | c ≤ f z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro _
        dsimp [f]
        split_ifs <;> linarith
      rw [hempty, measure_empty]
    · have hfx0 : f x = 0 := by
        dsimp [f] at hfc ⊢
        split_ifs at hfc ⊢ <;> linarith
      have hc0 : 0 < c := by linarith
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, ?_⟩
      refine measure_mono_null (fun z hz => ?_) hQ_null
      by_contra hzQ
      have hfz0 : f z = 0 := by
        dsimp [f]
        rw [if_neg hzQ]
      have hcz : c ≤ f z := hz.2
      linarith
  · intro hf
    let x : ℝ := Real.sqrt 2 / 2
    have hx_pos : 0 < x := by positivity
    have hx_lt1 : x < 1 := by
      have : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      dsimp [x]
      linarith
    have hx_irr : Irrational x := by
      rintro ⟨q, hq⟩
      exact irrational_sqrt_two ⟨2 * q, by push_cast; dsimp [x] at hq; linarith⟩
    have hfx : f x = 0 := by
      have hxQ : x ∉ Q := by
        rintro ⟨q, hq⟩
        exact hx_irr ⟨q, hq⟩
      dsimp [f]
      rw [if_neg hxQ]
    have hmem : {z | f z < 1 / 2} ∈ 𝓝[Set.Icc (0 : ℝ) 1] x := by
      apply hf x ⟨hx_pos.le, hx_lt1.le⟩ (1 / 2)
      linarith
    rcases mem_nhdsWithin.mp hmem with ⟨U, hUo, hxU, hsub⟩
    rcases Metric.isOpen_iff.mp hUo x hxU with ⟨r, hr, hball⟩
    have hxr : x < min (x + r) 1 := lt_min (by linarith) hx_lt1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxr
    have hqS : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith, (lt_of_lt_of_le hq2 (min_le_right _ _)).le⟩
    have hqU : (q : ℝ) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [lt_of_lt_of_le hq2 (min_le_left _ _)]
    have hfq : f q = 1 := by
      have hqQ : (q : ℝ) ∈ Q := ⟨q, rfl⟩
      dsimp [f]
      rw [if_pos hqQ]
    have hlt : f q < 1 / 2 := hsub ⟨hqU, hqS⟩
    linarith

private lemma essUSC_attains (f : ℝ → ℝ)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M)
    (hf : IsEssUSCOn f (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, essSupOn f (Set.Icc 0 1) ≤ f x := by
  rcases hbdd with ⟨M, hM⟩
  let S : Set ℝ := Set.Icc 0 1
  let T : Set ℝ := {c : ℝ | volume {z ∈ S | c < f z} = 0}
  have hMT : M ∈ T := by
    have hempty : {z ∈ S | M < f z} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hz
      exact (abs_le.mp (hM z hz)).2
    dsimp [T]
    rw [hempty, measure_empty]
  have hS_vol : volume S = 1 := by simp [S, Real.volume_Icc]
  have hT_lb : ∀ c ∈ T, -M ≤ c := by
    intro c hc
    by_contra hlt
    push Not at hlt
    have hfull : {z ∈ S | c < f z} = S := by
      ext z
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hz
      exact lt_of_lt_of_le hlt (abs_le.mp (hM z hz)).1
    change volume {z ∈ S | c < f z} = 0 at hc
    rw [hfull, hS_vol] at hc
    exact one_ne_zero hc
  let E : ℝ := essSupOn f S
  by_contra hno
  push Not at hno
  have hchoice : ∀ x : ℝ, ∃ U : Set ℝ, IsOpen U ∧ (x ∈ S → x ∈ U ∧
      volume {z ∈ S ∩ U | (f x + E) / 2 ≤ f z} = 0) := by
    intro x
    by_cases hx : x ∈ S
    · rcases hf x hx ((f x + E) / 2) (by linarith [hno x hx]) with ⟨U, hUo, hxU, hnull⟩
      exact ⟨U, hUo, fun _ => ⟨hxU, hnull⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun h => absurd h hx⟩
  choose U hUo hU using hchoice
  have hcov_all : S ⊆ ⋃ x ∈ S, U x := fun x hx => Set.mem_biUnion hx (hU x hx).1
  obtain ⟨t, htS, ht_fin, hcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun x _ => hUo x) hcov_all
  let F : Finset ℝ := ht_fin.toFinset
  have hFne : F.Nonempty := by
    have h0 := hcov ⟨le_rfl, zero_le_one⟩
    simp only [Set.mem_iUnion, exists_prop] at h0
    rcases h0 with ⟨x, hx, _⟩
    exact ⟨x, ht_fin.mem_toFinset.mpr hx⟩
  let g : ℝ → ℝ := fun x => (f x + E) / 2
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image F g hFne
  have hmS : m ∈ S := htS (ht_fin.mem_toFinset.mp hm)
  have hcm_lt : g m < E := by
    dsimp [g]
    linarith [hno m hmS]
  have hsub_union : {z ∈ S | g m < f z} ⊆
      ⋃ x ∈ t, {z ∈ S ∩ U x | g x ≤ f z} := by
    intro z ⟨hzS, hzm⟩
    have hz_cov := hcov hzS
    simp only [Set.mem_iUnion, exists_prop] at hz_cov
    rcases hz_cov with ⟨x, hx, hzx⟩
    refine Set.mem_biUnion hx ⟨⟨hzS, hzx⟩, ?_⟩
    exact le_trans (hmax x (ht_fin.mem_toFinset.mpr hx)) hzm.le
  have h_union_null : volume (⋃ x ∈ t, {z ∈ S ∩ U x | g x ≤ f z}) = 0 := by
    rw [measure_biUnion_null_iff ht_fin.countable]
    intro x hx
    exact (hU x (htS hx)).2
  have hcmT : g m ∈ T := measure_mono_null hsub_union h_union_null
  have hE_le : E ≤ g m := csInf_le ⟨-M, hT_lb⟩ hcmT
  linarith

end OMA.P_mo_462639

open OMA.P_mo_462639

theorem OMA.solution : type_of% @OMA.S_mo_462639.main := by
  refine ⟨fun f hf => usc_to_strictTransfer f (Set.Icc 0 1) hf, strictTransfer_not_usc, ?_, ?_,
    counterexample_fails, fun f hf => usc_to_essUSC f (Set.Icc 0 1) hf, essUSC_not_usc,
    fun f hbdd hf => essUSC_attains f hbdd hf⟩
  · intro f hf
    obtain ⟨x, hx, hmax⟩ := weakTransfer_attains f (strictTransfer_to_weak f (Set.Icc 0 1) hf)
    refine ⟨x, hx, hmax, le_antisymm ?_ ?_⟩
    · refine le_csSup ⟨f x, ?_⟩ ⟨x, hx, rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hmax y hy
    · refine csSup_le (Set.image_nonempty.mpr ⟨0, le_rfl, zero_le_one⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hmax y hy
  · intro f
    constructor
    · rintro ⟨x, hx, hmax⟩ y hy _
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ y, x, hx, fun z ⟨hz, _⟩ => hmax z hz⟩
    · exact weakTransfer_attains f

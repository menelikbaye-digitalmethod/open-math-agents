import OMAStatements.S_mo_255539
import Mathlib

namespace OMA_Proof_255539

open OMA.S_mo_255539 MeasureTheory Filter Topology NNReal

lemma nhdsLT_neBot_of_pos {t : ℝ≥0} (ht : 0 < t) : (𝓝[<] t).NeBot := by
  rw [nhdsWithin_neBot]
  intro s hs
  rw [Metric.mem_nhds_iff] at hs
  obtain ⟨ε, hε, hball⟩ := hs
  let δ : ℝ := min (t : ℝ) ε / 2
  have hδ_pos : 0 < δ := by
    have : 0 < (t : ℝ) := ht
    positivity
  let x : ℝ≥0 := ⟨(t : ℝ) - δ, by
    have : δ ≤ (t : ℝ) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have : 0 < (t : ℝ) := ht
    linarith⟩
  refine ⟨x, hball ?_, ?_⟩
  · rw [Metric.mem_ball, NNReal.dist_eq]
    have hx : (x : ℝ) = (t : ℝ) - δ := rfl
    rw [hx, show (t : ℝ) - δ - (t : ℝ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    have : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  · show (x : ℝ) < (t : ℝ)
    have hx : (x : ℝ) = (t : ℝ) - δ := rfl
    linarith

lemma leftLim_zero (f : ℝ≥0 → ℝ) : Function.leftLim f 0 = f 0 := by
  apply leftLim_eq_of_eq_bot
  have h : Set.Iio (0 : ℝ≥0) = ∅ := by ext x; simp
  rw [nhdsWithin, h, Filter.principal_empty, inf_bot_eq]

lemma cadlag_local_osc {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s : ℝ≥0, t ≤ s → dist s t < r → |f s - f t| < η) ∧
      (∀ s : ℝ≥0, s < t → dist s t < r → |f s - Function.leftLim f t| < η) := by
  have hrc := (hf t).1
  rw [Metric.continuousWithinAt_iff] at hrc
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hrc η hη
  by_cases ht0 : t = 0
  · refine ⟨r₁, hr₁_pos, ?_, ?_⟩
    · intro s hts hdist
      simpa [Real.dist_eq] using hr₁ hts hdist
    · intro s hst; subst ht0; exact absurd hst (not_lt_of_ge zero_le)
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_pos ht_pos
    obtain ⟨l, hl⟩ := (hf t).2
    have hleq : Function.leftLim f t = l := leftLim_eq_of_tendsto hl
    rw [Metric.tendsto_nhdsWithin_nhds] at hl
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := hl η hη
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ?_, ?_⟩
    · intro s hts hdist
      simpa [Real.dist_eq] using hr₁ hts (lt_of_lt_of_le hdist (min_le_left _ _))
    · intro s hst hdist
      rw [hleq]
      simpa [Real.dist_eq] using hr₂ hst (lt_of_lt_of_le hdist (min_le_right _ _))

lemma cadlag_bdd_Icc {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ≥0, s ≤ 1 → |f s| ≤ B := by
  have hloc : ∀ t : ℝ≥0, ∃ r > 0, ∃ M : ℝ, ∀ s ∈ Metric.ball t r, |f s| ≤ M := by
    intro t
    obtain ⟨r, hr_pos, hr1, hr2⟩ := cadlag_local_osc hf t 1 zero_lt_one
    refine ⟨r, hr_pos, max (|f t| + 1) (|Function.leftLim f t| + 1), fun s hs => ?_⟩
    rw [Metric.mem_ball] at hs
    by_cases hts : t ≤ s
    · have h1 := hr1 s hts hs
      have htri : |f s| ≤ |f s - f t| + |f t| := by
        calc |f s| = |(f s - f t) + f t| := by ring_nf
          _ ≤ |f s - f t| + |f t| := abs_add_le _ _
      exact le_trans (by linarith) (le_max_left _ _)
    · have hst : s < t := not_le.mp hts
      have h2 := hr2 s hst hs
      have htri : |f s| ≤ |f s - Function.leftLim f t| + |Function.leftLim f t| := by
        calc |f s| = |(f s - Function.leftLim f t) + Function.leftLim f t| := by ring_nf
          _ ≤ |f s - Function.leftLim f t| + |Function.leftLim f t| := abs_add_le _ _
      exact le_trans (by linarith) (le_max_right _ _)
  choose r hr_pos M hM using hloc
  have hcov : Set.Icc (0 : ℝ≥0) 1 ⊆ ⋃ t ∈ Set.Icc (0 : ℝ≥0) 1, Metric.ball t (r t) := by
    intro t ht
    exact Set.mem_biUnion ht (Metric.mem_ball_self (hr_pos t))
  obtain ⟨F, -, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t _ => Metric.isOpen_ball) hcov
  let Fs : Finset ℝ≥0 := hFfin.toFinset
  have hFs_ne : Fs.Nonempty := by
    have h0 : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨t, htF, -⟩ := Set.mem_iUnion₂.mp (hFcov h0)
    exact ⟨t, hFfin.mem_toFinset.mpr htF⟩
  let B : ℝ := max 0 (Fs.sup' hFs_ne M)
  refine ⟨B, le_max_left _ _, fun s hs => ?_⟩
  have hsI : s ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨zero_le, hs⟩
  obtain ⟨t, htF, hst⟩ := Set.mem_iUnion₂.mp (hFcov hsI)
  calc |f s| ≤ M t := hM t s hst
    _ ≤ Fs.sup' hFs_ne M := Finset.le_sup' M (hFfin.mem_toFinset.mpr htF)
    _ ≤ B := le_max_right _ _

lemma cadlag_leftLim_bdd {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {B : ℝ}
    (hB : ∀ s : ℝ≥0, s ≤ 1 → |f s| ≤ B) (t : ℝ≥0) (ht : t ≤ 1) :
    |Function.leftLim f t| ≤ B := by
  by_cases ht0 : t = 0
  · subst ht0; rw [leftLim_zero]; exact hB 0 zero_le_one
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_pos ht_pos
    obtain ⟨l, hl⟩ := (hf t).2
    rw [leftLim_eq_of_tendsto hl]
    have habs : Tendsto (fun s => |f s|) (𝓝[<] t) (𝓝 |l|) := hl.abs
    have hle : ∀ᶠ s in 𝓝[<] t, |f s| ≤ B := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hB s (le_trans (le_of_lt hs) ht)
    exact le_of_tendsto habs hle

lemma cadlag_supJump_bddAbove {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    BddAbove {r : ℝ | ∃ t : ℝ≥0, t ≤ 1 ∧ r = |f t - Function.leftLim f t|} := by
  obtain ⟨B, -, hB⟩ := cadlag_bdd_Icc hf
  refine ⟨2 * B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 := hB t ht
  have h2 := cadlag_leftLim_bdd hf hB t ht
  calc |f t - Function.leftLim f t| ≤ |f t| + |Function.leftLim f t| := abs_sub _ _
    _ ≤ 2 * B := by linarith

lemma cadlag_modulus_bddAbove {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ s₁ s₂ : ℝ≥0, s₁ ≤ 1 ∧ s₂ ≤ 1 ∧ |(s₁ : ℝ) - (s₂ : ℝ)| < δ ∧
      r = |f s₁ - f s₂|} := by
  obtain ⟨B, -, hB⟩ := cadlag_bdd_Icc hf
  refine ⟨2 * B, ?_⟩
  rintro _ ⟨s₁, s₂, h1, h2, -, rfl⟩
  calc |f s₁ - f s₂| ≤ |f s₁| + |f s₂| := abs_sub _ _
    _ ≤ 2 * B := by linarith [hB s₁ h1, hB s₂ h2]

lemma cadlag_supJump_nonneg {f : ℝ≥0 → ℝ} (hf : IsCadlag f) : 0 ≤ supJump f := by
  unfold supJump
  refine le_csSup (cadlag_supJump_bddAbove hf) ?_
  exact ⟨0, zero_le_one, by rw [leftLim_zero, sub_self, abs_zero]⟩

lemma cadlag_modulus_nonneg {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ modulus f δ := by
  unfold modulus
  refine le_csSup (cadlag_modulus_bddAbove hf δ) ?_
  exact ⟨0, 0, zero_le_one, zero_le_one, by simpa using hδ, by simp⟩

lemma cadlag_modulus_mono {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) : modulus f δ₁ ≤ modulus f δ₂ := by
  unfold modulus
  refine csSup_le_csSup (cadlag_modulus_bddAbove hf δ₂)
    ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa using hδ₁, by simp⟩ ?_
  rintro r ⟨s₁, s₂, h1, h2, hlt, rfl⟩
  exact ⟨s₁, s₂, h1, h2, lt_of_lt_of_le hlt hle, rfl⟩

lemma cadlag_modulus_le_of_supJump_lt {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {ε : ℝ}
    (hε : 0 < ε) (hj : supJump f < ε) :
    ∃ δ : ℝ, 0 < δ ∧ modulus f δ ≤ 2 * ε := by
  have hj_pt : ∀ t : ℝ≥0, t ≤ 1 → |f t - Function.leftLim f t| < ε := by
    intro t ht
    have hle : |f t - Function.leftLim f t| ≤ supJump f :=
      le_csSup (cadlag_supJump_bddAbove hf) ⟨t, ht, rfl⟩
    linarith
  have hloc : ∀ t : ℝ≥0, t ∈ Set.Icc (0 : ℝ≥0) 1 →
      ∃ r : ℝ, 0 < r ∧ ∀ s₁ s₂ : ℝ≥0, s₁ ∈ Metric.ball t r → s₂ ∈ Metric.ball t r →
        |f s₁ - f s₂| ≤ 2 * ε := by
    intro t ht
    obtain ⟨r, hr_pos, hr1, hr2⟩ := cadlag_local_osc hf t (ε / 2) (by linarith)
    refine ⟨r, hr_pos, fun s₁ s₂ hs₁ hs₂ => ?_⟩
    rw [Metric.mem_ball] at hs₁ hs₂
    have hjt : |f t - Function.leftLim f t| < ε := hj_pt t ht.2
    by_cases h1 : t ≤ s₁ <;> by_cases h2 : t ≤ s₂
    · have a1 := hr1 s₁ h1 hs₁
      have a2 := hr1 s₂ h2 hs₂
      have htri : |f s₁ - f s₂| ≤ |f s₁ - f t| + |f s₂ - f t| := by
        calc |f s₁ - f s₂| = |(f s₁ - f t) - (f s₂ - f t)| := by ring_nf
          _ ≤ |f s₁ - f t| + |f s₂ - f t| := abs_sub _ _
      linarith
    · have a1 := hr1 s₁ h1 hs₁
      have a2 := hr2 s₂ (not_le.mp h2) hs₂
      have htri : |f s₁ - f s₂| ≤ |f s₁ - f t| + |f t - Function.leftLim f t| +
          |f s₂ - Function.leftLim f t| := by
        calc |f s₁ - f s₂| = |((f s₁ - f t) + (f t - Function.leftLim f t)) -
              (f s₂ - Function.leftLim f t)| := by ring_nf
          _ ≤ |(f s₁ - f t) + (f t - Function.leftLim f t)| + |f s₂ - Function.leftLim f t| :=
            abs_sub _ _
          _ ≤ |f s₁ - f t| + |f t - Function.leftLim f t| + |f s₂ - Function.leftLim f t| := by
            linarith [abs_add_le (f s₁ - f t) (f t - Function.leftLim f t)]
      linarith
    · have a1 := hr2 s₁ (not_le.mp h1) hs₁
      have a2 := hr1 s₂ h2 hs₂
      have htri : |f s₁ - f s₂| ≤ |f s₁ - Function.leftLim f t| + |f t - Function.leftLim f t| +
          |f s₂ - f t| := by
        calc |f s₁ - f s₂| = |((f s₁ - Function.leftLim f t) - (f t - Function.leftLim f t)) -
              (f s₂ - f t)| := by ring_nf
          _ ≤ |(f s₁ - Function.leftLim f t) - (f t - Function.leftLim f t)| + |f s₂ - f t| :=
            abs_sub _ _
          _ ≤ |f s₁ - Function.leftLim f t| + |f t - Function.leftLim f t| + |f s₂ - f t| := by
            linarith [abs_sub (f s₁ - Function.leftLim f t) (f t - Function.leftLim f t)]
      linarith
    · have a1 := hr2 s₁ (not_le.mp h1) hs₁
      have a2 := hr2 s₂ (not_le.mp h2) hs₂
      have htri : |f s₁ - f s₂| ≤ |f s₁ - Function.leftLim f t| + |f s₂ - Function.leftLim f t| := by
        calc |f s₁ - f s₂| = |(f s₁ - Function.leftLim f t) - (f s₂ - Function.leftLim f t)| := by
              ring_nf
          _ ≤ |f s₁ - Function.leftLim f t| + |f s₂ - Function.leftLim f t| := abs_sub _ _
      linarith
  choose r hr_pos hosc using hloc
  let U : {t : ℝ≥0 // t ∈ Set.Icc (0 : ℝ≥0) 1} → Set ℝ≥0 :=
    fun t => Metric.ball t.1 (r t.1 t.2)
  have hcov : Set.Icc (0 : ℝ≥0) 1 ⊆ ⋃ t : {t : ℝ≥0 // t ∈ Set.Icc (0 : ℝ≥0) 1}, U t := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr_pos t ht)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun t => Metric.isOpen_ball) hcov
  refine ⟨δ, hδ_pos, ?_⟩
  unfold modulus
  refine csSup_le ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa using hδ_pos, by simp⟩ ?_
  rintro _ ⟨s₁, s₂, h1, h2, hlt, rfl⟩
  obtain ⟨t, htball⟩ := hleb s₁ ⟨zero_le, h1⟩
  have hs₁_in : s₁ ∈ Metric.ball t.1 (r t.1 t.2) := htball (Metric.mem_ball_self hδ_pos)
  have hs₂_in : s₂ ∈ Metric.ball t.1 (r t.1 t.2) := by
    apply htball
    rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_comm]
    exact hlt
  exact hosc t.1 t.2 s₁ s₂ hs₁_in hs₂_in

lemma modulus_gt_iff_rat {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ c : ℝ} (hδ : 0 < δ) :
    c < modulus f δ ↔
      ∃ p : ℚ × ℚ, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        |(p.1 : ℝ) - (p.2 : ℝ)| < δ ∧
        c < |f (Real.toNNReal (p.1 : ℝ)) - f (Real.toNNReal (p.2 : ℝ))| := by
  constructor
  · intro hlt
    have hne : {r : ℝ | ∃ s₁ s₂ : ℝ≥0, s₁ ≤ 1 ∧ s₂ ≤ 1 ∧ |(s₁ : ℝ) - (s₂ : ℝ)| < δ ∧
        r = |f s₁ - f s₂|}.Nonempty :=
      ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa using hδ, by simp⟩
    obtain ⟨r, ⟨s₁, s₂, h1, h2, hdist, rfl⟩, hcr⟩ :=
      (lt_csSup_iff (cadlag_modulus_bddAbove hf δ) hne).mp hlt
    let η : ℝ := (|f s₁ - f s₂| - c) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    let gap : ℝ := (δ - |(s₁ : ℝ) - (s₂ : ℝ)|) / 2
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    have happrox : ∀ s : ℝ≥0, s ≤ 1 → ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧
        |(q : ℝ) - (s : ℝ)| < gap ∧ |f (Real.toNNReal (q : ℝ)) - f s| < η := by
      intro s hs
      by_cases hs1 : s = 1
      · refine ⟨1, by norm_num, le_rfl, ?_, ?_⟩
        · subst hs1; simpa using hgap_pos
        · subst hs1
          have : Real.toNNReal ((1 : ℚ) : ℝ) = 1 := by simp
          rw [this, sub_self, abs_zero]; exact hη_pos
      · have hslt : (s : ℝ) < 1 := by
          exact_mod_cast lt_of_le_of_ne hs hs1
        obtain ⟨r, hr_pos, hr1, -⟩ := cadlag_local_osc hf s η hη_pos
        have hupper : (s : ℝ) < min 1 ((s : ℝ) + min r gap) := by
          rw [lt_min_iff]
          exact ⟨hslt, by linarith [lt_min hr_pos hgap_pos]⟩
        obtain ⟨q, hsq, hqu⟩ := exists_rat_btwn hupper
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans s.2 (le_of_lt hsq)
        have hq1 : (q : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hqu (min_le_left _ _))
        have hq_diff : (q : ℝ) - (s : ℝ) < min r gap := by
          linarith [lt_of_lt_of_le hqu (min_le_right _ _)]
        have hq_nn : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
        refine ⟨q, by exact_mod_cast hq0, by exact_mod_cast hq1, ?_, ?_⟩
        · rw [abs_of_pos (by linarith)]
          exact lt_of_lt_of_le hq_diff (min_le_right _ _)
        · apply hr1 (Real.toNNReal (q : ℝ))
          · show (s : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
            rw [hq_nn]; exact le_of_lt hsq
          · rw [NNReal.dist_eq, hq_nn, abs_of_pos (by linarith)]
            exact lt_of_lt_of_le hq_diff (min_le_left _ _)
    obtain ⟨q₁, hq1_0, hq1_1, hq1_d, hq1_f⟩ := happrox s₁ h1
    obtain ⟨q₂, hq2_0, hq2_1, hq2_d, hq2_f⟩ := happrox s₂ h2
    refine ⟨(q₁, q₂), hq1_0, hq1_1, hq2_0, hq2_1, ?_, ?_⟩
    · have htri : |(q₁ : ℝ) - (q₂ : ℝ)| ≤ |(q₁ : ℝ) - (s₁ : ℝ)| + |(s₁ : ℝ) - (s₂ : ℝ)| +
          |(q₂ : ℝ) - (s₂ : ℝ)| := by
        calc |(q₁ : ℝ) - (q₂ : ℝ)| = |((q₁ : ℝ) - (s₁ : ℝ)) + ((s₁ : ℝ) - (s₂ : ℝ)) -
              ((q₂ : ℝ) - (s₂ : ℝ))| := by ring_nf
          _ ≤ |((q₁ : ℝ) - (s₁ : ℝ)) + ((s₁ : ℝ) - (s₂ : ℝ))| + |(q₂ : ℝ) - (s₂ : ℝ)| :=
            abs_sub _ _
          _ ≤ |(q₁ : ℝ) - (s₁ : ℝ)| + |(s₁ : ℝ) - (s₂ : ℝ)| + |(q₂ : ℝ) - (s₂ : ℝ)| := by
            linarith [abs_add_le ((q₁ : ℝ) - (s₁ : ℝ)) ((s₁ : ℝ) - (s₂ : ℝ))]
      dsimp [gap] at hq1_d hq2_d
      linarith
    · have htri : |f s₁ - f s₂| ≤ |f (Real.toNNReal (q₁ : ℝ)) - f s₁| +
          |f (Real.toNNReal (q₁ : ℝ)) - f (Real.toNNReal (q₂ : ℝ))| +
          |f (Real.toNNReal (q₂ : ℝ)) - f s₂| := by
        calc |f s₁ - f s₂| = |-(f (Real.toNNReal (q₁ : ℝ)) - f s₁) +
              (f (Real.toNNReal (q₁ : ℝ)) - f (Real.toNNReal (q₂ : ℝ))) +
              (f (Real.toNNReal (q₂ : ℝ)) - f s₂)| := by ring_nf
          _ ≤ |-(f (Real.toNNReal (q₁ : ℝ)) - f s₁) +
              (f (Real.toNNReal (q₁ : ℝ)) - f (Real.toNNReal (q₂ : ℝ)))| +
              |f (Real.toNNReal (q₂ : ℝ)) - f s₂| := abs_add_le _ _
          _ ≤ |-(f (Real.toNNReal (q₁ : ℝ)) - f s₁)| +
              |f (Real.toNNReal (q₁ : ℝ)) - f (Real.toNNReal (q₂ : ℝ))| +
              |f (Real.toNNReal (q₂ : ℝ)) - f s₂| := by
            linarith [abs_add_le (-(f (Real.toNNReal (q₁ : ℝ)) - f s₁))
              (f (Real.toNNReal (q₁ : ℝ)) - f (Real.toNNReal (q₂ : ℝ)))]
          _ = |f (Real.toNNReal (q₁ : ℝ)) - f s₁| +
              |f (Real.toNNReal (q₁ : ℝ)) - f (Real.toNNReal (q₂ : ℝ))| +
              |f (Real.toNNReal (q₂ : ℝ)) - f s₂| := by rw [abs_neg]
      dsimp [η] at hq1_f hq2_f
      linarith
  · rintro ⟨⟨q₁, q₂⟩, h1_0, h1_1, h2_0, h2_1, hdist, hcf⟩
    have hq1_0r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h1_0
    have hq2_0r : (0 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast h2_0
    have hle : |f (Real.toNNReal (q₁ : ℝ)) - f (Real.toNNReal (q₂ : ℝ))| ≤ modulus f δ := by
      refine le_csSup (cadlag_modulus_bddAbove hf δ) ?_
      refine ⟨Real.toNNReal (q₁ : ℝ), Real.toNNReal (q₂ : ℝ), ?_, ?_, ?_, rfl⟩
      · show (Real.toNNReal (q₁ : ℝ) : ℝ) ≤ 1
        rw [Real.coe_toNNReal _ hq1_0r]; exact_mod_cast h1_1
      · show (Real.toNNReal (q₂ : ℝ) : ℝ) ≤ 1
        rw [Real.coe_toNNReal _ hq2_0r]; exact_mod_cast h2_1
      · rw [Real.coe_toNNReal _ hq1_0r, Real.coe_toNNReal _ hq2_0r]
        exact hdist
    linarith

lemma measurableSet_modulus_gt {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ≥0 → ℝ) (hmeas : ∀ t : ℝ≥0, Measurable fun ω => Y ω t)
    (hcad : ∀ ω : Ω, IsCadlag (Y ω)) (δ c : ℝ) (hδ : 0 < δ) :
    MeasurableSet {ω : Ω | c < modulus (Y ω) δ} := by
  let I := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ |(p.1 : ℝ) - (p.2 : ℝ)| < δ}
  have heq : {ω : Ω | c < modulus (Y ω) δ} =
      ⋃ p : I, {ω : Ω | c < |Y ω (Real.toNNReal (p.1.1 : ℝ)) - Y ω (Real.toNNReal (p.1.2 : ℝ))|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [modulus_gt_iff_rat (hcad ω) hδ]
    constructor
    · rintro ⟨p, h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨p, h1, h2, h3, h4, h5⟩, h6⟩
    · rintro ⟨⟨p, h1, h2, h3, h4, h5⟩, h6⟩; exact ⟨p, h1, h2, h3, h4, h5, h6⟩
  rw [heq]
  refine MeasurableSet.iUnion (fun p => ?_)
  have hm : Measurable (fun ω => |Y ω (Real.toNNReal (p.1.1 : ℝ)) - Y ω (Real.toNNReal (p.1.2 : ℝ))|) :=
    ((hmeas _).sub (hmeas _)).abs
  exact measurableSet_lt measurable_const hm

lemma main_proof : type_of% @OMA.S_mo_255539.main := by
  intro Ω _ P _ X hmeas hcad hjump
  let A : ℕ → ℕ → ℕ → Set Ω :=
    fun n j k => {ω | 2 / ((j : ℝ) + 1) < modulus (X n ω) (1 / ((k : ℝ) + 1))}
  have hA_meas : ∀ n j k, MeasurableSet (A n j k) :=
    fun n j k => measurableSet_modulus_gt (X n) (hmeas n) (hcad n) _ _ (by positivity)
  have hA_anti : ∀ n j, Antitone (A n j) := by
    intro n j k₁ k₂ hle ω hω
    have hδ : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
      linarith
    have hmono := cadlag_modulus_mono (hcad n ω) (by positivity : (0 : ℝ) < 1 / ((k₂ : ℝ) + 1)) hδ
    exact lt_of_lt_of_le hω hmono
  have hInter_sub : ∀ n j, (⋂ k : ℕ, A n j k) ⊆ {ω | 1 / ((j : ℝ) + 1) ≤ supJump (X n ω)} := by
    intro n j ω hω
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    obtain ⟨δ, hδ_pos, hmod⟩ := cadlag_modulus_le_of_supJump_lt (hcad n ω) (by positivity) hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hkd : 1 / ((k : ℝ) + 1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 < δ * (k : ℝ) := by have := (div_lt_iff₀ hδ_pos).mp hk; linarith
      nlinarith
    have hmono := cadlag_modulus_mono (hcad n ω) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hkd
    have hmem : 2 / ((j : ℝ) + 1) < modulus (X n ω) (1 / ((k : ℝ) + 1)) := Set.mem_iInter.mp hω k
    rw [mul_one_div] at hmod
    linarith
  have hexists_K : ∀ n j : ℕ, ∃ K : ℕ,
      P.real (A n j K) ≤ P.real {ω | 1 / ((j : ℝ) + 1) ≤ supJump (X n ω)} + 1 / ((n : ℝ) + 1) := by
    intro n j
    have htend : Tendsto (fun k => P (A n j k)) atTop (𝓝 (P (⋂ k, A n j k))) :=
      tendsto_measure_iInter_atTop (fun k => (hA_meas n j k).nullMeasurableSet) (hA_anti n j)
        ⟨0, measure_ne_top P _⟩
    have htend_real : Tendsto (fun k => P.real (A n j k)) atTop (𝓝 (P.real (⋂ k, A n j k))) := by
      have h1 := (ENNReal.continuousAt_toReal (measure_ne_top P (⋂ k, A n j k))).tendsto.comp htend
      simpa [measureReal_def, Function.comp_def] using h1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [Metric.tendsto_atTop] at htend_real
    obtain ⟨K, hK⟩ := htend_real (1 / ((n : ℝ) + 1)) hpos
    refine ⟨K, ?_⟩
    have hdist := hK K le_rfl
    rw [Real.dist_eq] at hdist
    have hsub : P.real (⋂ k, A n j k) ≤ P.real {ω | 1 / ((j : ℝ) + 1) ≤ supJump (X n ω)} :=
      measureReal_mono (hInter_sub n j)
    linarith [(abs_lt.mp hdist).2]
  choose K hK using hexists_K
  let g : ℕ → ℝ := fun n =>
    min (1 / ((n : ℝ) + 1))
      ((Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        (fun j => 1 / ((K n j : ℝ) + 1)))
  have hg_pos : ∀ n : ℕ, 0 < g n := by
    intro n
    apply lt_min (by positivity)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
      (⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ : (Finset.range (n + 1)).Nonempty)
      (fun j => (1 : ℝ) / ((K n j : ℝ) + 1))
    rw [hj]
    positivity
  have hg_le_inv : ∀ n : ℕ, g n ≤ 1 / ((n : ℝ) + 1) := fun n => min_le_left _ _
  have hg_le_K : ∀ n j : ℕ, j ≤ n → g n ≤ 1 / ((K n j : ℝ) + 1) := by
    intro n j hjn
    refine le_trans (min_le_right _ _) ?_
    exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  let h : ℕ → ℝ := Nat.rec (g 0) (fun n prev => min (prev / 2) (g (n + 1)))
  have hh_zero : h 0 = g 0 := rfl
  have hh_succ : ∀ n : ℕ, h (n + 1) = min (h n / 2) (g (n + 1)) := fun _ => rfl
  have hh_pos : ∀ n : ℕ, 0 < h n := by
    intro n
    induction n with
    | zero => rw [hh_zero]; exact hg_pos 0
    | succ n ih => rw [hh_succ]; exact lt_min (by linarith) (hg_pos (n + 1))
  have hh_le_g : ∀ n : ℕ, h n ≤ g n := by
    intro n
    cases n with
    | zero => rw [hh_zero]
    | succ n => rw [hh_succ]; exact min_le_right _ _
  have hh_anti : StrictAnti h := by
    refine strictAnti_nat_of_succ_lt (fun n => ?_)
    rw [hh_succ]
    have h1 := min_le_left (h n / 2) (g (n + 1))
    linarith [hh_pos n]
  have hh_tendsto : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n => le_of_lt (hh_pos n)) (fun n => le_trans (hh_le_g n) (hg_le_inv n)) h1
  refine ⟨h, hh_pos, hh_anti, hh_tendsto, ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm] at hjump ⊢
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  have hjε : 2 / ((j : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have : 2 < ε * (j : ℝ) := by have := (div_lt_iff₀ hε).mp hj; linarith
    nlinarith
  have hjump_j := hjump (1 / ((j : ℝ) + 1)) (by positivity)
  have hbound : ∀ n ≥ j,
      P.real {ω | ε ≤ ‖modulus (X n ω) (h n) - 0‖} ≤
        P.real {ω | 1 / ((j : ℝ) + 1) ≤ ‖supJump (X n ω) - 0‖} + 1 / ((n : ℝ) + 1) := by
    intro n hnj
    have hsub1 : {ω | ε ≤ ‖modulus (X n ω) (h n) - 0‖} ⊆ A n j (K n j) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
      rw [abs_of_nonneg (cadlag_modulus_nonneg (hcad n ω) (hh_pos n))] at hω
      have hhn : h n ≤ 1 / ((K n j : ℝ) + 1) := le_trans (hh_le_g n) (hg_le_K n j hnj)
      have hmono := cadlag_modulus_mono (hcad n ω) (hh_pos n) hhn
      exact lt_of_lt_of_le (lt_of_lt_of_le hjε hω) hmono
    have heq_jump : {ω | 1 / ((j : ℝ) + 1) ≤ supJump (X n ω)} =
        {ω | 1 / ((j : ℝ) + 1) ≤ ‖supJump (X n ω) - 0‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (cadlag_supJump_nonneg (hcad n ω))]
    calc P.real {ω | ε ≤ ‖modulus (X n ω) (h n) - 0‖}
        ≤ P.real (A n j (K n j)) := measureReal_mono hsub1
      _ ≤ P.real {ω | 1 / ((j : ℝ) + 1) ≤ supJump (X n ω)} + 1 / ((n : ℝ) + 1) := hK n j
      _ = P.real {ω | 1 / ((j : ℝ) + 1) ≤ ‖supJump (X n ω) - 0‖} + 1 / ((n : ℝ) + 1) := by
          rw [heq_jump]
  have hrhs_tend : Tendsto (fun n : ℕ =>
      P.real {ω | 1 / ((j : ℝ) + 1) ≤ ‖supJump (X n ω) - 0‖} + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using hjump_j.add h1
  exact squeeze_zero' (Eventually.of_forall (fun n => measureReal_nonneg))
    (eventually_atTop.mpr ⟨j, hbound⟩) hrhs_tend

end OMA_Proof_255539

theorem OMA.solution : type_of% @OMA.S_mo_255539.main := OMA_Proof_255539.main_proof


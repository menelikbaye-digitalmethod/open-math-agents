import OMAStatements.S_mo_138816

/-!
# Proof of mo-138816: Ryff's theorem for continuous functions on `[0, 1]`

Given a continuous function `f : ℝ → ℝ` on `I = [0, 1]`, we construct Ryff's map:
`φ(x) = volume {t ∈ [0, 1] | f(x) < f(t)} + volume {t ∈ [0, x] | f(t) = f(x)}` for `x ∈ [0, 1]`
(and `0` outside `[0, 1]`).

We verify:
1. `φ([0, 1]) ⊆ [0, 1]`.
2. `f(x) = f*(φ(x))` for every `x ∈ [0, 1]`, using continuity of `f` and the intermediate
   value theorem to rule out `gtMeas(y) ≤ φ(x)` for `y < f(x)`.
3. For every `a ∈ ℝ`, `φ ⁻¹' (-∞, a]` is Borel measurable and has `μ`-measure `μ (-∞, a]`,
   where `μ = volume.restrict [0, 1]`. By `measurable_of_Iic` and `Measure.ext_of_Iic`,
   `φ` is measure-preserving.
-/

namespace OMA.Proof_mo138816

open MeasureTheory Set Filter
open scoped Topology

private abbrev I : Set ℝ := Set.Icc (0 : ℝ) 1

private noncomputable def μ : Measure ℝ := volume.restrict I

private lemma isFiniteMeasure_μ : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  simp [μ, I, Real.volume_Icc]

private lemma μ_Iic_of_lt {a : ℝ} (ha : a < 0) : μ (Set.Iic a) = 0 := by
  rw [μ, Measure.restrict_apply measurableSet_Iic]
  have hdisj : Set.Iic a ∩ I = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h1 h2
    linarith
  rw [hdisj, measure_empty]

private lemma μ_Iic_of_one_le {a : ℝ} (ha : 1 ≤ a) : μ (Set.Iic a) = 1 := by
  rw [μ, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic a ∩ I = I := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
    intro hx
    linarith [hx.2]
  rw [hinter, Real.volume_Icc]
  norm_num

private lemma μ_Iic_of_mem {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    μ (Set.Iic a) = ENNReal.ofReal a := by
  rw [μ, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic a ∩ I = Set.Icc 0 a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ha1⟩
  rw [hinter, Real.volume_Icc, sub_zero]

private noncomputable def gtMeas (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (volume {t ∈ I | y < f t}).toReal

private lemma measurable_piecewise_f {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Measurable (Set.piecewise I f 0) :=
  ContinuousOn.measurable_piecewise hf continuous_zero.continuousOn measurableSet_Icc

private lemma measurableSet_gt {f : ℝ → ℝ} (hf : ContinuousOn f I) (y : ℝ) :
    MeasurableSet {t ∈ I | y < f t} := by
  have heq : {t ∈ I | y < f t} = I ∩ (Set.piecewise I f 0) ⁻¹' Set.Ioi y := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · rintro ⟨ht, hft⟩
      exact ⟨ht, by simpa [Set.piecewise_eq_of_mem I f 0 ht] using hft⟩
    · rintro ⟨ht, hft⟩
      exact ⟨ht, by simpa [Set.piecewise_eq_of_mem I f 0 ht] using hft⟩
  rw [heq]
  exact measurableSet_Icc.inter (measurableSet_Ioi.preimage (measurable_piecewise_f hf))

private lemma measurableSet_eq_Icc {f : ℝ → ℝ} (hf : ContinuousOn f I) (x y : ℝ)
    (hx : x ≤ 1) :
    MeasurableSet {t ∈ Set.Icc (0 : ℝ) x | f t = y} := by
  have heq : {t ∈ Set.Icc (0 : ℝ) x | f t = y} =
      Set.Icc (0 : ℝ) x ∩ (Set.piecewise I f 0) ⁻¹' {y} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hft⟩
      have htI : t ∈ I := ⟨ht.1, ht.2.trans hx⟩
      exact ⟨ht, by simpa [Set.piecewise_eq_of_mem I f 0 htI] using hft⟩
    · rintro ⟨ht, hft⟩
      have htI : t ∈ I := ⟨ht.1, ht.2.trans hx⟩
      exact ⟨ht, by simpa [Set.piecewise_eq_of_mem I f 0 htI] using hft⟩
  rw [heq]
  exact measurableSet_Icc.inter ((measurableSet_singleton y).preimage (measurable_piecewise_f hf))

private lemma measurableSet_eq_I {f : ℝ → ℝ} (hf : ContinuousOn f I) (y : ℝ) :
    MeasurableSet {t ∈ I | f t = y} :=
  measurableSet_eq_Icc hf 1 y le_rfl

private lemma gtMeas_nonneg (f : ℝ → ℝ) (y : ℝ) : 0 ≤ gtMeas f y :=
  ENNReal.toReal_nonneg

private lemma gtMeas_le_one (f : ℝ → ℝ) (y : ℝ) : gtMeas f y ≤ 1 := by
  have hsub : {t ∈ I | y < f t} ⊆ I := fun _ ht => ht.1
  have hle : volume {t ∈ I | y < f t} ≤ volume I := measure_mono hsub
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

private lemma gtMeas_antitone (f : ℝ → ℝ) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    gtMeas f y₂ ≤ gtMeas f y₁ := by
  have hsub : {t ∈ I | y₂ < f t} ⊆ {t ∈ I | y₁ < f t} := fun t ⟨ht, h2⟩ => ⟨ht, lt_of_le_of_lt h h2⟩
  have hfin : volume {t ∈ I | y₁ < f t} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun _ ht => ht.1))
    simp [I, Real.volume_Icc]
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

private lemma gtMeas_of_lt_min {f : ℝ → ℝ} (y : ℝ) (hy : ∀ t ∈ I, y < f t) :
    gtMeas f y = 1 := by
  have heq : {t ∈ I | y < f t} = I := Set.ext fun t => ⟨fun ht => ht.1, fun ht => ⟨ht, hy t ht⟩⟩
  rw [gtMeas, heq, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

private lemma gtMeas_of_max_le {f : ℝ → ℝ} (y : ℝ) (hy : ∀ t ∈ I, f t ≤ y) :
    gtMeas f y = 0 := by
  have heq : {t ∈ I | y < f t} = ∅ := Set.ext fun t => by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact hy t
  rw [gtMeas, heq, measure_empty, ENNReal.toReal_zero]

private noncomputable def ryffMap (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ I then gtMeas f (f x) + (volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x}).toReal else 0

private lemma ryffMap_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ ryffMap f x := by
  dsimp [ryffMap]
  split_ifs
  · exact add_nonneg (gtMeas_nonneg f (f x)) ENNReal.toReal_nonneg
  · exact le_rfl

private lemma ryffMap_le_one {f : ℝ → ℝ} (hf : ContinuousOn f I) (x : ℝ) :
    ryffMap f x ≤ 1 := by
  dsimp [ryffMap]
  split_ifs with hx
  · have hA : {t ∈ I | f x < f t} ⊆ I := fun _ ht => ht.1
    have hB : {t ∈ Set.Icc (0 : ℝ) x | f t = f x} ⊆ I := fun t ⟨ht, _⟩ => ⟨ht.1, ht.2.trans hx.2⟩
    have hdisj : Disjoint {t ∈ I | f x < f t} {t ∈ Set.Icc (0 : ℝ) x | f t = f x} :=
      Set.disjoint_left.2 fun t ⟨_, hlt⟩ ⟨_, heq⟩ => absurd heq hlt.ne'
    have hsum : volume {t ∈ I | f x < f t} + volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x} ≤
        volume I := by
      rw [← measure_union hdisj (measurableSet_eq_Icc hf x (f x) hx.2)]
      exact measure_mono (Set.union_subset hA hB)
    have hI : volume I = 1 := by simp [I, Real.volume_Icc]
    have hfin1 : volume {t ∈ I | f x < f t} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [hI]) (measure_mono hA)
    have hfin2 : volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [hI]) (measure_mono hB)
    rw [gtMeas, ← ENNReal.toReal_add hfin1 hfin2]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [hI] using hsum)
  · exact zero_le_one

private lemma ryffMap_mapsTo {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Set.MapsTo (ryffMap f) I I :=
  fun x _ => ⟨ryffMap_nonneg f x, ryffMap_le_one hf x⟩

private lemma exists_min_max_on_I {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    (∃ m ∈ I, ∀ t ∈ I, f m ≤ f t) ∧ (∃ M ∈ I, ∀ t ∈ I, f t ≤ f M) := by
  have hne : I.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨m, hmI, hm⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨M, hMI, hM⟩ := isCompact_Icc.exists_isMaxOn hne hf
  exact ⟨⟨m, hmI, fun t ht => hm ht⟩, ⟨M, hMI, fun t ht => hM ht⟩⟩

private lemma f_eq_rearrangement_ryffMap {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {x : ℝ} (hx : x ∈ I) :
    f x = OMA.S_mo_138816.decreasingRearrangement f (ryffMap f x) := by
  let s := ryffMap f x
  let S : Set ℝ := {y : ℝ | y ∈ f '' I ∧ gtMeas f y ≤ s}
  change f x = sInf S
  have hs_def : s = gtMeas f (f x) + (volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x}).toReal := by
    simp [s, ryffMap, hx]
  have hfx_mem : f x ∈ S := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [hs_def]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hne : S.Nonempty := ⟨f x, hfx_mem⟩
  obtain ⟨⟨m, hmI, hm⟩, _⟩ := exists_min_max_on_I hf
  have hbdd : BddBelow S := ⟨f m, fun y ⟨⟨t, htI, hft⟩, _⟩ => hft ▸ hm t htI⟩
  refine le_antisymm ?_ (csInf_le hbdd hfx_mem)
  refine le_csInf hne fun y ⟨⟨t₁, ht₁I, hft₁⟩, hy_le⟩ => ?_
  by_contra! hlt
  have hmid_val : y < (y + f x) / 2 ∧ (y + f x) / 2 < f x := ⟨by linarith, by linarith⟩
  have hmid_mem : ∃ t₀ ∈ I, f t₀ = (y + f x) / 2 := by
    by_cases htx : t₁ ≤ x
    · have hsub : Set.Icc t₁ x ⊆ I := fun t ht => ⟨ht₁I.1.trans ht.1, ht.2.trans hx.2⟩
      have hmem : (y + f x) / 2 ∈ Set.Icc (f t₁) (f x) := by
        rw [hft₁]; exact ⟨hmid_val.1.le, hmid_val.2.le⟩
      obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc htx (hf.mono hsub) hmem
      exact ⟨t₀, hsub ht₀, hft₀⟩
    · have hxt : x ≤ t₁ := le_of_not_ge htx
      have hsub : Set.Icc x t₁ ⊆ I := fun t ht => ⟨hx.1.trans ht.1, ht.2.trans ht₁I.2⟩
      have hmem : (y + f x) / 2 ∈ Set.Icc (f t₁) (f x) := by
        rw [hft₁]; exact ⟨hmid_val.1.le, hmid_val.2.le⟩
      obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc' hxt (hf.mono hsub) hmem
      exact ⟨t₀, hsub ht₀, hft₀⟩
  obtain ⟨t₀, ht₀I, hft₀⟩ := hmid_mem
  have hε : ∃ δ > 0, ∀ t ∈ I, |t - t₀| < δ → y < f t ∧ f t < f x := by
    have hcont := (hf t₀ ht₀I).tendsto
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 hcont ((f x - y) / 2) (by linarith)
    refine ⟨δ, hδ, fun t htI hdist => ?_⟩
    have hdist' := hball htI (by simpa [Real.dist_eq] using hdist)
    rw [Real.dist_eq, hft₀, abs_sub_lt_iff] at hdist'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hU_sub⟩ := hε
  let a' := max (0 : ℝ) (t₀ - δ / 2)
  let b' := min (1 : ℝ) (t₀ + δ / 2)
  have hab : a' < b' := by
    have h1 : (0 : ℝ) < min 1 (t₀ + δ / 2) := lt_min zero_lt_one (by linarith [ht₀I.1])
    have h2 : t₀ - δ / 2 < min 1 (t₀ + δ / 2) := lt_min (by linarith [ht₀I.2]) (by linarith)
    exact max_lt h1 h2
  let U : Set ℝ := {t ∈ I | y < f t ∧ f t < f x}
  have hIoo_sub : Set.Ioo a' b' ⊆ U := by
    intro t ⟨ht1, ht2⟩
    have htI : t ∈ I := ⟨(le_max_left _ _).trans ht1.le, ht2.le.trans (min_le_left _ _)⟩
    have hdist : |t - t₀| < δ := by
      rw [abs_sub_lt_iff]
      have hl := lt_of_le_of_lt (le_max_right _ _) ht1
      have hr := lt_of_lt_of_le ht2 (min_le_right _ _)
      constructor <;> linarith
    exact ⟨htI, hU_sub t htI hdist⟩
  have hU_meas : MeasurableSet U := by
    have heq : U = {t ∈ I | y < f t} ∩ (I ∩ (Set.piecewise I f 0) ⁻¹' Set.Iio (f x)) := by
      ext t
      simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
      constructor
      · rintro ⟨htI, h1, h2⟩
        exact ⟨⟨htI, h1⟩, htI, by simpa [Set.piecewise_eq_of_mem I f 0 htI] using h2⟩
      · rintro ⟨⟨htI, h1⟩, _, h2⟩
        exact ⟨htI, h1, by simpa [Set.piecewise_eq_of_mem I f 0 htI] using h2⟩
    rw [heq]
    exact (measurableSet_gt hf y).inter
      (measurableSet_Icc.inter (measurableSet_Iio.preimage (measurable_piecewise_f hf)))
  have hU_pos : 0 < (volume U).toReal := by
    have hpos : 0 < volume (Set.Ioo a' b') := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
    have hle : volume U ≤ volume I := measure_mono (fun _ ht => ht.1)
    have hfin : volume U ≠ ⊤ := ne_top_of_le_ne_top (by simp [I, Real.volume_Icc]) hle
    exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hpos (measure_mono hIoo_sub))) hfin
  let A₁ : Set ℝ := {t ∈ I | f x < f t}
  let A₂ : Set ℝ := {t ∈ Set.Icc (0 : ℝ) x | f t = f x}
  have hA₁_sub : A₁ ⊆ {t ∈ I | y < f t} := fun t ⟨htI, hft⟩ => ⟨htI, hlt.trans hft⟩
  have hA₂_sub : A₂ ⊆ {t ∈ I | y < f t} :=
    fun t ⟨ht, hft⟩ => ⟨⟨ht.1, ht.2.trans hx.2⟩, hft.symm ▸ hlt⟩
  have hU_sub_y : U ⊆ {t ∈ I | y < f t} := fun t ⟨htI, h1, _⟩ => ⟨htI, h1⟩
  have hd₁₂ : Disjoint A₁ A₂ := Set.disjoint_left.2 fun t ⟨_, h1⟩ ⟨_, h2⟩ => absurd h2 h1.ne'
  have hd₁U : Disjoint A₁ U := Set.disjoint_left.2 fun t ⟨_, h1⟩ ⟨_, _, h2⟩ => absurd h1 (not_lt.2 h2.le)
  have hd₂U : Disjoint A₂ U := Set.disjoint_left.2 fun t ⟨_, h1⟩ ⟨_, _, h2⟩ => absurd h1 h2.ne
  have hdisj₁₂U : Disjoint (A₁ ∪ A₂) U := Disjoint.union_left hd₁U hd₂U
  have hmA₁ : MeasurableSet A₁ := measurableSet_gt hf (f x)
  have hmA₂ : MeasurableSet A₂ := measurableSet_eq_Icc hf x (f x) hx.2
  have hsum_le : volume A₁ + volume A₂ + volume U ≤ volume {t ∈ I | y < f t} := by
    rw [← measure_union hd₁₂ hmA₂, ← measure_union hdisj₁₂U hU_meas]
    exact measure_mono (Set.union_subset (Set.union_subset hA₁_sub hA₂_sub) hU_sub_y)
  have hfinI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
  have hfA₁ : volume A₁ ≠ ⊤ := ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
  have hfA₂ : volume A₂ ≠ ⊤ :=
    ne_top_of_le_ne_top hfinI (measure_mono (fun t ⟨ht, _⟩ => ⟨ht.1, ht.2.trans hx.2⟩))
  have hfU : volume U ≠ ⊤ := ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
  have hfy : volume {t ∈ I | y < f t} ≠ ⊤ :=
    ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
  have hreal_le : (volume A₁).toReal + (volume A₂).toReal + (volume U).toReal ≤ gtMeas f y := by
    rw [gtMeas, ← ENNReal.toReal_add hfA₁ hfA₂, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfA₁, hfA₂⟩) hfU]
    exact ENNReal.toReal_mono hfy hsum_le
  have hs_eq : (volume A₁).toReal + (volume A₂).toReal = s := hs_def.symm
  rw [hs_eq] at hreal_le
  linarith

private lemma gtMeas_rearrangement_le {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let y₀ := OMA.S_mo_138816.decreasingRearrangement f a
    gtMeas f y₀ ≤ a ∧ ∀ y < y₀, a < gtMeas f y := by
  intro y₀
  let S : Set ℝ := {y : ℝ | y ∈ f '' I ∧ gtMeas f y ≤ a}
  have hy₀_def : y₀ = sInf S := rfl
  obtain ⟨⟨m, hmI, hm⟩, ⟨M, hMI, hM⟩⟩ := exists_min_max_on_I hf
  have hM_mem : f M ∈ S := ⟨⟨M, hMI, rfl⟩, by rw [gtMeas_of_max_le (f M) hM]; exact ha0⟩
  have hbdd : BddBelow S := ⟨f m, fun y ⟨⟨t, htI, hft⟩, _⟩ => hft ▸ hm t htI⟩
  have h_seq_le : ∀ k : ℕ, gtMeas f (y₀ + 1 / ((k : ℝ) + 1)) ≤ a := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : sInf S < y₀ + 1 / ((k : ℝ) + 1) := by linarith
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt ⟨f M, hM_mem⟩ hlt
    exact (gtMeas_antitone f hy_lt.le).trans hyS.2
  have h_le : gtMeas f y₀ ≤ a := by
    let E : ℕ → Set ℝ := fun k => {t ∈ I | y₀ + 1 / ((k : ℝ) + 1) < f t}
    have hmono : Monotone E := by
      intro k₁ k₂ hk t ⟨htI, hlt⟩
      refine ⟨htI, lt_of_le_of_lt ?_ hlt⟩
      have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      gcongr
    have hunion : (⋃ k : ℕ, E k) = {t ∈ I | y₀ < f t} := by
      ext t
      simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, htI, hlt⟩
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨htI, by linarith⟩
      · rintro ⟨htI, hlt⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        refine ⟨k, htI, ?_⟩
        linarith
    have htend := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hunion] at htend
    have hfin : volume {t ∈ I | y₀ < f t} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [I, Real.volume_Icc]) (measure_mono (fun _ ht => ht.1))
    have htend_real := (ENNReal.tendsto_toReal hfin).comp htend
    exact le_of_tendsto htend_real (Eventually.of_forall h_seq_le)
  refine ⟨h_le, fun y hy => ?_⟩
  by_contra! hle
  by_cases hym : y < f m
  · have h1 : gtMeas f y = 1 := gtMeas_of_lt_min y fun t ht => lt_of_lt_of_le hym (hm t ht)
    linarith
  · have hmy : f m ≤ y := le_of_not_gt hym
    have hyM : y ≤ f M := hy.le.trans (hy₀_def ▸ csInf_le hbdd hM_mem)
    have hy_range : y ∈ f '' I := by
      by_cases hmM : m ≤ M
      · have hsub : Set.Icc m M ⊆ I := fun t ht => ⟨hmI.1.trans ht.1, ht.2.trans hMI.2⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hmM (hf.mono hsub) ⟨hmy, hyM⟩
        exact ⟨t, hsub ht, hft⟩
      · have hMm : M ≤ m := le_of_not_ge hmM
        have hsub : Set.Icc M m ⊆ I := fun t ht => ⟨hMI.1.trans ht.1, ht.2.trans hmI.2⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hMm (hf.mono hsub) ⟨hmy, hyM⟩
        exact ⟨t, hsub ht, hft⟩
    have hyS : y ∈ S := ⟨hy_range, hle⟩
    have hy₀_le : y₀ ≤ y := hy₀_def ▸ csInf_le hbdd hyS
    linarith

private lemma ryffMap_preimage_Iic {f : ℝ → ℝ} (hf : ContinuousOn f I) (a : ℝ) :
    MeasurableSet (ryffMap f ⁻¹' Set.Iic a) ∧ μ (ryffMap f ⁻¹' Set.Iic a) = μ (Set.Iic a) := by
  by_cases ha0 : a < 0
  · have heq : ryffMap f ⁻¹' Set.Iic a = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ha0 (ryffMap_nonneg f x)
    rw [heq, μ_Iic_of_lt ha0]
    exact ⟨MeasurableSet.empty, measure_empty⟩
  have ha0' : 0 ≤ a := le_of_not_gt ha0
  by_cases ha1 : 1 ≤ a
  · have heq : ryffMap f ⁻¹' Set.Iic a = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (ryffMap_le_one hf x).trans ha1
    rw [heq, μ_Iic_of_one_le ha1]
    refine ⟨MeasurableSet.univ, ?_⟩
    rw [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]
  have ha1' : a < 1 := lt_of_not_ge ha1
  let y₀ := OMA.S_mo_138816.decreasingRearrangement f a
  obtain ⟨hgt_le, hgt_gt⟩ := gtMeas_rearrangement_le hf ha0' ha1'
  let E : Set ℝ := {t ∈ I | f t = y₀}
  have hmE : MeasurableSet E := measurableSet_eq_I hf y₀
  have hge_le : a ≤ (volume {t ∈ I | y₀ ≤ f t}).toReal := by
    let D : ℕ → Set ℝ := fun k => {t ∈ I | y₀ - 1 / ((k : ℝ) + 1) < f t}
    have hD_meas : ∀ k : ℕ, NullMeasurableSet (D k) volume :=
      fun k => (measurableSet_gt hf (y₀ - 1 / ((k : ℝ) + 1))).nullMeasurableSet
    have hD_anti : Antitone D := by
      intro k₁ k₂ hk t ⟨htI, hlt⟩
      refine ⟨htI, lt_of_le_of_lt ?_ hlt⟩
      have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have h2 : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by gcongr
      linarith
    have hD_fin : ∃ k : ℕ, volume (D k) ≠ ⊤ :=
      ⟨0, ne_top_of_le_ne_top (by simp [I, Real.volume_Icc]) (measure_mono (fun _ ht => ht.1))⟩
    have hinter : (⋂ k : ℕ, D k) = {t ∈ I | y₀ ≤ f t} := by
      ext t
      simp only [Set.mem_iInter, D, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨(h 0).1, ?_⟩
        by_contra! hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        have hkt := (h k).2
        linarith
      · rintro ⟨htI, hle⟩ k
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨htI, by linarith⟩
    have htend := tendsto_measure_iInter_atTop (μ := volume) hD_meas hD_anti hD_fin
    rw [hinter] at htend
    have hfin_ge : volume {t ∈ I | y₀ ≤ f t} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [I, Real.volume_Icc]) (measure_mono (fun _ ht => ht.1))
    have htend_real := (ENNReal.tendsto_toReal hfin_ge).comp htend
    refine ge_of_tendsto htend_real (Eventually.of_forall fun k => ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact (hgt_gt (y₀ - 1 / ((k : ℝ) + 1)) (by linarith)).le
  have hsplit_ge : {t ∈ I | y₀ ≤ f t} = {t ∈ I | y₀ < f t} ∪ E := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, E]
    constructor
    · rintro ⟨htI, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨htI, hlt⟩
      · exact Or.inr ⟨htI, heq.symm⟩
    · rintro (⟨htI, hlt⟩ | ⟨htI, heq⟩)
      · exact ⟨htI, hlt.le⟩
      · exact ⟨htI, heq.ge⟩
  have hdisj_ge : Disjoint {t ∈ I | y₀ < f t} E :=
    Set.disjoint_left.2 fun t ⟨_, h1⟩ ⟨_, h2⟩ => absurd h2 h1.ne'
  have hvol_ge : (volume {t ∈ I | y₀ ≤ f t}).toReal = gtMeas f y₀ + (volume E).toReal := by
    have hfinI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
    have h1 : volume {t ∈ I | y₀ < f t} ≠ ⊤ := ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
    have h2 : volume E ≠ ⊤ := ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
    rw [hsplit_ge, measure_union hdisj_ge hmE, ENNReal.toReal_add h1 h2, gtMeas]
  let r : ℝ := a - gtMeas f y₀
  have hr0 : 0 ≤ r := sub_nonneg.2 hgt_le
  have hrE : r ≤ (volume E).toReal := by linarith
  let g : ℝ → ℝ := fun x => (volume {t ∈ Set.Icc (0 : ℝ) x | f t = y₀}).toReal
  have hg0 : g 0 = 0 := by
    have hsub : {t ∈ Set.Icc (0 : ℝ) 0 | f t = y₀} ⊆ ({0} : Set ℝ) := fun t ⟨ht, _⟩ => by
      simp only [Set.mem_Icc] at ht
      simp only [Set.mem_singleton_iff]
      linarith
    have h0 : volume {t ∈ Set.Icc (0 : ℝ) 0 | f t = y₀} = 0 :=
      measure_mono_null hsub (measure_singleton (0 : ℝ))
    dsimp [g]
    rw [h0]
    simp
  have hg1 : g 1 = (volume E).toReal := rfl
  have hg_mono : MonotoneOn g I := by
    intro x₁ _ x₂ hx₂I h12
    have hsub : {t ∈ Set.Icc (0 : ℝ) x₁ | f t = y₀} ⊆ {t ∈ Set.Icc (0 : ℝ) x₂ | f t = y₀} :=
      fun t ⟨ht, hft⟩ => ⟨⟨ht.1, ht.2.trans h12⟩, hft⟩
    have hfinI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
    have hfin : volume {t ∈ Set.Icc (0 : ℝ) x₂ | f t = y₀} ≠ ⊤ :=
      ne_top_of_le_ne_top hfinI (measure_mono (fun t ⟨ht, _⟩ => ⟨ht.1, ht.2.trans hx₂I.2⟩))
    exact ENNReal.toReal_mono hfin (measure_mono hsub)
  have hg_cont : ContinuousOn g I := by
    rw [Metric.continuousOn_iff]
    intro x hxI ε hε
    refine ⟨ε, hε, fun y hyI hdist => ?_⟩
    have hbound : ∀ u v, u ∈ I → v ∈ I → u ≤ v → g v - g u ≤ v - u := by
      intro u v huI hvI huv
      have hsub_u : {t ∈ Set.Icc (0 : ℝ) u | f t = y₀} ⊆ {t ∈ Set.Icc (0 : ℝ) v | f t = y₀} :=
        fun t ⟨ht, hft⟩ => ⟨⟨ht.1, ht.2.trans huv⟩, hft⟩
      have hdiff : {t ∈ Set.Icc (0 : ℝ) v | f t = y₀} \ {t ∈ Set.Icc (0 : ℝ) u | f t = y₀} ⊆
          Set.Ioc u v := by
        rintro t ⟨⟨ht, hft⟩, hnot⟩
        simp only [Set.mem_ofPred_eq, not_and, Set.mem_Icc] at hnot
        refine ⟨?_, ht.2⟩
        by_contra! hle
        exact hnot ⟨ht.1, hle⟩ hft
      have hm_u : MeasurableSet {t ∈ Set.Icc (0 : ℝ) u | f t = y₀} :=
        measurableSet_eq_Icc hf u y₀ huI.2
      have hm_v : MeasurableSet {t ∈ Set.Icc (0 : ℝ) v | f t = y₀} :=
        measurableSet_eq_Icc hf v y₀ hvI.2
      have hfinI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
      have hfin_u : volume {t ∈ Set.Icc (0 : ℝ) u | f t = y₀} ≠ ⊤ :=
        ne_top_of_le_ne_top hfinI (measure_mono (fun t ⟨ht, _⟩ => ⟨ht.1, ht.2.trans huI.2⟩))
      have hfin_v : volume {t ∈ Set.Icc (0 : ℝ) v | f t = y₀} ≠ ⊤ :=
        ne_top_of_le_ne_top hfinI (measure_mono (fun t ⟨ht, _⟩ => ⟨ht.1, ht.2.trans hvI.2⟩))
      have hmeas_diff : volume {t ∈ Set.Icc (0 : ℝ) v | f t = y₀} -
          volume {t ∈ Set.Icc (0 : ℝ) u | f t = y₀} ≤ volume (Set.Ioc u v) := by
        rw [← measure_sdiff hsub_u hm_u.nullMeasurableSet hfin_u]
        exact measure_mono hdiff
      have htoReal : g v - g u ≤ (volume (Set.Ioc u v)).toReal := by
        dsimp [g]
        rw [← ENNReal.toReal_sub_of_le (measure_mono hsub_u) hfin_v]
        exact ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hmeas_diff
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 huv)] at htoReal
      exact htoReal
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x y with hxy | hyx
    · have h0 : 0 ≤ g y - g x := sub_nonneg.2 (hg_mono hxI hyI hxy)
      rw [abs_of_nonneg h0]
      rw [abs_sub_lt_iff] at hdist
      linarith [hbound x y hxI hyI hxy]
    · have h0 : 0 ≤ g x - g y := sub_nonneg.2 (hg_mono hyI hxI hyx)
      rw [abs_sub_comm, abs_of_nonneg h0]
      rw [abs_sub_lt_iff] at hdist
      linarith [hbound y x hyI hxI hyx]
  let S_r : Set ℝ := {x ∈ I | g x ≤ r}
  have h0Sr : (0 : ℝ) ∈ S_r := ⟨⟨le_rfl, zero_le_one⟩, by rw [hg0]; exact hr0⟩
  have hSr_closed : IsClosed S_r :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let x₁ : ℝ := sSup S_r
  have hx₁_mem : x₁ ∈ S_r :=
    hSr_closed.csSup_mem ⟨0, h0Sr⟩ ⟨1, fun _ hx => hx.1.2⟩
  have hSr_eq : S_r = Set.Icc 0 x₁ := by
    ext x
    constructor
    · intro hxSr
      exact ⟨hxSr.1.1, le_csSup ⟨1, fun _ hy => hy.1.2⟩ hxSr⟩
    · intro ⟨hx0, hxx₁⟩
      have hxI : x ∈ I := ⟨hx0, hxx₁.trans hx₁_mem.1.2⟩
      exact ⟨hxI, (hg_mono hxI hx₁_mem.1 hxx₁).trans hx₁_mem.2⟩
  have hgx₁ : g x₁ = r := by
    refine le_antisymm hx₁_mem.2 ?_
    by_cases hx1 : x₁ = 1
    · rw [hx1, hg1]; exact hrE
    · have hx1_lt : x₁ < 1 := lt_of_le_of_ne hx₁_mem.1.2 hx1
      have hseq : ∀ k : ℕ, r < g (min 1 (x₁ + 1 / ((k : ℝ) + 1))) := by
        intro k
        have hmemI : min 1 (x₁ + 1 / ((k : ℝ) + 1)) ∈ I :=
          ⟨le_min zero_le_one (by linarith [hx₁_mem.1.1, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]),
           min_le_left _ _⟩
        have hgt : x₁ < min 1 (x₁ + 1 / ((k : ℝ) + 1)) :=
          lt_min hx1_lt (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
        by_contra! hle
        have hmemSr : min 1 (x₁ + 1 / ((k : ℝ) + 1)) ∈ S_r := ⟨hmemI, hle⟩
        have hle' := le_csSup ⟨1, fun _ hy => hy.1.2⟩ hmemSr
        linarith
      have htend_pt : Tendsto (fun k : ℕ => min (1 : ℝ) (x₁ + 1 / ((k : ℝ) + 1))) atTop (𝓝 x₁) := by
        have h1 : Tendsto (fun k : ℕ => x₁ + 1 / ((k : ℝ) + 1)) atTop (𝓝 x₁) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := x₁)).add tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).min h1
        simpa only [min_eq_right hx₁_mem.1.2] using h2
      have hwithin : Tendsto (fun k : ℕ => min (1 : ℝ) (x₁ + 1 / ((k : ℝ) + 1))) atTop (𝓝[I] x₁) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨htend_pt, Eventually.of_forall fun k => ⟨le_min zero_le_one (by linarith [hx₁_mem.1.1, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]), min_le_left _ _⟩⟩
      exact ge_of_tendsto ((hg_cont x₁ hx₁_mem.1).tendsto.comp hwithin)
        (Eventually.of_forall fun k => (hseq k).le)
  have hpre_I : {x ∈ I | ryffMap f x ≤ a} = {x ∈ I | y₀ < f x} ∪ (E ∩ Set.Icc 0 x₁) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, E]
    constructor
    · rintro ⟨hxI, hle⟩
      rw [ryffMap, if_pos hxI] at hle
      rcases lt_trichotomy (f x) y₀ with hlt | heq | hgt
      · exfalso
        have hgt' : a < gtMeas f (f x) := hgt_gt (f x) hlt
        linarith [ENNReal.toReal_nonneg (a := volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x})]
      · refine Or.inr ⟨⟨hxI, heq⟩, ⟨hxI.1, ?_⟩⟩
        have hgx : g x ≤ r := by
          dsimp [g, r]
          rw [← heq]
          linarith
        have hxSr : x ∈ S_r := ⟨hxI, hgx⟩
        rw [hSr_eq] at hxSr
        exact hxSr.2
      · exact Or.inl ⟨hxI, hgt⟩
    · rintro (⟨hxI, hgt⟩ | ⟨⟨hxI, heq⟩, ⟨_, hxx₁⟩⟩)
      · refine ⟨hxI, ?_⟩
        rw [ryffMap, if_pos hxI]
        have hA1 : {t ∈ I | f x < f t} ⊆ {t ∈ I | y₀ < f t} :=
          fun t ⟨htI, hft⟩ => ⟨htI, hgt.trans hft⟩
        have hA2 : {t ∈ Set.Icc (0 : ℝ) x | f t = f x} ⊆ {t ∈ I | y₀ < f t} :=
          fun t ⟨ht, hft⟩ => ⟨⟨ht.1, ht.2.trans hxI.2⟩, hft.symm ▸ hgt⟩
        have hdisj : Disjoint {t ∈ I | f x < f t} {t ∈ Set.Icc (0 : ℝ) x | f t = f x} :=
          Set.disjoint_left.2 fun t ⟨_, h1⟩ ⟨_, h2⟩ => absurd h2 h1.ne'
        have hsum : volume {t ∈ I | f x < f t} + volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x} ≤
            volume {t ∈ I | y₀ < f t} := by
          rw [← measure_union hdisj (measurableSet_eq_Icc hf x (f x) hxI.2)]
          exact measure_mono (Set.union_subset hA1 hA2)
        have hfinI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
        have hf1 : volume {t ∈ I | f x < f t} ≠ ⊤ :=
          ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
        have hf2 : volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x} ≠ ⊤ :=
          ne_top_of_le_ne_top hfinI (measure_mono (fun t ⟨ht, _⟩ => ⟨ht.1, ht.2.trans hxI.2⟩))
        have hf0 : volume {t ∈ I | y₀ < f t} ≠ ⊤ :=
          ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
        have hreal : gtMeas f (f x) + (volume {t ∈ Set.Icc (0 : ℝ) x | f t = f x}).toReal ≤ gtMeas f y₀ := by
          rw [gtMeas, gtMeas, ← ENNReal.toReal_add hf1 hf2]
          exact ENNReal.toReal_mono hf0 hsum
        exact hreal.trans hgt_le
      · refine ⟨hxI, ?_⟩
        rw [ryffMap, if_pos hxI, heq]
        have hxSr : x ∈ S_r := hSr_eq ▸ ⟨hxI.1, hxx₁⟩
        have hgx : g x ≤ r := hxSr.2
        dsimp [g, r] at hgx
        linarith
  have hpre_full : ryffMap f ⁻¹' Set.Iic a = {x ∈ I | ryffMap f x ≤ a} ∪ Iᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases hxI : x ∈ I
    · simp [hxI]
    · simp [hxI, ryffMap, ha0']
  have hm_preI : MeasurableSet {x ∈ I | ryffMap f x ≤ a} := by
    rw [hpre_I]
    exact (measurableSet_gt hf y₀).union (hmE.inter measurableSet_Icc)
  refine ⟨?_, ?_⟩
  · rw [hpre_full]
    exact hm_preI.union measurableSet_Icc.compl
  · rw [μ_Iic_of_mem ha0' ha1'.le, μ, Measure.restrict_apply (by rw [hpre_full]; exact hm_preI.union measurableSet_Icc.compl)]
    have hinter : (ryffMap f ⁻¹' Set.Iic a) ∩ I = {x ∈ I | ryffMap f x ≤ a} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [hinter, hpre_I]
    have hdisj_pre : Disjoint {x ∈ I | y₀ < f x} (E ∩ Set.Icc 0 x₁) :=
      Set.disjoint_left.2 fun t ⟨_, h1⟩ ⟨⟨_, h2⟩, _⟩ => absurd h2 h1.ne'
    rw [measure_union hdisj_pre (hmE.inter measurableSet_Icc)]
    have hE_eq : E ∩ Set.Icc 0 x₁ = {t ∈ Set.Icc (0 : ℝ) x₁ | f t = y₀} := by
      ext t
      simp only [Set.mem_inter_iff, E, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, hft⟩, ht1, ht2⟩ => ⟨⟨ht1, ht2⟩, hft⟩,
             fun ⟨⟨ht1, ht2⟩, hft⟩ => ⟨⟨⟨ht1, ht2.trans hx₁_mem.1.2⟩, hft⟩, ht1, ht2⟩⟩
    rw [hE_eq]
    have hfinI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
    have hf1 : volume {x ∈ I | y₀ < f x} ≠ ⊤ :=
      ne_top_of_le_ne_top hfinI (measure_mono (fun _ ht => ht.1))
    have hf2 : volume {t ∈ Set.Icc (0 : ℝ) x₁ | f t = y₀} ≠ ⊤ :=
      ne_top_of_le_ne_top hfinI (measure_mono (fun t ⟨ht, _⟩ => ⟨ht.1, ht.2.trans hx₁_mem.1.2⟩))
    rw [← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_toReal hf2,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    congr 1
    change gtMeas f y₀ + g x₁ = a
    rw [hgx₁]
    dsimp [r]
    ring

private lemma ryffMap_measurePreserving {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    MeasurePreserving (ryffMap f) μ μ := by
  have hmeas : Measurable (ryffMap f) :=
    measurable_of_Iic fun a => (ryffMap_preimage_Iic hf a).1
  refine ⟨hmeas, ?_⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_μ
  have : IsFiniteMeasure (Measure.map (ryffMap f) μ) :=
    Measure.isFiniteMeasure_map μ (ryffMap f)
  refine Measure.ext_of_Iic (Measure.map (ryffMap f) μ) μ fun a => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  exact (ryffMap_preimage_Iic hf a).2

end OMA.Proof_mo138816

theorem OMA.solution : type_of% @OMA.S_mo_138816.main := by
  intro f hf
  refine ⟨OMA.Proof_mo138816.ryffMap f, ?_, ?_, ?_⟩
  · exact OMA.Proof_mo138816.ryffMap_measurePreserving hf
  · exact OMA.Proof_mo138816.ryffMap_mapsTo hf
  · intro x hx
    exact OMA.Proof_mo138816.f_eq_rearrangement_ryffMap hf hx

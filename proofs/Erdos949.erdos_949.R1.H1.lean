import OMAReductions.R_Erdos949_erdos_949_R1

/-!
Proof of `OMA.R_Erdos949_erdos_949_R1.H1`.

Given any Lebesgue null set `S ⊆ ℝ`, we find an open set `U ⊇ S` with `volume U < 1 / 4`,
set `K = Uᶜ` (closed, `K ⊆ Sᶜ`), and let `D ⊆ K` be the set of Lebesgue density points of `K`.
Using Besicovitch's density theorem, `volume (K \ D) = 0`, so `Dᶜ` has measure `< 1 / 4`.
We pick `x₀ ∈ D` with `2 * x₀ ∈ D`, and recursively construct a fast-decaying positive sequence
`δ n` with `δ (n + 1) < δ n / 3` such that all finite subset sums `F n` (starting from `x₀`)
satisfy `F n ⊆ D` and `F n + F n ⊆ D`.
The Cantor set `A = {x₀ + ∑' k, if s k then δ k else 0 | s : ℕ → Bool}` has cardinality `𝔠`
and satisfies `A ⊆ K ⊆ Sᶜ` and `A + A ⊆ K ⊆ Sᶜ` since `K` is closed.
-/

namespace NeonProof

open MeasureTheory Filter Topology Cardinal
open scoped Pointwise ENNReal

/-- `x` is a Lebesgue density point of `K` lying in `K`. -/
def IsDensityPoint (K : Set ℝ) (x : ℝ) : Prop :=
  x ∈ K ∧
    Tendsto (fun r : ℝ => volume (K ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 1)

/-- Almost every point of a closed set `K ⊆ ℝ` is a density point of `K`. -/
lemma volume_diff_density_eq_zero {K : Set ℝ} (hK : IsClosed K) :
    volume (K \ {x | IsDensityPoint K x}) = 0 := by
  have h := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) K
  rw [ae_restrict_iff' hK.measurableSet] at h
  rw [ae_iff] at h
  have hsub : K \ {x | IsDensityPoint K x} ⊆
      {a | ¬(a ∈ K → Tendsto (fun r => volume (K ∩ Metric.closedBall a r) /
        volume (Metric.closedBall a r)) (𝓝[>] 0) (𝓝 1))} := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, IsDensityPoint, not_and] at hx ⊢
    exact fun h1 => hx.2 hx.1 (h1 hx.1)
  exact measure_mono_null hsub h

/-- Near a density point `x` of a closed set `K`, the complement of the density set `D`
occupies arbitrarily small proportion of `(x, x + r)`. -/
lemma eventually_volume_Ioo_inter_compl_lt {K : Set ℝ} (hK : IsClosed K) {x : ℝ}
    (hx : IsDensityPoint K x) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (Set.Ioo x (x + r) ∩ ({z | IsDensityPoint K z})ᶜ) < ENNReal.ofReal (c * r) := by
  set D : Set ℝ := {z | IsDensityPoint K z}
  have hKD : volume (K \ D) = 0 := volume_diff_density_eq_zero hK
  set ε : ℝ := min (c / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hc) (by norm_num)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2ε_le : 2 * ε ≤ c := by
    have := min_le_left (c / 2) (1 / 2)
    linarith
  have h1mε_lt : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  have hev_ratio : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - ε) <
        volume (K ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) :=
    hx.2.eventually (Ioi_mem_nhds h1mε_lt)
  filter_upwards [hev_ratio, self_mem_nhdsWithin] with r hr_ratio hr_pos
  have hr_pos' : 0 < r := hr_pos
  have hball_vol : volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]
    ring_nf
  have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  have h2r_ne_top : ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (2 * r) <
      volume (K ∩ Metric.closedBall x r) := by
    rw [hball_vol] at hr_ratio
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl h2r_pos.ne') (Or.inl h2r_ne_top)).mp hr_ratio
  have hadd_meas : volume (Metric.closedBall x r ∩ K) + volume (Metric.closedBall x r \ K) =
      ENNReal.ofReal (2 * r) := by
    rw [← hball_vol]
    exact measure_inter_add_sdiff (Metric.closedBall x r) hK.measurableSet
  have hadd_real : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (2 * ε * r) = ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
    congr 1
    ring
  have hdiff_lt : volume (Metric.closedBall x r \ K) < ENNReal.ofReal (2 * ε * r) := by
    by_contra hge
    push Not at hge
    have hlt : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * ε * r) <
        volume (Metric.closedBall x r ∩ K) + volume (Metric.closedBall x r \ K) := by
      rw [Set.inter_comm]
      exact ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hmul hge
    rw [hadd_real, hadd_meas] at hlt
    exact lt_irrefl _ hlt
  have hsub : Set.Ioo x (x + r) ∩ Dᶜ ⊆ (Metric.closedBall x r \ K) ∪ (K \ D) := by
    intro z ⟨hz_Ioo, hz_D⟩
    by_cases hzK : z ∈ K
    · exact Or.inr ⟨hzK, hz_D⟩
    · refine Or.inl ⟨?_, hzK⟩
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hz_Ioo.1], by linarith [hz_Ioo.2]⟩
  calc volume (Set.Ioo x (x + r) ∩ Dᶜ)
      ≤ volume ((Metric.closedBall x r \ K) ∪ (K \ D)) := measure_mono hsub
    _ ≤ volume (Metric.closedBall x r \ K) + volume (K \ D) := measure_union_le _ _
    _ = volume (Metric.closedBall x r \ K) := by rw [hKD, add_zero]
    _ < ENNReal.ofReal (2 * ε * r) := hdiff_lt
    _ ≤ ENNReal.ofReal (c * r) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Translation form for `δ ↦ δ + x`. -/
lemma eventually_volume_preimage_add_lt {K : Set ℝ} (hK : IsClosed K) {x : ℝ}
    (hx : IsDensityPoint K x) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (Set.Ioo 0 r ∩ (fun δ => δ + x) ⁻¹' ({z | IsDensityPoint K z})ᶜ) <
        ENNReal.ofReal (c * r) := by
  filter_upwards [eventually_volume_Ioo_inter_compl_lt hK hx hc] with r hr
  have heq : Set.Ioo 0 r ∩ (fun δ => δ + x) ⁻¹' ({z | IsDensityPoint K z})ᶜ =
      (fun δ => δ + x) ⁻¹' (Set.Ioo x (x + r) ∩ ({z | IsDensityPoint K z})ᶜ) := by
    ext δ
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [heq, measure_preimage_add_right volume x]
  exact hr

/-- Affine form for `δ ↦ 2 * δ + x`. -/
lemma eventually_volume_preimage_two_mul_add_lt {K : Set ℝ} (hK : IsClosed K) {x : ℝ}
    (hx : IsDensityPoint K x) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (Set.Ioo 0 r ∩ (fun δ => 2 * δ + x) ⁻¹' ({z | IsDensityPoint K z})ᶜ) <
        ENNReal.ofReal (c * r) := by
  have htend : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun r : ℝ => 2 * r) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos (by norm_num : (0 : ℝ) < 2) hr
  have hev := htend.eventually (eventually_volume_Ioo_inter_compl_lt hK hx hc)
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hr_pos
  have hr_pos' : 0 < r := hr_pos
  have heq : Set.Ioo 0 r ∩ (fun δ => 2 * δ + x) ⁻¹' ({z | IsDensityPoint K z})ᶜ =
      (fun δ => 2 * δ) ⁻¹'
        ((fun t => t + x) ⁻¹' (Set.Ioo x (x + 2 * r) ∩ ({z | IsDensityPoint K z})ᶜ)) := by
    ext δ
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [heq, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0),
    measure_preimage_add_right volume x]
  have habs : |(2 : ℝ)⁻¹| = 1 / 2 := by norm_num
  rw [habs]
  have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  calc ENNReal.ofReal (1 / 2) * volume (Set.Ioo x (x + 2 * r) ∩ ({z | IsDensityPoint K z})ᶜ)
      < ENNReal.ofReal (1 / 2) * ENNReal.ofReal (c * (2 * r)) := by
        rw [mul_comm, mul_comm (ENNReal.ofReal (1 / 2))]
        exact ENNReal.mul_lt_mul_left hhalf_pos.ne' ENNReal.ofReal_ne_top hr
    _ = ENNReal.ofReal (c * r) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- Given a finite set `G` of density points of `K` and a positive bound `B`, there exists
`δ ∈ (0, B)` such that `z + δ` and `z + 2 * δ` remain density points for all `z ∈ G`. -/
lemma exists_shift_density {K : Set ℝ} (hK : IsClosed K) (G : Finset ℝ)
    (hG : ∀ z ∈ G, IsDensityPoint K z) {B : ℝ} (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ < B ∧
      (∀ z ∈ G, IsDensityPoint K (z + δ)) ∧
      (∀ z ∈ G, IsDensityPoint K (z + 2 * δ)) := by
  set D : Set ℝ := {z | IsDensityPoint K z}
  set N : ℝ := (G.card : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  set c : ℝ := 1 / (4 * N)
  have hc_pos : 0 < c := by positivity
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ G,
      volume (Set.Ioo 0 r ∩ (fun δ => δ + z) ⁻¹' Dᶜ) < ENNReal.ofReal (c * r) := by
    rw [Finset.eventually_all]
    intro z hz
    exact eventually_volume_preimage_add_lt hK (hG z hz) hc_pos
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ G,
      volume (Set.Ioo 0 r ∩ (fun δ => 2 * δ + z) ⁻¹' Dᶜ) < ENNReal.ofReal (c * r) := by
    rw [Finset.eventually_all]
    intro z hz
    exact eventually_volume_preimage_two_mul_add_lt hK (hG z hz) hc_pos
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < B :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hB)
  have hall := (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
  obtain ⟨r, hr1, hr2, hrB, hr_pos⟩ := hall
  have hr_pos' : 0 < r := hr_pos
  set Bad : Set ℝ :=
    (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => δ + z) ⁻¹' Dᶜ) ∪
    (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => 2 * δ + z) ⁻¹' Dᶜ)
  have hBad_lt : volume Bad < volume (Set.Ioo 0 r) := by
    have hsum1 : volume (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => δ + z) ⁻¹' Dᶜ) ≤
        (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) := by
      calc volume (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => δ + z) ⁻¹' Dᶜ)
          ≤ ∑ z ∈ G, volume (Set.Ioo 0 r ∩ (fun δ => δ + z) ⁻¹' Dᶜ) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _z ∈ G, ENNReal.ofReal (c * r) :=
            Finset.sum_le_sum fun z hz => le_of_lt (hr1 z hz)
        _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) := by simp
    have hsum2 : volume (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => 2 * δ + z) ⁻¹' Dᶜ) ≤
        (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) := by
      calc volume (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => 2 * δ + z) ⁻¹' Dᶜ)
          ≤ ∑ z ∈ G, volume (Set.Ioo 0 r ∩ (fun δ => 2 * δ + z) ⁻¹' Dᶜ) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _z ∈ G, ENNReal.ofReal (c * r) :=
            Finset.sum_le_sum fun z hz => le_of_lt (hr2 z hz)
        _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) := by simp
    have hbound : (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) +
        (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) < ENNReal.ofReal r := by
      have hcard_eq : (G.card : ℝ≥0∞) = ENNReal.ofReal (G.card : ℝ) := by simp
      rw [hcard_eq, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_lt_ofReal_iff hr_pos').mpr ?_
      have hfrac : (G.card : ℝ) * c < 1 / 2 := by
        dsimp only [c, N]
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    calc volume Bad
        ≤ volume (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => δ + z) ⁻¹' Dᶜ) +
            volume (⋃ z ∈ G, Set.Ioo 0 r ∩ (fun δ => 2 * δ + z) ⁻¹' Dᶜ) := measure_union_le _ _
      _ ≤ (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) +
            (G.card : ℝ≥0∞) * ENNReal.ofReal (c * r) := add_le_add hsum1 hsum2
      _ < ENNReal.ofReal r := hbound
      _ = volume (Set.Ioo 0 r) := by rw [Real.volume_Ioo, sub_zero]
  have hnot_sub : ¬ (Set.Ioo 0 r ⊆ Bad) := fun hsub =>
    not_lt_of_ge (measure_mono hsub) hBad_lt
  obtain ⟨δ, hδ_Ioo, hδ_not_Bad⟩ := Set.not_subset.mp hnot_sub
  refine ⟨δ, hδ_Ioo.1, lt_trans hδ_Ioo.2 hrB, ?_, ?_⟩
  · intro z hz
    by_contra hnot
    apply hδ_not_Bad
    refine Or.inl (Set.mem_iUnion₂.mpr ⟨z, hz, hδ_Ioo, ?_⟩)
    simpa [D, add_comm] using hnot
  · intro z hz
    by_contra hnot
    apply hδ_not_Bad
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨z, hz, hδ_Ioo, ?_⟩)
    simpa [D, add_comm] using hnot

/-- Existence of a starting density point `x₀` such that both `x₀` and `2 * x₀` are density points
of `K`, assuming `volume Kᶜ < 1 / 4`. -/
lemma exists_base_density {K : Set ℝ} (hK : IsClosed K) (hKc : volume Kᶜ < 1 / 4) :
    ∃ x₀ : ℝ, IsDensityPoint K x₀ ∧ IsDensityPoint K (x₀ + x₀) := by
  set D : Set ℝ := {z | IsDensityPoint K z}
  have hKD : volume (K \ D) = 0 := volume_diff_density_eq_zero hK
  have hDc : volume Dᶜ < 1 / 4 := by
    have hsub : Dᶜ ⊆ Kᶜ ∪ (K \ D) := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inr ⟨hxK, hx⟩
      · exact Or.inl hxK
    calc volume Dᶜ ≤ volume (Kᶜ ∪ (K \ D)) := measure_mono hsub
      _ ≤ volume Kᶜ + volume (K \ D) := measure_union_le _ _
      _ = volume Kᶜ := by rw [hKD, add_zero]
      _ < 1 / 4 := hKc
  set Bad : Set ℝ := Dᶜ ∪ (fun x : ℝ => 2 * x) ⁻¹' Dᶜ
  have hBad_lt : volume Bad < volume (Set.Ioo (0 : ℝ) 1) := by
    have hmul : volume ((fun x : ℝ => 2 * x) ⁻¹' Dᶜ) = ENNReal.ofReal (1 / 2) * volume Dᶜ := by
      rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
      have : |(2 : ℝ)⁻¹| = 1 / 2 := by norm_num
      rw [this]
    have hvol1 : volume (Set.Ioo (0 : ℝ) 1) = 1 := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    have hhalf : ENNReal.ofReal (1 / 2) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    calc volume Bad ≤ volume Dᶜ + volume ((fun x : ℝ => 2 * x) ⁻¹' Dᶜ) := measure_union_le _ _
      _ = volume Dᶜ + (1 / 2) * volume Dᶜ := by rw [hmul, hhalf]
      _ ≤ 1 / 4 + (1 / 2) * (1 / 4) :=
          add_le_add (le_of_lt hDc) (mul_le_mul' le_rfl (le_of_lt hDc))
      _ < 1 := by
          have : (1 / 4 : ℝ≥0∞) + (1 / 2) * (1 / 4) = 3 / 8 := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_one]
            simp only [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
              ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
              ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4)
                (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 4))]
            congr 1
            norm_num
          rw [this]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      _ = volume (Set.Ioo (0 : ℝ) 1) := hvol1.symm
  have hnot_sub : ¬ (Set.Ioo (0 : ℝ) 1 ⊆ Bad) := fun hsub =>
    not_lt_of_ge (measure_mono hsub) hBad_lt
  obtain ⟨x₀, _, hx₀⟩ := Set.not_subset.mp hnot_sub
  refine ⟨x₀, ?_, ?_⟩
  · by_contra hnot
    exact hx₀ (Or.inl hnot)
  · have h2 : 2 * x₀ ∈ D := by
      by_contra hnot
      exact hx₀ (Or.inr hnot)
    simpa [D, two_mul] using h2

/-- State maintained at stage `n` of the Cantor construction. -/
structure Step (K : Set ℝ) where
  F : Finset ℝ
  δ : ℝ
  hδ_pos : 0 < δ
  hF : ∀ x ∈ F, IsDensityPoint K x
  hFF : ∀ x ∈ F, ∀ y ∈ F, IsDensityPoint K (x + y)
  hF_shift : ∀ x ∈ F, IsDensityPoint K (x + δ)
  hFF_shift : ∀ x ∈ F, ∀ y ∈ F, IsDensityPoint K (x + y + δ)
  hFF_shift2 : ∀ x ∈ F, ∀ y ∈ F, IsDensityPoint K (x + y + 2 * δ)

/-- Build a `Step K` from a finite set `F` whose elements and pairwise sums are density points
and an upper bound `B > 0` for the shift `δ`. -/
noncomputable def mkStep {K : Set ℝ} (hK : IsClosed K) (F : Finset ℝ)
    (hF : ∀ x ∈ F, IsDensityPoint K x)
    (hFF : ∀ x ∈ F, ∀ y ∈ F, IsDensityPoint K (x + y))
    {B : ℝ} (hB : 0 < B) :
    {s : Step K // s.F = F ∧ s.δ < B} := by
  let G : Finset ℝ := F ∪ (F ×ˢ F).image (fun p => p.1 + p.2)
  have hG : ∀ z ∈ G, IsDensityPoint K z := by
    intro z hz
    simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hz
    rcases hz with hz | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    · exact hF z hz
    · exact hFF x hx y hy
  have hex := exists_shift_density hK G hG hB
  refine ⟨⟨F, Classical.choose hex, (Classical.choose_spec hex).1, hF, hFF, ?_, ?_, ?_⟩,
    rfl, (Classical.choose_spec hex).2.1⟩
  · intro x hx
    exact (Classical.choose_spec hex).2.2.1 x (Finset.mem_union_left _ hx)
  · intro x hx y hy
    refine (Classical.choose_spec hex).2.2.1 (x + y) (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  · intro x hx y hy
    refine (Classical.choose_spec hex).2.2.2 (x + y) (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

/-- Advance one step in the Cantor construction, shrinking the step size by a factor `< 1 / 3`. -/
noncomputable def nextStep {K : Set ℝ} (hK : IsClosed K) (s : Step K) :
    {s' : Step K // s'.F = s.F ∪ s.F.image (· + s.δ) ∧ s'.δ < s.δ / 3} := by
  let F' : Finset ℝ := s.F ∪ s.F.image (· + s.δ)
  have hF' : ∀ x ∈ F', IsDensityPoint K x := by
    intro x hx
    simp only [F', Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact s.hF x hx
    · exact s.hF_shift a ha
  have hFF' : ∀ x ∈ F', ∀ y ∈ F', IsDensityPoint K (x + y) := by
    intro x hx y hy
    simp only [F', Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with hx | ⟨a, ha, rfl⟩ <;> rcases hy with hy | ⟨b, hb, rfl⟩
    · exact s.hFF x hx y hy
    · have : x + (b + s.δ) = x + b + s.δ := by ring
      rw [this]
      exact s.hFF_shift x hx b hb
    · have : a + s.δ + y = a + y + s.δ := by ring
      rw [this]
      exact s.hFF_shift a ha y hy
    · have : a + s.δ + (b + s.δ) = a + b + 2 * s.δ := by ring
      rw [this]
      exact s.hFF_shift2 a ha b hb
  exact mkStep hK F' hF' hFF' (by linarith [s.hδ_pos])

/-- Recursive sequence of steps starting from `{x₀}`. -/
noncomputable def stepSeq {K : Set ℝ} (hK : IsClosed K) {x₀ : ℝ}
    (hx₀ : IsDensityPoint K x₀) (hx₀2 : IsDensityPoint K (x₀ + x₀)) : ℕ → Step K
  | 0 => (mkStep hK {x₀}
      (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hx₀)
      (by intro x hx y hy; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hx₀2)
      zero_lt_one).1
  | n + 1 => (nextStep hK (stepSeq hK hx₀ hx₀2 n)).1

/-- Main theorem for any closed set `K ⊆ ℝ` with `volume Kᶜ < 1 / 4`: there is a continuum-sized
Cantor set `A ⊆ K` with `A + A ⊆ K`. -/
lemma exists_cantor_in_closed {K : Set ℝ} (hK : IsClosed K) (hKc : volume Kᶜ < 1 / 4) :
    ∃ A ⊆ K, #A = 𝔠 ∧ A + A ⊆ K := by
  obtain ⟨x₀, hx₀, hx₀2⟩ := exists_base_density hK hKc
  let seq : ℕ → Step K := stepSeq hK hx₀ hx₀2
  let δ : ℕ → ℝ := fun n => (seq n).δ
  let F : ℕ → Finset ℝ := fun n => (seq n).F
  have hδ_pos : ∀ n, 0 < δ n := fun n => (seq n).hδ_pos
  have hδ_step : ∀ n, δ (n + 1) < δ n / 3 := fun n =>
    (nextStep hK (seq n)).2.2
  have hF0 : F 0 = {x₀} :=
    (mkStep hK {x₀}
      (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hx₀)
      (by intro x hx y hy; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hx₀2)
      zero_lt_one).2.1
  have hF_succ : ∀ n, F (n + 1) = F n ∪ (F n).image (· + δ n) := fun n =>
    (nextStep hK (seq n)).2.1
  have hδ_decay : ∀ n k, δ (n + k) ≤ (1 / 3 : ℝ) ^ k * δ n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : δ (n + (k + 1)) ≤ δ (n + k) / 3 := le_of_lt (hδ_step (n + k))
      have h2 : δ (n + k) / 3 ≤ ((1 / 3 : ℝ) ^ k * δ n) / 3 := by linarith
      calc δ (n + (k + 1)) ≤ ((1 / 3 : ℝ) ^ k * δ n) / 3 := le_trans h1 h2
        _ = (1 / 3 : ℝ) ^ (k + 1) * δ n := by rw [pow_succ]; ring
  have hδ_summable : Summable δ := by
    have hgeom : Summable (fun k : ℕ => (1 / 3 : ℝ) ^ k * δ 0) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (δ 0)
    refine Summable.of_nonneg_of_le (fun k => le_of_lt (hδ_pos k)) (fun k => ?_) hgeom
    simpa using hδ_decay 0 k
  let term : (ℕ → Bool) → ℕ → ℝ := fun s k => if s k then δ k else 0
  have hterm_nonneg : ∀ s k, 0 ≤ term s k := by
    intro s k
    dsimp only [term]
    split_ifs
    · exact le_of_lt (hδ_pos k)
    · exact le_rfl
  have hterm_le : ∀ s k, term s k ≤ δ k := by
    intro s k
    dsimp only [term]
    split_ifs
    · exact le_rfl
    · exact le_of_lt (hδ_pos k)
  have hterm_summable : ∀ s, Summable (term s) := fun s =>
    Summable.of_nonneg_of_le (hterm_nonneg s) (hterm_le s) hδ_summable
  let g : (ℕ → Bool) → ℝ := fun s => x₀ + ∑' k, term s k
  let psum : (ℕ → Bool) → ℕ → ℝ := fun s N => x₀ + ∑ k ∈ Finset.range N, term s k
  have hpsum_mem : ∀ s N, psum s N ∈ F N := by
    intro s N
    induction N with
    | zero =>
      simp [psum, hF0]
    | succ N ih =>
      have hstep : psum s (N + 1) = psum s N + term s N := by
        simp only [psum, Finset.sum_range_succ]
        ring
      rw [hstep, hF_succ N]
      dsimp only [term]
      cases h : s N
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Finset.mem_union_left _ ih
      · simp only [↓reduceIte]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨psum s N, ih, rfl⟩)
  have hpsum_tendsto : ∀ s, Tendsto (psum s) atTop (𝓝 (g s)) := fun s =>
    ((hterm_summable s).hasSum.tendsto_sum_nat).const_add x₀
  have hg_mem : ∀ s, g s ∈ K := fun s =>
    hK.mem_of_tendsto (hpsum_tendsto s)
      (Eventually.of_forall fun N => ((seq N).hF (psum s N) (hpsum_mem s N)).1)
  have hg_add_mem : ∀ s t, g s + g t ∈ K := fun s t =>
    hK.mem_of_tendsto ((hpsum_tendsto s).add (hpsum_tendsto t))
      (Eventually.of_forall fun N =>
        ((seq N).hFF (psum s N) (hpsum_mem s N) (psum t N) (hpsum_mem t N)).1)
  have hg_lt_of_diff : ∀ {s t : ℕ → Bool} {n : ℕ},
      (∀ k < n, s k = t k) → s n = false → t n = true → g s < g t := by
    intro s t n hagree hs ht
    dsimp only [g]
    have hsplit_s := (hterm_summable s).sum_add_tsum_nat_add (n + 1)
    have hsplit_t := (hterm_summable t).sum_add_tsum_nat_add (n + 1)
    rw [← hsplit_s, ← hsplit_t, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpref : ∑ k ∈ Finset.range n, term s k = ∑ k ∈ Finset.range n, term t k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [term, hagree k (Finset.mem_range.mp hk)]
    have hsn : term s n = 0 := by simp [term, hs]
    have htn : term t n = δ n := by simp [term, ht]
    rw [hpref, hsn, htn]
    have htail_t_nonneg : 0 ≤ ∑' j, term t (j + (n + 1)) :=
      tsum_nonneg fun j => hterm_nonneg t (j + (n + 1))
    have hgeom_sum : Summable (fun j : ℕ => (1 / 3 : ℝ) ^ j * (δ n / 3)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (δ n / 3)
    have htail_s_sum : Summable (fun j : ℕ => term s (j + (n + 1))) :=
      (hterm_summable s).comp_injective (add_left_injective (n + 1))
    have htail_s_le : ∑' j, term s (j + (n + 1)) ≤ δ n / 2 := by
      have hle_pt : ∀ j : ℕ, term s (j + (n + 1)) ≤ (1 / 3 : ℝ) ^ j * (δ n / 3) := by
        intro j
        calc term s (j + (n + 1)) ≤ δ (j + (n + 1)) := hterm_le s _
          _ = δ (n + (j + 1)) := by congr 1; ring
          _ ≤ (1 / 3 : ℝ) ^ (j + 1) * δ n := hδ_decay n (j + 1)
          _ = (1 / 3 : ℝ) ^ j * (δ n / 3) := by rw [pow_succ]; ring
      calc ∑' j, term s (j + (n + 1))
          ≤ ∑' j, (1 / 3 : ℝ) ^ j * (δ n / 3) :=
            htail_s_sum.tsum_le_tsum hle_pt hgeom_sum
        _ = (∑' j : ℕ, (1 / 3 : ℝ) ^ j) * (δ n / 3) := tsum_mul_right
        _ = (1 - (1 / 3 : ℝ))⁻¹ * (δ n / 3) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = δ n / 2 := by ring
    linarith [hδ_pos n]
  have hg_inj : Function.Injective g := by
    intro s t hst
    by_contra hne
    have hex : ∃ k, s k ≠ t k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    classical
    let n : ℕ := Nat.find hex
    have hn_diff : s n ≠ t n := Nat.find_spec hex
    have hn_agree : ∀ k < n, s k = t k := fun k hk => by
      by_contra h
      exact Nat.find_min hex hk h
    cases hs : s n <;> cases ht : t n
    · exact hn_diff (hs.trans ht.symm)
    · exact ne_of_lt (hg_lt_of_diff hn_agree hs ht) hst
    · exact ne_of_gt (hg_lt_of_diff (fun k hk => (hn_agree k hk).symm) ht hs) hst
    · exact hn_diff (hs.trans ht.symm)
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact hg_mem s
  · rw [Cardinal.mk_range_eq g hg_inj]
    simp [Cardinal.two_power_aleph0]
  · rw [Set.add_subset_iff]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact hg_add_mem s t

end NeonProof

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R1.H1 := by
  intro S _ hnull _ _
  have hlt : MeasureTheory.volume S < (1 / 4 : ENNReal) := by
    rw [hnull]
    exact ENNReal.div_pos one_ne_zero (by norm_num)
  obtain ⟨U, hSU, hU_open, hU_vol⟩ := Set.exists_isOpen_lt_of_lt S (1 / 4 : ENNReal) hlt
  have hK_closed : IsClosed Uᶜ := hU_open.isClosed_compl
  have hKc_vol : MeasureTheory.volume (Uᶜ)ᶜ < (1 / 4 : ENNReal) := by
    simpa only [compl_compl] using hU_vol
  obtain ⟨A, hAK, hA_card, hAAK⟩ := NeonProof.exists_cantor_in_closed hK_closed hKc_vol
  have hKS : Uᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr hSU
  exact ⟨A, hAK.trans hKS, hA_card, hAAK.trans hKS⟩

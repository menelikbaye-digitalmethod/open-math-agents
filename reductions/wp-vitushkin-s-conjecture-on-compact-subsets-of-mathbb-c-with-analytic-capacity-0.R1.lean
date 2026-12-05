import OMAStatements.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

-- Reduction wp-vitushkin-s-conjecture-on-compact-subsets-of-mathbb-c-with-analytic-capacity-0.R1 of Vitushkin's conjecture

/-!
Vitushkin's conjecture (zero analytic capacity implies zero Favard length), step R1: unconditional
proof of empty interior for sets of zero analytic capacity, complete resolution of all countable
compact sets, finiteness of Favard length for every compact set, and the `1`-dimensional Hausdorff
measure split (`μH[1] K < ⊤` versus `μH[1] K = ⊤`).

What this file proves unconditionally:
1. Empty-Interior Theorem (`interior_eq_empty_of_zeroAnalyticCapacity`):
   Whenever `ZeroAnalyticCapacity K` holds, `interior K = ∅`: if `Metric.closedBall z₀ r ⊆ K` with
   `0 < r`, the Cauchy kernel `f z = r / (z - z₀)` is holomorphic on `Kᶜ`, bounded in norm by `1`
   off `K`, and vanishes at `cocompact ℂ`, yet satisfies `z * f z → r ≠ 0` along `cocompact ℂ`,
   contradicting `ZeroAnalyticCapacity K`.
2. Countable Compact Sets (`favardLength_eq_zero_of_countable`):
   Every countable set `K ⊆ ℂ` has countable orthogonal projections `projection θ '' K`, hence zero
   `1`-dimensional Lebesgue measure in every direction and `favardLength K = 0`.
3. Finiteness and Monotonicity of Favard Length (`favardLength_mono` and
   `favardLength_lt_top_of_isCompact`):
   `K₁ ⊆ K₂` implies `favardLength K₁ ≤ favardLength K₂`, and any compact `K ⊆ ℂ` has
   `favardLength K < ⊤` via boundedness `|projection θ z| ≤ 2 * R`.

Remaining two-way Hausdorff-measure split (`IsCompact K`, `ZeroAnalyticCapacity K`,
`interior K = ∅`, `¬ K.Countable`, `favardLength K < ⊤`):
* `H1`: Finite `1`-dimensional Hausdorff measure (`μH[1] K < ⊤`) — proved theorem (Calderon 1977 /
  Besicovitch projection theorem and Guy David 1998, Rev. Mat. Iberoam. 14: 369-479).
* `H2`: Infinite `1`-dimensional Hausdorff measure (`μH[1] K = ⊤`) — the remaining open direction
  of Vitushkin's conjecture.
-/

open Filter MeasureTheory Set OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0
open scoped ENNReal Topology

namespace OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1

/-- Every subset of `ℂ` with zero analytic capacity has empty interior. -/
private lemma interior_eq_empty_of_zeroAnalyticCapacity {K : Set ℂ}
    (hcap : ZeroAnalyticCapacity K) : interior K = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z₀ hz₀
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀) with ⟨ε, hε, hball⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcball : Metric.closedBall z₀ r ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  let f : ℂ → ℂ := (fun _ => (r : ℂ)) / fun z => z - z₀
  have hr_lt_of_notMem : ∀ z ∉ K, r < ‖z - z₀‖ := by
    intro z hzK
    have hnot_cb : z ∉ Metric.closedBall z₀ r := fun h => hzK (hcball h)
    rw [Metric.mem_closedBall, dist_eq_norm] at hnot_cb
    exact lt_of_not_ge hnot_cb
  have han : AnalyticOnNhd ℂ f Kᶜ := by
    intro z hzK
    have hlt : r < ‖z - z₀‖ := hr_lt_of_notMem z hzK
    have hne : z - z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      linarith
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hne
  have hbound : ∀ z ∉ K, ‖f z‖ ≤ 1 := by
    intro z hzK
    have hlt : r < ‖z - z₀‖ := hr_lt_of_notMem z hzK
    have hpos_norm : 0 < ‖z - z₀‖ := lt_trans hr hlt
    change ‖(r : ℂ) / (z - z₀)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_le_one hpos_norm).mpr hlt.le
  have hnorm_sub : Tendsto (fun z : ℂ => ‖z - z₀‖) (cocompact ℂ) atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (Filter.eventually_ge_atTop (b + ‖z₀‖))] with z hz
    have htri : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
    linarith
  have hf0 : Tendsto f (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun z : ℂ => ‖f z‖) = fun z : ℂ => r / ‖z - z₀‖ := by
      funext z
      change ‖(r : ℂ) / (z - z₀)‖ = r / ‖z - z₀‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [hnorm_eq]
    exact tendsto_const_nhds.div_atTop hnorm_sub
  have hzf_r : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 (r : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hev : (fun z : ℂ => (‖z₀‖ * r) / ‖z - z₀‖) =ᶠ[cocompact ℂ]
        fun z : ℂ => ‖z * f z - (r : ℂ)‖ := by
      filter_upwards [hnorm_sub.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with z hz1
      have hne : z - z₀ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hz1
        linarith
      have halg : z * ((r : ℂ) / (z - z₀)) - (r : ℂ) = (z₀ * (r : ℂ)) / (z - z₀) := by
        field_simp [hne]
        ring
      change (‖z₀‖ * r) / ‖z - z₀‖ = ‖z * ((r : ℂ) / (z - z₀)) - (r : ℂ)‖
      rw [halg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (tendsto_const_nhds.div_atTop hnorm_sub).congr' hev
  have hseq : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cocompact ℂ) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro S hS
    rcases isBounded_iff_forall_norm_le.mp hS.isBounded with ⟨C, hC⟩
    rcases exists_nat_gt C with ⟨N, hN⟩
    filter_upwards [Filter.eventually_ge_atTop N] with n hn hmem
    have hle : ‖(n : ℂ)‖ ≤ C := hC (n : ℂ) hmem
    rw [Complex.norm_natCast] at hle
    have hnC : C < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    linarith
  have hr0 : (r : ℂ) = 0 :=
    tendsto_nhds_unique (hzf_r.comp hseq) ((hcap f han hbound hf0).comp hseq)
  have hr_real0 : r = 0 := by exact_mod_cast hr0
  linarith

/-- Every countable subset of `ℂ` has Favard length `0`. -/
private lemma favardLength_eq_zero_of_countable {K : Set ℂ} (hcnt : K.Countable) :
    favardLength K = 0 := by
  unfold favardLength
  have hvol : ∀ θ : ℝ, volume (projection θ '' K) = 0 := fun θ =>
    Set.Countable.measure_zero (hcnt.image (projection θ)) volume
  simp [hvol]

/-- Favard length is monotone under set inclusion. -/
private lemma favardLength_mono {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂) :
    favardLength K₁ ≤ favardLength K₂ := by
  unfold favardLength
  exact MeasureTheory.lintegral_mono fun θ =>
    MeasureTheory.measure_mono (Set.image_mono hsub)

/-- Every compact subset of `ℂ` has finite Favard length (`favardLength K < ⊤`). -/
private lemma favardLength_lt_top_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    favardLength K < ⊤ := by
  rcases isBounded_iff_forall_norm_le.mp hK.isBounded with ⟨C, hC⟩
  let R : ℝ := max C 0
  have hR0 : 0 ≤ R := le_max_right C 0
  have hproj_le : ∀ θ : ℝ, volume (projection θ '' K) ≤ ENNReal.ofReal (4 * R) := by
    intro θ
    have hsub : projection θ '' K ⊆ Set.Icc (-(2 * R)) (2 * R) := by
      rintro y ⟨z, hzK, rfl⟩
      have hzR : ‖z‖ ≤ R := (hC z hzK).trans (le_max_left C 0)
      have habs : |projection θ z| ≤ 2 * R := by
        unfold projection
        have h1 : |z.re * Real.cos θ + z.im * Real.sin θ| ≤
            |z.re * Real.cos θ| + |z.im * Real.sin θ| := abs_add_le _ _
        rw [abs_mul, abs_mul] at h1
        have hre : |z.re| * |Real.cos θ| ≤ R * 1 :=
          mul_le_mul ((Complex.abs_re_le_norm z).trans hzR) (Real.abs_cos_le_one θ)
            (abs_nonneg _) hR0
        have him : |z.im| * |Real.sin θ| ≤ R * 1 :=
          mul_le_mul ((Complex.abs_im_le_norm z).trans hzR) (Real.abs_sin_le_one θ)
            (abs_nonneg _) hR0
        linarith
      exact abs_le.mp habs
    calc
      volume (projection θ '' K) ≤ volume (Set.Icc (-(2 * R)) (2 * R)) :=
        MeasureTheory.measure_mono hsub
      _ = ENNReal.ofReal (2 * R - -(2 * R)) := Real.volume_Icc
      _ = ENNReal.ofReal (4 * R) := by ring_nf
  have hle : favardLength K ≤
      ∫⁻ _θ in Ico 0 Real.pi, ENNReal.ofReal (4 * R) := by
    unfold favardLength
    exact MeasureTheory.lintegral_mono hproj_le
  rw [MeasureTheory.setLIntegral_const, Real.volume_Ico, sub_zero] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Finite-length case (`μH[1] K < ⊤`): proved theorem by Calderon (1977) / Besicovitch projection
theorem and Guy David (1998, Rev. Mat. Iberoam. 14: 369-479). -/
def H1 : Prop :=
  ∀ K : Set ℂ, IsCompact K → ZeroAnalyticCapacity K →
    interior K = ∅ → ¬ K.Countable → favardLength K < ⊤ →
    μH[1] K < ⊤ → favardLength K = 0

/-- Infinite-length case (`μH[1] K = ⊤`): the remaining open direction of Vitushkin's conjecture
for uncountable nowhere-dense compact subsets of `ℂ` of infinite `1`-dimensional Hausdorff measure. -/
def H2 : Prop :=
  ∀ K : Set ℂ, IsCompact K → ZeroAnalyticCapacity K →
    interior K = ∅ → ¬ K.Countable → favardLength K < ⊤ →
    μH[1] K = ⊤ → favardLength K = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0.main := by
  intro h1 h2 K hK hcap
  by_cases hcnt : K.Countable
  · exact favardLength_eq_zero_of_countable hcnt
  · have hint : interior K = ∅ := interior_eq_empty_of_zeroAnalyticCapacity hcap
    have hfin : favardLength K < ⊤ := favardLength_lt_top_of_isCompact hK
    by_cases hH : μH[1] K = ⊤
    · exact h2 K hK hcap hint hcnt hfin hH
    · exact h1 K hK hcap hint hcnt hfin (lt_top_iff_ne_top.mpr hH)

end OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1

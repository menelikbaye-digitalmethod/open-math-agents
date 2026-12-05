import OMAStatements.S_mo_362650
import Mathlib

/-!
Disproof of MathOverflow 362650 as stated: both claims fail for every nonempty bounded open
`Ω`, in every dimension.

The constant function `1` is in `L^∞(Ω)`. For every `δ > 0` the open set `Ω ∩ {u < δ}` is
nonempty, hence of positive volume: if `∂Ω ≠ ∅` some point of `Ω` lies within `δ` of the
boundary, and if `∂Ω = ∅` then `u ≡ 0`. So neither `1 ≤ c u²` nor `1 ≤ c u` can hold a.e. on
`Ω`. Hence `1 ∉ (L^p(Ω))_{u²}`, and `1` is not a.e. equal on `Ω` to any `f` with `|f| ≤ c u`.
-/

open MeasureTheory
open OMA.S_mo_362650

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362650.main) := by
  rintro ⟨n, Ω, hΩo, -, hΩne, hcl⟩
  have key : ∀ δ : ℝ, 0 < δ → 0 < volume (Ω ∩ {x | u Ω x < δ}) := by
    intro δ hδ
    apply IsOpen.measure_pos
    · exact hΩo.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
    · rcases (frontier Ω).eq_empty_or_nonempty with he | ⟨y, hy⟩
      · obtain ⟨x, hx⟩ := hΩne
        refine ⟨x, hx, ?_⟩
        show Metric.infDist x (frontier Ω) < δ
        rw [he, Metric.infDist_empty]
        exact hδ
      · obtain ⟨x, hxΩ, hxy⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hy) δ hδ
        refine ⟨x, hxΩ, ?_⟩
        show Metric.infDist x (frontier Ω) < δ
        calc Metric.infDist x (frontier Ω) ≤ dist x y := Metric.infDist_le_dist_of_mem hy
          _ = dist y x := dist_comm _ _
          _ < δ := hxy
  have contra : ∀ F : ℝ → ℝ, (∃ δ > 0, ∀ t, 0 ≤ t → t < δ → F t < 1) →
      ¬ ∀ᵐ x ∂(volume.restrict Ω), 1 ≤ F (u Ω x) := by
    rintro F ⟨δ, hδ, hF⟩ hae
    rw [ae_restrict_iff' hΩo.measurableSet, ae_iff] at hae
    have hsub : Ω ∩ {x | u Ω x < δ} ⊆ {x | ¬ (x ∈ Ω → 1 ≤ F (u Ω x))} := by
      rintro x ⟨hxΩ, hxu⟩
      simp only [Set.mem_setOf_eq, not_forall, not_le]
      exact ⟨hxΩ, hF _ (Metric.infDist_nonneg) hxu⟩
    have := measure_mono_null hsub hae
    exact (key δ hδ).ne' this
  have hone : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) ⊤ (volume.restrict Ω) :=
    memLp_top_const 1
  rcases hcl with ⟨p, -, -, hC⟩ | hC
  · obtain ⟨-, c, hc0, hae⟩ := (hC fun _ => (1 : ℝ)).mpr hone
    refine contra (fun t => c * t ^ 2) ⟨min 1 (1 / (c + 1)), by positivity, fun t ht0 ht => ?_⟩ ?_
    · have ht1 : t < 1 := lt_of_lt_of_le ht (min_le_left _ _)
      have ht2 : t < 1 / (c + 1) := lt_of_lt_of_le ht (min_le_right _ _)
      have hct : c * t < 1 := by
        rw [lt_div_iff₀ (by positivity)] at ht2
        nlinarith
      have : c * t ^ 2 ≤ c * t := by
        have : t ^ 2 ≤ t := by nlinarith
        exact mul_le_mul_of_nonneg_left this hc0
      linarith
    · filter_upwards [hae] with x hx
      simpa using hx
  · obtain ⟨f, -, -, ⟨c, hc0, hfb⟩, hgf⟩ := (hC fun _ => (1 : ℝ)).mp hone
    refine contra (fun t => c * t) ⟨1 / (c + 1), by positivity, fun t ht0 ht => ?_⟩ ?_
    · rw [lt_div_iff₀ (by positivity)] at ht
      nlinarith
    · filter_upwards [hgf, ae_restrict_mem hΩo.measurableSet] with x h1 hx
      have h2 := hfb x hx
      have : (1 : ℝ) = f x := h1
      rw [← this, abs_one] at h2
      exact h2

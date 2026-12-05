import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# The easy case of Sard: a `C¹` map from a sigma-compact manifold onto a manifold does not raise
the dimension

AI-assisted: written with Claude Code.

Step H2 of the reduction Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H1.R1.

Mathematics: A. Sard, The measure of the critical values of differentiable maps, Bull. Amer.
Math. Soc. 48 (1942), 883-890, in its easy case; J. M. Lee, Introduction to Smooth Manifolds,
2nd ed., Corollary 6.11 (number from memory). The proof here uses Hausdorff dimension instead of
measure: a `C¹` map is locally Lipschitz, so it does not raise Hausdorff dimension
(Mathlib, `dimH_image_le_of_locally_lipschitzOn`), and a nonempty open subset of `ℝ^b` has
Hausdorff dimension `b` (Mathlib, `Real.dimH_of_mem_nhds`).

Suppose `a < b`. Fix a chart `ψ` of `N`. By sigma-compactness, countably many chart domains cover
`M`. Read in one of these charts and in `ψ`, the map `f` is `C¹` on a subset of `ℝ^a`, so the image
has Hausdorff dimension at most `a`. Since `f` is onto, the open set `ψ.target` of `ℝ^b` is the
countable union of these images, so its dimension is at most `a`, but it equals `b`.
-/

open Set Topology MeasureTheory
open scoped Manifold ContDiff

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro a b M N _ _ _ _ _ _ _ _ f hf hsurj
  by_contra hlt
  rw [not_le] at hlt
  have : IsManifold (𝓡 a) 1 M := IsManifold.of_le (n := ω) le_top
  have : IsManifold (𝓡 b) 1 N := IsManifold.of_le (n := ω) le_top
  obtain ⟨y₀⟩ := (inferInstance : Nonempty N)
  set ψ := extChartAt (𝓡 b) y₀ with hψ
  -- countably many chart domains cover `M`
  obtain ⟨s, hsc, hsU⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (chartAt (EuclideanSpace ℝ (Fin a)) x).source)
    (fun x => chart_source_mem_nhds _ x)
  let S : M → Set (EuclideanSpace ℝ (Fin a)) := fun x =>
    (extChartAt (𝓡 a) x).target ∩ (extChartAt (𝓡 a) x).symm ⁻¹' (f ⁻¹' ψ.source)
  let g : M → EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b) := fun x =>
    ψ ∘ f ∘ (extChartAt (𝓡 a) x).symm
  -- the chart image of `N` is covered by the images of the coordinate expressions of `f`
  have hcov : ψ.target ⊆ ⋃ x ∈ s, g x '' S x := by
    intro w hw
    obtain ⟨m, hm⟩ := hsurj (ψ.symm w)
    have hmU : m ∈ ⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin a)) x).source := by
      rw [hsU]; trivial
    obtain ⟨x, hxs, hmx⟩ := mem_iUnion₂.mp hmU
    have hmx' : m ∈ (extChartAt (𝓡 a) x).source := by rwa [extChartAt_source]
    refine mem_iUnion₂.mpr ⟨x, hxs, extChartAt (𝓡 a) x m, ⟨?_, ?_⟩, ?_⟩
    · exact (extChartAt (𝓡 a) x).map_source hmx'
    · change f ((extChartAt (𝓡 a) x).symm (extChartAt (𝓡 a) x m)) ∈ ψ.source
      rw [(extChartAt (𝓡 a) x).left_inv hmx', hm]
      exact ψ.map_target hw
    · change ψ (f ((extChartAt (𝓡 a) x).symm (extChartAt (𝓡 a) x m))) = w
      rw [(extChartAt (𝓡 a) x).left_inv hmx', hm, ψ.right_inv hw]
  -- each coordinate expression is locally Lipschitz, so its image has dimension at most `a`
  have hdim : ∀ x, dimH (g x '' S x) ≤ a := by
    intro x
    refine (dimH_image_le_of_locally_lipschitzOn ?_).trans ?_
    · intro z hz
      have hx' : (extChartAt (𝓡 a) x).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin a)) x).source := by
        rw [← extChartAt_source (𝓡 a)]
        exact (extChartAt (𝓡 a) x).map_target hz.1
      have hy' : f ((extChartAt (𝓡 a) x).symm z) ∈
          (chartAt (EuclideanSpace ℝ (Fin b)) y₀).source := by
        rw [← extChartAt_source (𝓡 b)]
        exact hz.2
      have h := ((contMDiffAt_iff_of_mem_source hx' hy').mp (hf _)).2
      rw [(extChartAt (𝓡 a) x).right_inv hz.1] at h
      rw [ModelWithCorners.range_eq_univ] at h
      have h' : ContDiffAt ℝ 1 (g x) z := contDiffWithinAt_univ.mp h
      obtain ⟨K, t, ht, hK⟩ := h'.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    · calc dimH (S x) ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin a))) := dimH_mono (subset_univ _)
        _ = a := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
  have h1 : dimH ψ.target ≤ a := by
    refine (dimH_mono hcov).trans ?_
    rw [dimH_bUnion hsc]
    exact iSup₂_le fun x _ => hdim x
  have h2 : dimH ψ.target = b := by
    rw [Real.dimH_of_mem_nhds (extChartAt_target_mem_nhds y₀), finrank_euclideanSpace_fin]
  rw [h2] at h1
  have h3 : b ≤ a := by exact_mod_cast h1
  omega


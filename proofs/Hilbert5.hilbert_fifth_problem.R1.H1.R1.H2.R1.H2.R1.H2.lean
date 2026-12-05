import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A surjective `C¹` homomorphism of Lie groups of the same dimension is locally injective

AI-assisted: written with Claude Code.

Step H2 of the reduction Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2.R1.

Mathematics: the global rank theorem for Lie group homomorphisms (J. M. Lee, Introduction to
Smooth Manifolds, 2nd ed., Theorem 7.5 and Theorem 4.14, numbers from memory), proved here
through Sard's theorem in equal dimension (A. Sard, Bull. Amer. Math. Soc. 48 (1942), 883-890;
Mathlib, `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`) and the inverse
function theorem (Mathlib, `ContDiffAt.toOpenPartialHomeomorph`).

Fix a chart `ψ` of the target group. Countably many chart domains cover the sigma-compact source.
If the coordinate expressions of `f` had singular derivative at every point, each of their images
would be Lebesgue null by Sard, so the nonempty open set `ψ.target`, which is covered by countably
many of these images because `f` is onto, would be null. Hence some coordinate expression has
invertible derivative at some point, and `f` is injective on a neighbourhood `V` of the
corresponding point `m₀` of the source group. Since `f` is a homomorphism, it is then injective on
the neighbourhood `m₀⁻¹ V` of the identity. (The same Sard-type covering argument, with Hausdorff
dimension, proves step H2 of the sibling reduction, PR 59366.)
-/

open Set Topology MeasureTheory
open scoped Manifold ContDiff

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro d L₁ L₂ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hsurj
  have : IsManifold (𝓡 d) 1 L₁ := IsManifold.of_le (n := ω) le_top
  have : IsManifold (𝓡 d) 1 L₂ := IsManifold.of_le (n := ω) le_top
  have : IsTopologicalGroup L₁ := topologicalGroup_of_lieGroup (𝓡 d) ω
  set ψ := extChartAt (𝓡 d) (1 : L₂) with hψ
  -- countably many chart domains cover the source group
  obtain ⟨s, hsc, hsU⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : L₁ => (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
    (fun x => chart_source_mem_nhds _ x)
  let S : L₁ → Set (EuclideanSpace ℝ (Fin d)) := fun x =>
    (extChartAt (𝓡 d) x).target ∩ (extChartAt (𝓡 d) x).symm ⁻¹' (f ⁻¹' ψ.source)
  let g : L₁ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x =>
    ψ ∘ f ∘ (extChartAt (𝓡 d) x).symm
  have hSopen : ∀ x, IsOpen (S x) := fun x =>
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      ((isOpen_extChartAt_source (1 : L₂)).preimage hf.continuous)
  -- the chart image of the target group is covered by the images of the coordinate expressions
  have hcov : ψ.target ⊆ ⋃ x ∈ s, g x '' S x := by
    intro w hw
    obtain ⟨m, hm⟩ := hsurj (ψ.symm w)
    have hmU : m ∈ ⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin d)) x).source := by
      rw [hsU]; trivial
    obtain ⟨x, hxs, hmx⟩ := mem_iUnion₂.mp hmU
    have hmx' : m ∈ (extChartAt (𝓡 d) x).source := by rwa [extChartAt_source]
    refine mem_iUnion₂.mpr ⟨x, hxs, extChartAt (𝓡 d) x m, ⟨?_, ?_⟩, ?_⟩
    · exact (extChartAt (𝓡 d) x).map_source hmx'
    · change f ((extChartAt (𝓡 d) x).symm (extChartAt (𝓡 d) x m)) ∈ ψ.source
      rw [(extChartAt (𝓡 d) x).left_inv hmx', hm]
      exact ψ.map_target hw
    · change ψ (f ((extChartAt (𝓡 d) x).symm (extChartAt (𝓡 d) x m))) = w
      rw [(extChartAt (𝓡 d) x).left_inv hmx', hm, ψ.right_inv hw]
  -- each coordinate expression is `C¹` on its domain
  have hC1 : ∀ x, ∀ z ∈ S x, ContDiffAt ℝ 1 (g x) z := by
    intro x z hz
    have hx' : (extChartAt (𝓡 d) x).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x).source := by
      rw [← extChartAt_source (𝓡 d)]
      exact (extChartAt (𝓡 d) x).map_target hz.1
    have hy' : f ((extChartAt (𝓡 d) x).symm z) ∈
        (chartAt (EuclideanSpace ℝ (Fin d)) (1 : L₂)).source := by
      rw [← extChartAt_source (𝓡 d)]
      exact hz.2
    have h := ((contMDiffAt_iff_of_mem_source hx' hy').mp (hf _)).2
    rw [(extChartAt (𝓡 d) x).right_inv hz.1, ModelWithCorners.range_eq_univ] at h
    exact contDiffWithinAt_univ.mp h
  -- Sard: some coordinate expression has invertible derivative somewhere
  have hreg : ∃ x ∈ s, ∃ z ∈ S x, (fderiv ℝ (g x) z).det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hnull : ∀ x ∈ s, volume (g x '' S x) = 0 := fun x hx =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun z hz => ((hC1 x z hz).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hcon x hx z hz)
    have h0 : volume ψ.target = 0 :=
      measure_mono_null hcov ((measure_biUnion_null_iff hsc).mpr hnull)
    have hpos : 0 < volume ψ.target :=
      (isOpen_extChartAt_target (1 : L₂)).measure_pos volume
        ⟨ψ (1 : L₂), ψ.map_source (mem_extChartAt_source (1 : L₂))⟩
    exact hpos.ne' h0
  obtain ⟨x, -, z, hz, hdet⟩ := hreg
  -- inverse function theorem at the regular point
  let A := (fderiv ℝ (g x) z).toContinuousLinearEquivOfDetNeZero hdet
  have hA : HasFDerivAt (g x) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) z :=
    ((hC1 x z hz).differentiableAt (by norm_num)).hasFDerivAt
  let Φ := (hC1 x z hz).toOpenPartialHomeomorph (g x) hA (by norm_num)
  have hzΦ : z ∈ Φ.source := (hC1 x z hz).mem_toOpenPartialHomeomorph_source hA (by norm_num)
  have hΦinj : InjOn (g x) Φ.source := Φ.injOn
  -- `f` is injective on a neighbourhood `V` of the point `m₀` above `z`
  set φ := extChartAt (𝓡 d) x with hφ
  let m₀ : L₁ := φ.symm z
  have hm₀ : m₀ ∈ φ.source := φ.map_target hz.1
  let V : Set L₁ := φ.source ∩ φ ⁻¹' (Φ.source ∩ S x)
  have hV : V ∈ 𝓝 m₀ := by
    refine Filter.inter_mem (extChartAt_source_mem_nhds' hm₀) ?_
    refine (continuousAt_extChartAt' hm₀).preimage_mem_nhds ?_
    rw [φ.right_inv hz.1]
    exact (Φ.open_source.inter (hSopen x)).mem_nhds ⟨hzΦ, hz⟩
  have hVinj : InjOn f V := by
    intro u hu v hv huv
    have hgu : g x (φ u) = g x (φ v) := by
      change ψ (f (φ.symm (φ u))) = ψ (f (φ.symm (φ v)))
      rw [φ.left_inv hu.1, φ.left_inv hv.1, huv]
    exact φ.injOn hu.1 hv.1 (hΦinj hu.2.1 hv.2.1 hgu)
  -- translate to the identity
  refine ⟨(fun u => m₀ * u) ⁻¹' V, ?_, ?_⟩
  · have hc : ContinuousAt (fun u : L₁ => m₀ * u) 1 := (continuous_const.mul continuous_id).continuousAt
    exact hc.preimage_mem_nhds (by rwa [mul_one])
  · intro u hu v hv huv
    have h := hVinj hu hv (by rw [map_mul, map_mul, huv])
    exact mul_left_cancel h

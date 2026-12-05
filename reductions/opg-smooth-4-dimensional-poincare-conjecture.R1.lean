import OMAStatements.S_opg_smooth_4_dimensional_poincare_conjecture

-- Reduction opg-smooth-4-dimensional-poincare-conjecture.R1 of the smooth 4-dimensional Poincare conjecture
-- Credit: @Mapika

/-!
Proved here (no extra assumptions):
1. Universe descent: a Hausdorff second-countable space `M : Type u` is `Small.{0}` (points are
   separated by the countable basis, giving an injection into `Set ℕ`), and the topology, the
   smooth `𝓡 4` atlas, the homotopy equivalence with `S^4` and diffeomorphisms transport along the
   homeomorphism `Shrink.{0} M ≃ₜ M`: the transported atlas is `h ≫ₕ c`, its chart changes are
   literally those of `M`, and `h` is a diffeomorphism because in charts it is the identity.
2. Homotopy connectedness: a space homotopy equivalent to the path-connected `S^4` is
   path-connected (each point is joined to its image under `g ∘ f` by the homotopy).

The remaining statement over `Type` is split into:
- `H1` (Freedman 1982): a connected smooth 4-manifold homotopy equivalent to `S^4` is compact and
  homeomorphic to `S^4`,
- `H2` (no exotic smooth `S^4`): a compact smooth 4-manifold homeomorphic to `S^4` is
  diffeomorphic to `S^4`.
-/

namespace OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1

open OMA.S_opg_smooth_4_dimensional_poincare_conjecture
open Metric
open scoped Manifold ContDiff ContinuousMap

private lemma small_of_t2_secondCountable (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] : Small.{0} M := by
  have : Countable ↥(TopologicalSpace.countableBasis M) :=
    (TopologicalSpace.countable_countableBasis M).to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ↥(TopologicalSpace.countableBasis M)
  refine small_of_injective
    (f := fun x : M => {n : ℕ | ∃ b : ↥(TopologicalSpace.countableBasis M),
      f b = n ∧ x ∈ (b : Set M)}) ?_
  intro x y hxy
  by_contra hne
  obtain ⟨U, V, hU, _, hxU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨b, hb, hxb, hbU⟩ :=
    (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open hxU hU
  have hmem : f ⟨b, hb⟩ ∈ {n : ℕ | ∃ b' : ↥(TopologicalSpace.countableBasis M),
      f b' = n ∧ x ∈ (b' : Set M)} := ⟨⟨b, hb⟩, rfl, hxb⟩
  obtain ⟨b', hfb, hyb'⟩ := (Set.ext_iff.mp hxy (f ⟨b, hb⟩)).mp hmem
  have hbb : b' = ⟨b, hb⟩ := hf hfb
  rw [hbb] at hyb'
  exact Set.disjoint_left.mp hUV (hbU hyb') hyV

private lemma sphere4_pathConnectedSpace :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show (1 : ℕ) < 5 by norm_num)

private lemma pathConnectedSpace_of_homotopyEquiv {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [PathConnectedSpace S] (e : X ≃ₕ S) : PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  have hj : ∀ x : X, Joined (e.invFun (e.toFun x)) x := fun x => ⟨H.evalAt x⟩
  refine ⟨?_, fun x y => ?_⟩
  · obtain ⟨s⟩ := PathConnectedSpace.nonempty (X := S)
    exact ⟨e.invFun s⟩
  · have hS : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
      ⟨(PathConnectedSpace.joined (e.toFun x) (e.toFun y)).somePath.map e.invFun.continuous⟩
    exact ((hj x).symm.trans hS).trans (hj y)

private lemma isManifold_of_atlas_eq {M X : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] (h : X ≃ₜ M)
    (hatlas : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 4)) X,
      ∃ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) M, e = h.toOpenPartialHomeomorph ≫ₕ c) :
    IsManifold (𝓡 4) ∞ X := by
  refine { compatible := ?_ }
  intro e e' he he'
  obtain ⟨c, hc, rfl⟩ := hatlas e he
  obtain ⟨c', hc', rfl⟩ := hatlas e' he'
  have heq : (h.toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ (h.toOpenPartialHomeomorph ≫ₕ c') =
      c.symm ≫ₕ c' := by
    apply OpenPartialHomeomorph.ext
    · intro z
      simp only [mfld_simps, Homeomorph.apply_symm_apply]
    · intro z
      simp only [mfld_simps, Homeomorph.apply_symm_apply]
    · ext z
      simp only [mfld_simps, Homeomorph.apply_symm_apply]
  rw [heq]
  exact StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 4)) hc hc'

private lemma extChart_comp_symm_contDiffWithinAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (y : M) :
    ContDiffWithinAt ℝ ∞ (extChartAt (𝓡 4) y ∘ (extChartAt (𝓡 4) y).symm)
      (Set.range (𝓡 4)) (extChartAt (𝓡 4) y y) := by
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡 4) y] with z hz
    exact (extChartAt (𝓡 4) y).right_inv hz
  · exact (extChartAt (𝓡 4) y).right_inv (mem_extChartAt_target (I := 𝓡 4) y)

private lemma diffeomorph_of_chartAt_eq {M X : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] (h : X ≃ₜ M)
    (hchart : ∀ x : X, chartAt (EuclideanSpace ℝ (Fin 4)) x =
      h.toOpenPartialHomeomorph ≫ₕ chartAt (EuclideanSpace ℝ (Fin 4)) (h x)) :
    Nonempty (Diffeomorph (𝓡 4) (𝓡 4) X M ∞) := by
  have hext : ∀ (x : X) (z : EuclideanSpace ℝ (Fin 4)),
      (extChartAt (𝓡 4) x).symm z = h.symm ((extChartAt (𝓡 4) (h x)).symm z) := by
    intro x z
    simp only [Function.comp_apply, hchart x, mfld_simps]
  have hextpt : ∀ x w : X, extChartAt (𝓡 4) x w = extChartAt (𝓡 4) (h x) (h w) := by
    intro x w
    simp only [Function.comp_apply, hchart x, mfld_simps]
  have hto : ContMDiff (𝓡 4) (𝓡 4) ∞ h := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨h.continuous.continuousAt, ?_⟩
    have hfun : (extChartAt (𝓡 4) (h x) ∘ h ∘ (extChartAt (𝓡 4) x).symm) =
        extChartAt (𝓡 4) (h x) ∘ (extChartAt (𝓡 4) (h x)).symm := by
      funext z
      simp only [Function.comp_apply, hext x z, Homeomorph.apply_symm_apply]
    rw [hfun, hextpt x x]
    exact extChart_comp_symm_contDiffWithinAt (h x)
  have hinv : ContMDiff (𝓡 4) (𝓡 4) ∞ h.symm := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    have hfun : (extChartAt (𝓡 4) (h.symm y) ∘ h.symm ∘ (extChartAt (𝓡 4) y).symm) =
        extChartAt (𝓡 4) y ∘ (extChartAt (𝓡 4) y).symm := by
      funext z
      simp only [Function.comp_apply, hextpt (h.symm y), Homeomorph.apply_symm_apply]
    rw [hfun]
    exact extChart_comp_symm_contDiffWithinAt y
  exact ⟨{ toEquiv := h.toEquiv, contMDiff_toFun := hto, contMDiff_invFun := hinv }⟩

/-- Freedman's topological 4-dimensional Poincare theorem (1982): a connected Hausdorff
second-countable smooth 4-manifold homotopy equivalent to `S^4` is compact and homeomorphic
to `S^4`. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [ConnectedSpace M],
    Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    CompactSpace M ∧ Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

/-- No exotic smooth structure on `S^4`: a compact connected Hausdorff second-countable smooth
4-manifold homeomorphic to `S^4` is diffeomorphic to `S^4`. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [ConnectedSpace M]
    [CompactSpace M],
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (Diffeomorph (𝓡 4) (𝓡 4) M (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∞)

theorem main : H1 → H2 → type_of% @OMA.S_opg_smooth_4_dimensional_poincare_conjecture.main := by
  intro h1 h2 M _ _ _ _ _ he
  obtain ⟨e⟩ := he
  have : Small.{0} M := small_of_t2_secondCountable M
  let tX : TopologicalSpace (Shrink.{0} M) :=
    TopologicalSpace.induced (equivShrink M).symm inferInstance
  let h : Shrink.{0} M ≃ₜ M :=
    (equivShrink M).symm.toHomeomorphOfIsInducing (Topology.IsInducing.induced _)
  have : T2Space (Shrink.{0} M) := h.isEmbedding.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := h.isEmbedding.isInducing.secondCountableTopology
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (Shrink.{0} M) :=
    { atlas := {f | ∃ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) M, f = h.toOpenPartialHomeomorph ≫ₕ c}
      chartAt := fun x => h.toOpenPartialHomeomorph ≫ₕ chartAt (EuclideanSpace ℝ (Fin 4)) (h x)
      mem_chart_source := fun x => by
        simp only [mfld_simps]
      chart_mem_atlas := fun x =>
        ⟨chartAt (EuclideanSpace ℝ (Fin 4)) (h x), chart_mem_atlas _ _, rfl⟩ }
  have : IsManifold (𝓡 4) ∞ (Shrink.{0} M) := isManifold_of_atlas_eq h (fun _ hf => hf)
  obtain ⟨d⟩ := diffeomorph_of_chartAt_eq h (fun _ => rfl)
  let eX : Shrink.{0} M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := h.toHomotopyEquiv.trans e
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    sphere4_pathConnectedSpace
  have : PathConnectedSpace (Shrink.{0} M) := pathConnectedSpace_of_homotopyEquiv eX
  obtain ⟨hc, hhomeo⟩ := h1 (Shrink.{0} M) ⟨eX⟩
  have : CompactSpace (Shrink.{0} M) := hc
  obtain ⟨dS⟩ := h2 (Shrink.{0} M) hhomeo
  exact ⟨d.symm.trans dS⟩

end OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1

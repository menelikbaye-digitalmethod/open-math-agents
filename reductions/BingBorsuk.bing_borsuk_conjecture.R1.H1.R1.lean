import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Local compactness and the low-dimensional Bing–Borsuk theorem

The usual low-dimensional manifold recognition result concerns locally compact
spaces. The parent does not assume local compactness. For a homogeneous metrizable
space a single compact neighborhood suffices to supply it everywhere. A manifold
chart can then be restricted to an open Euclidean ball to obtain the exact conclusion
asked for by the parent. The ANR hypothesis supplies classical local
contractibility via the closed convex embedding proved by the parent.

References: Bing and Borsuk, Ann. Math. 81 (1965), 100–111; Valov,
Serdica Math. J. 46 (2020), https://serdica.math.bas.bg/index.php/serdica/article/download/198/120/380.
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1

open Set Filter Topology TopologicalSpace
open scoped ENNReal

/-- The compact-neighborhood step omitted from the parent hypotheses. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 2) →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      ∃ K : Set Y, IsCompact K ∧ (interior K).Nonempty

/-- The locally compact version of the classical low-dimensional recognition theorem. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 2) →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [LocallyCompactSpace Y],
      LocallyContractibleSpace Y → HasLebesgueCoveringDimensionEq Y n →
      Nonempty (ChartedSpace (Fin n → ℝ) Y)

theorem locallyCompact_of_one_compact_neighborhood {Y : Type*}
    [TopologicalSpace Y] [RegularSpace Y] [HomogeneousSpace Y]
    {K : Set Y} (hK : IsCompact K) (hne : (interior K).Nonempty) :
    LocallyCompactSpace Y := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨fun y V hV => ?_⟩
  obtain ⟨f, hf⟩ := HomogeneousSpace.is_transitive x y
  have hc := hK.image f.continuous
  have hmem : f '' K ∈ 𝓝 y := by
    rw [← hf, ← f.map_nhds_eq]
    exact Filter.image_mem_map (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨C, hC, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem hV hmem)
  exact ⟨C, hC, hsub.trans inter_subset_left,
    hc.of_isClosed_subset hclosed (hsub.trans inter_subset_right)⟩

/-- A normal-space ANR has nullhomotopic inclusions of sufficiently small
neighborhoods into any prescribed neighborhood. -/
theorem locallyContractible_of_metrizable_anr (X : Type)
    [TopologicalSpace X] [MetrizableSpace X] [IsAbsoluteNeighborhoodRetract X] :
    LocallyContractibleSpace X := by
  intro x W hW
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨C, hC, e, he⟩ :=
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.exists_closedEmbedding_convex_lp x
  obtain ⟨U, r, hU, hrange, hcont, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract C e he
  have hex : e x ∈ U := hrange ⟨x, rfl⟩
  have hW' : W ∈ 𝓝 (r (e x)) := by rwa [hret]
  have hu : U ∩ r ⁻¹' W ∈ 𝓝 (e x) :=
    Filter.inter_mem (hU.mem_nhds hex) ((hcont.continuousAt (hU.mem_nhds hex)).preimage_mem_nhds hW')
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu
  let B : Set C := Metric.ball (e x) δ
  let S : Set (lp (fun _ : X => ℝ) ∞) := C ∩ Metric.ball (e x).1 δ
  let inc : S → C := fun y => ⟨y.1, y.2.1⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hincB (z : S) : inc z ∈ B := z.2.2
  let V : Set X := e ⁻¹' B
  have hV : V ∈ 𝓝 x := he.continuous.continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hVW : V ⊆ W := fun y hy => hret y ▸ (hball hy).2
  refine ⟨V, hVW, hV, ?_⟩
  have hconv : Convex ℝ S := hC.inter (convex_ball _ _)
  let : ContractibleSpace S := hconv.contractibleSpace
    ⟨(e x).1, (e x).2, Metric.mem_ball_self hδ⟩
  let v : C(V, S) :=
    ⟨fun y => ⟨(e y.1).1, (e y.1).2, y.2⟩,
      (continuous_subtype_val.comp (he.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hgc : Continuous (r ∘ inc) := continuousOn_univ.mp
    (hcont.comp hinc.continuousOn fun z _ => (hball (hincB z)).1)
  let g : C(S, W) :=
    ⟨fun z => ⟨r (inc z), (hball (hincB z)).2⟩, hgc.subtype_mk _⟩
  have hnull := ((id_nullhomotopic S).comp_right g).comp_left v
  have heq : (g.comp (ContinuousMap.id S)).comp v = ContinuousMap.inclusion hVW := by
    ext y
    exact hret y.1
  exact heq ▸ hnull

theorem open_copy_of_chartedSpace {Y : Type*} [TopologicalSpace Y] [Nonempty Y] (n : ℕ)
    [ChartedSpace (Fin n → ℝ) Y] :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ Nonempty (U ≃ₜ (Fin n → ℝ)) := by
  let x : Y := Classical.choice inferInstance
  let e := chartAt (Fin n → ℝ) x
  have hmem : e x ∈ e.target := e.map_source (mem_chart_source (Fin n → ℝ) x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) hmem
  let b := OpenPartialHomeomorph.univBall (e x) r
  have hb : b.target ⊆ e.symm.source := by
    change b.target ⊆ e.target
    simpa only [b, OpenPartialHomeomorph.univBall_target _ hr] using hball
  let f := b.trans e.symm
  have hsource : f.source = univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : z ∈ b.source := by simp [b]
    change z ∈ (b.trans e.symm).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hz, hb (b.map_source hz)⟩
  refine ⟨f.target, f.open_target, ⟨f 0, f.map_source (by simp [hsource])⟩, ?_⟩
  have hh : Nonempty (f.source ≃ₜ f.target) := ⟨f.toHomeomorphSourceTarget⟩
  rw [hsource] at hh
  exact ⟨hh.some.symm.trans (Homeomorph.Set.univ _)⟩

theorem compact_neighborhood_of_open_copy {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) (φ : U ≃ₜ (Fin n → ℝ)) :
    ∃ K : Set Y, IsCompact K ∧ (interior K).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  let y : U := ⟨x, hx⟩
  let : LocallyCompactSpace U := φ.isOpenEmbedding.locallyCompactSpace
  obtain ⟨C, hC, hn⟩ := exists_compact_mem_nhds y
  let f : U → Y := Subtype.val
  have hf : Topology.IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal
  refine ⟨f '' C, hC.image hf.continuous, ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩⟩
  change f '' C ∈ 𝓝 (f y)
  rw [← hf.map_nhds_eq]
  exact Filter.image_mem_map hn

theorem compactness_required : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.H1 → H1 := by
  intro h n hn Y _ _ _ _ _ hdim
  obtain ⟨U, hU, hne, ⟨φ⟩⟩ := h n hn Y hdim
  exact compact_neighborhood_of_open_copy n hU hne φ

theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.H1 := by
  intro hK hclassical n hn Y _ _ _ _ _ hdim
  obtain ⟨K, hc, hne⟩ := hK n hn Y hdim
  let : LocallyCompactSpace Y := locallyCompact_of_one_compact_neighborhood hc hne
  let : ChartedSpace (Fin n → ℝ) Y :=
    (hclassical n hn Y (locallyContractible_of_metrizable_anr Y) hdim).some
  exact open_copy_of_chartedSpace n


end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1

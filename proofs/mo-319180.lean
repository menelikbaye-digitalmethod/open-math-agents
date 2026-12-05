import OMAStatements.S_mo_319180
import Mathlib

open Set Filter Topology
open OMA.S_mo_319180

namespace OMA.P_mo_319180

variable {X Y : Type} [TopologicalSpace X] {f : X → Y}

private lemma fiber_t2 (hsep : IsSeparatedMap f) (y : Y) :
    T2Space (f ⁻¹' {y} : Set X) := by
  constructor
  intro a b hab
  have ha : f a = y := a.property
  have hb : f b = y := b.property
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ :=
    hsep a b (ha.trans hb.symm) (fun h => hab (Subtype.ext h))
  exact ⟨_, _, hU.preimage continuous_subtype_val, hV.preimage continuous_subtype_val,
    haU, hbV, hUV.preimage Subtype.val⟩

private lemma clopen_avoiding {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (x : K) {C : Set K} (hC : IsClosed C) (h : C ∩ connectedComponent x = ∅) :
    ∃ A : Set K, IsClopen A ∧ x ∈ A ∧ A ⊆ Cᶜ := by
  let clopens := {A : Set K // IsClopen A ∧ x ∈ A}
  have hEmpty : C ∩ ⋂ A : clopens, A.val = ∅ := by
    simpa only [clopens, ← connectedComponent_eq_iInter_isClopen] using h
  obtain ⟨s, hs⟩ := hC.isCompact.elim_finite_subfamily_closed
    (fun A : clopens => A.val) (fun A => A.property.1.isClosed) hEmpty
  refine ⟨⋂ A ∈ s, A.val, isClopen_biInter_finset (fun A _ => A.property.1),
    mem_iInter₂.2 (fun A _ => A.property.2), ?_⟩
  intro a ha hc
  have hm : a ∈ C ∩ ⋂ A ∈ s, A.val := ⟨hc, ha⟩
  simp only [hs, mem_empty_iff_false] at hm

variable [TopologicalSpace Y]

-- A proper restriction is closed above its target neighborhood because equal-fiber
-- limits can be separated in the original source.
private lemma mem_of_mem_closure_of_proper_restriction
    (hf : Continuous f) (hsep : IsSeparatedMap f) {U : Set X} {V : Set Y}
    (hUV : MapsTo f U V) (hp : IsProperMap (fun a : U => (⟨f a, hUV a.property⟩ : V)))
    {x : X} (hx : x ∈ closure U) (hxV : f x ∈ V) : x ∈ U := by
  have hcluster : MapClusterPt x (𝓟 (univ : Set U)) (Subtype.val : U → X) := by
    rw [MapClusterPt, map_principal, image_univ, Subtype.range_coe]
    exact mem_closure_iff_clusterPt.mp hx
  obtain ⟨u, _, hu⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  obtain ⟨a, hae, hau⟩ := hp.ultrafilter_le_nhds_of_tendsto (y := ⟨f x, hxV⟩)
    (tendsto_subtype_rng.mpr ((hf.tendsto x).comp hu))
  have he : f a = f x := congrArg Subtype.val hae
  by_contra hnot
  have hne : (a : X) ≠ x := fun h => hnot (h ▸ a.property)
  obtain ⟨P, Q, hP, hQ, haP, hxQ, hPQ⟩ := hsep a x he hne
  have hm : Tendsto (Subtype.val : U → X) u (𝓝 (a : X)) :=
    (continuous_subtype_val.tendsto a).mono_left hau
  exact (show (map (Subtype.val : U → X) (u : Filter U)).NeBot from inferInstance).not_disjoint
    (hm (hP.mem_nhds haP)) (hu (hQ.mem_nhds hxQ)) hPQ

-- Extend a clopen part of a compact fiber to a set that is clopen in each
-- nearby fiber and contains the chosen part in its ambient interior.
private lemma extend_clopen_fiber (hf : Continuous f) (hsep : IsSeparatedMap f)
    (hloc : LocallyUniversallyClosed f) (y : Y) (hKy : IsCompact (f ⁻¹' {y}))
    {W : Set X} (hW : IsOpen W)
    (hPart : IsClosed ((Subtype.val : (f ⁻¹' {y} : Set X) → X) ⁻¹' W)) :
    ∃ (M : Set X) (T : Set Y), M ⊆ W ∧ T ∈ 𝓝 y ∧
      W ∩ f ⁻¹' {y} ⊆ interior M ∧
      ∀ t ∈ T, IsClopen ((Subtype.val : (f ⁻¹' {t} : Set X) → X) ⁻¹' M) := by
  classical
  let K := (f ⁻¹' {y} : Set X)
  let A : Set K := Subtype.val ⁻¹' W
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKy
  have hAC : IsCompact A := hPart.isCompact
  have hlocal (a : A) :
      ∃ (U : Set X) (V : Set Y) (hUV : MapsTo f U V),
        (a.val : X) ∈ interior U ∧ U ⊆ W ∧ V ∈ 𝓝 y ∧
          IsProperMap (fun z : U => (⟨f z, hUV z.property⟩ : V)) := by
    obtain ⟨U, V, hUV, hU, hUW, hV, hp⟩ := hloc a.val W hW a.property
    have hay : f (a.val : X) = y := a.val.property
    exact ⟨U, V, hUV, mem_interior_iff_mem_nhds.mpr hU, hUW, hay ▸ hV, hp⟩
  choose U V hUV haU hUW hV hp using hlocal
  have hCover : (Subtype.val : K → X) '' A ⊆ ⋃ a : A, interior (U a) := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, haU ⟨a, ha⟩⟩
  obtain ⟨s, hs⟩ := (hAC.image continuous_subtype_val).elim_finite_subcover
    (fun a : A => interior (U a)) (fun _ => isOpen_interior) hCover
  let M : Set X := ⋃ a ∈ s, U a
  have hMW : M ⊆ W := iUnion₂_subset fun a _ => hUW a
  have hPartM : W ∩ f ⁻¹' {y} ⊆ interior M := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs ⟨⟨x, hx.2⟩, hx.1, rfl⟩)
    exact interior_mono (subset_iUnion₂ (s := fun a (_ : a ∈ s) => U a) a ha) hxa
  -- Remove the images of the pieces outside the union's interior.
  have htarget (a : A) :
      ∃ T : Set Y, T ∈ 𝓝 y ∧ T ⊆ V a ∧
        ∀ x ∈ U a, f x ∈ T → x ∈ interior M := by
    let g : U a → V a := fun x => ⟨f x, hUV a x.property⟩
    let B : Set (U a) := Subtype.val ⁻¹' (interior M)ᶜ
    have hB : IsClosed B := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
    obtain ⟨D, hD, hDg⟩ := isClosed_induced_iff.mp ((hp a).isClosedMap B hB)
    have hyD : y ∉ D := by
      intro hy
      have hmem : (⟨y, mem_of_mem_nhds (hV a)⟩ : V a) ∈ g '' B := by
        rw [← hDg]
        exact hy
      obtain ⟨x, hx, hxy⟩ := hmem
      exact hx (hPartM ⟨hUW a x.property, congrArg Subtype.val hxy⟩)
    refine ⟨V a ∩ Dᶜ, inter_mem (hV a) (hD.isOpen_compl.mem_nhds hyD),
      inter_subset_left, ?_⟩
    intro x hxU hxT
    by_contra hxM
    have hm : g ⟨x, hxU⟩ ∈ g '' B := ⟨⟨x, hxU⟩, hxM, rfl⟩
    rw [← hDg] at hm
    exact hxT.2 hm
  choose T hT hTV hTM using htarget
  refine ⟨M, ⋂ a ∈ s, T a, hMW, (biInter_finset_mem s).2 (fun a _ => hT a), hPartM, ?_⟩
  intro t ht
  have ht' := mem_iInter₂.mp ht
  have hclosed : ∀ x ∈ closure M, f x = t → x ∈ M := by
    intro x hx hxt
    rw [show closure M = ⋃ a ∈ s, closure (U a) from s.closure_biUnion U] at hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    have hxV : f x ∈ V a := hxt.symm ▸ hTV a (ht' a ha)
    exact mem_iUnion₂.mpr ⟨a, ha,
      mem_of_mem_closure_of_proper_restriction hf hsep (hUV a) (hp a) hxa hxV⟩
  have hopen : ∀ x ∈ M, f x = t → x ∈ interior M := by
    intro x hx hxt
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    exact hTM a x hxa (hxt.symm ▸ ht' a ha)
  let val : (f ⁻¹' {t} : Set X) → X := Subtype.val
  constructor
  · have he : val ⁻¹' closure M = val ⁻¹' M :=
      Subset.antisymm (fun x hx => hclosed x hx x.property) (preimage_mono subset_closure)
    rw [← he]
    exact isClosed_closure.preimage continuous_subtype_val
  · have he : val ⁻¹' interior M = val ⁻¹' M :=
      Subset.antisymm (preimage_mono interior_subset) (fun x hx => hopen x hx x.property)
    rw [← he]
    exact isOpen_interior.preimage continuous_subtype_val

private lemma mem_sat_iff {C : Set X} {x : X} :
    x ∈ Sat f C ↔ ∃ c ∈ C, c ∈ connectedComponentIn (f ⁻¹' {f x}) x := by
  constructor
  · rintro ⟨c, hc, hfx, hxc⟩
    rw [hfx] at hxc
    refine ⟨c, hc, ?_⟩
    rw [← connectedComponentIn_eq hxc]
    exact mem_connectedComponentIn hfx
  · rintro ⟨c, hc, hcx⟩
    have hfx : f c = f x := connectedComponentIn_subset (f ⁻¹' {f x}) x hcx
    refine ⟨c, hc, hfx, ?_⟩
    rw [hfx, ← connectedComponentIn_eq hcx]
    exact mem_connectedComponentIn rfl

theorem piClosed_of_compact_fibers (hf : Continuous f) (hsep : IsSeparatedMap f)
    (hloc : LocallyUniversallyClosed f) (hcompact : ∀ y : Y, IsCompact (f ⁻¹' {y})) :
    PiClosed f := by
  classical
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let K := (f ⁻¹' {f x} : Set X)
  let xK : K := ⟨x, rfl⟩
  let : T2Space K := fiber_t2 hsep (f x)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hcompact (f x))
  let CK : Set K := Subtype.val ⁻¹' C
  have hCK : IsClosed CK := hC.preimage continuous_subtype_val
  have hAvoid : CK ∩ connectedComponent xK = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have haC : (a : X) ∈ C := ha.1
    have haComp : (a : X) ∈ connectedComponentIn (f ⁻¹' {f x}) x := by
      rw [connectedComponentIn_eq_image (show x ∈ f ⁻¹' {f x} from rfl)]
      exact ⟨a, ha.2, rfl⟩
    exact hx (mem_sat_iff.mpr ⟨a, haC, haComp⟩)
  obtain ⟨A, hA, hxA, hAC⟩ := clopen_avoiding xK hCK hAvoid
  obtain ⟨W₀, hW₀, hW₀A⟩ := isOpen_induced_iff.mp hA.isOpen
  let W := W₀ ∩ Cᶜ
  have hW : IsOpen W := hW₀.inter hC.isOpen_compl
  have hWA : (Subtype.val : K → X) ⁻¹' W = A := by
    ext a
    change ((a : X) ∈ W₀ ∧ (a : X) ∉ C) ↔ a ∈ A
    have hm : (a : X) ∈ W₀ ↔ a ∈ A := by
      change a ∈ (Subtype.val : K → X) ⁻¹' W₀ ↔ _
      rw [hW₀A]
    exact ⟨fun h => hm.mp h.1, fun h => ⟨hm.mpr h, hAC h⟩⟩
  have hxW : x ∈ W := by
    change xK ∈ (Subtype.val : K → X) ⁻¹' W
    rwa [hWA]
  obtain ⟨M, T, hMW, hT, hxM, hclopen⟩ :=
    extend_clopen_fiber hf hsep hloc (f x) (hcompact (f x)) hW (hWA.symm ▸ hA.isClosed)
  refine mem_of_superset (inter_mem (isOpen_interior.mem_nhds (hxM ⟨hxW, rfl⟩))
    (hf.continuousAt.preimage_mem_nhds hT)) ?_
  rintro z ⟨hzM, hzT⟩ hz
  obtain ⟨a, haC, hza⟩ := mem_sat_iff.mp hz
  let zF : (f ⁻¹' {f z} : Set X) := ⟨z, rfl⟩
  have hzF : zF ∈ (Subtype.val : (f ⁻¹' {f z} : Set X) → X) ⁻¹' M := by
    change z ∈ M
    exact interior_subset hzM
  have hzaM : connectedComponentIn (f ⁻¹' {f z}) z ⊆ M := by
    rw [connectedComponentIn_eq_image (show z ∈ f ⁻¹' {f z} from rfl)]
    rintro _ ⟨b, hb, rfl⟩
    exact (hclopen (f z) hzT).connectedComponent_subset hzF hb
  exact (hMW (hzaM hza)).2 haC

-- The fiber of t*y = x*(x-1) over t is a graph when t is nonzero.
-- At t = 0 the equations x = 0 and x = 1 give two disjoint lines.
private def surface : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 * p.2.2 = p.2.1 * (p.2.1 - 1)}

private abbrev Surface := ↥surface

private def surfaceProjection (p : Surface) : ℝ := p.val.1

private def crossCoordinate (p : Surface) : ℝ := p.val.2.1

private lemma continuous_surfaceProjection : Continuous surfaceProjection :=
  continuous_fst.comp continuous_subtype_val

private lemma continuous_crossCoordinate : Continuous crossCoordinate :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

private lemma locallyUniversallyClosed_surfaceProjection :
    LocallyUniversallyClosed surfaceProjection := by
  have hclosed : IsClosed surface := by
    unfold surface
    exact isClosed_eq (by fun_prop) (by fun_prop)
  let : LocallyCompactSpace Surface := hclosed.locallyCompactSpace
  intro p W hW hpW
  obtain ⟨U, hUc, hpU, hUW⟩ := exists_compact_subset hW hpW
  have hUV : MapsTo surfaceProjection U (univ : Set ℝ) := mapsTo_univ _ _
  let : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  refine ⟨U, univ, hUV, mem_interior_iff_mem_nhds.mp hpU, hUW, univ_mem, ?_⟩
  exact (continuous_surfaceProjection.continuousOn.mapsToRestrict hUV).isProperMap

private def leftPoint (t : ℝ) : Surface :=
  ⟨(t, 0, 0), by simp [surface]⟩

private def rightPoint (t : ℝ) : Surface :=
  ⟨(t, 1, 0), by simp [surface]⟩

private def rightSlice : Set Surface := {p | crossCoordinate p = 1}

private lemma leftPoint_mem_sat {t : ℝ} (ht : t ≠ 0) :
    leftPoint t ∈ Sat surfaceProjection rightSlice := by
  let graph (x : ℝ) : Surface :=
    ⟨(t, x, x * (x - 1) / t), by
      change t * (x * (x - 1) / t) = x * (x - 1)
      rw [mul_comm, div_mul_cancel₀ _ ht]⟩
  have hGraph : Continuous graph := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : ℝ => (t, x, x * (x - 1) / t))
    fun_prop
  have hGraphZero : graph 0 = leftPoint t := by
    apply Subtype.ext
    change (t, 0, 0 * (0 - 1) / t) = (t, 0, 0)
    simp
  have hGraphOne : graph 1 = rightPoint t := by
    apply Subtype.ext
    change (t, 1, 1 * (1 - 1) / t) = (t, 1, 0)
    simp
  refine ⟨rightPoint t, rfl, rfl, ?_⟩
  apply (isPreconnected_range hGraph).subset_connectedComponentIn
  · exact ⟨1, hGraphOne⟩
  · rintro _ ⟨x, rfl⟩
    rfl
  · exact ⟨0, hGraphZero⟩

private lemma leftPoint_zero_not_mem_sat :
    leftPoint 0 ∉ Sat surfaceProjection rightSlice := by
  intro h
  obtain ⟨p, hp, hcomp⟩ := mem_sat_iff.mp h
  let K := (surfaceProjection ⁻¹' {surfaceProjection (leftPoint 0)} : Set Surface)
  let A : Set K := {q | crossCoordinate q.val = 0}
  have hA : IsClopen A := by
    have hcont : Continuous (fun q : K => crossCoordinate q.val) :=
      continuous_crossCoordinate.comp continuous_subtype_val
    constructor
    · exact isClosed_eq hcont continuous_const
    · have heq : A = {q : K | crossCoordinate q.val < 1} := by
        ext q
        have ht : surfaceProjection q.val = 0 := q.property
        have h : surfaceProjection q.val * q.val.val.2.2 =
            crossCoordinate q.val * (crossCoordinate q.val - 1) := q.val.property
        rw [ht, zero_mul] at h
        change crossCoordinate q.val = 0 ↔ crossCoordinate q.val < 1
        rcases mul_eq_zero.mp h.symm with hz | ho
        · simp [hz]
        · simp [sub_eq_zero.mp ho]
      rw [heq]
      exact isOpen_lt hcont continuous_const
  rw [connectedComponentIn_eq_image (show leftPoint 0 ∈ K from rfl)] at hcomp
  obtain ⟨q, hq, rfl⟩ := hcomp
  have hqA := hA.connectedComponent_subset (show (⟨leftPoint 0, rfl⟩ : K) ∈ A from rfl) hq
  have hq0 : crossCoordinate q.val = 0 := hqA
  have hq1 : crossCoordinate q.val = 1 := hp
  exact zero_ne_one (hq0.symm.trans hq1)

theorem no_piClosed_without_compact_fibers :
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → IsSeparatedMap f → LocallyUniversallyClosed f → PiClosed f) := by
  intro hall
  have hright : IsClosed rightSlice := isClosed_eq continuous_crossCoordinate continuous_const
  have hsat := hall Surface ℝ surfaceProjection continuous_surfaceProjection
    (T2Space.isSeparatedMap _) locallyUniversallyClosed_surfaceProjection rightSlice hright
  have hleft : Continuous leftPoint := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ)))
    fun_prop
  have hsubset : ({0}ᶜ : Set ℝ) ⊆ leftPoint ⁻¹' Sat surfaceProjection rightSlice :=
    fun _ ht => leftPoint_mem_sat ht
  have hclosure : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := dense_compl_singleton 0 0
  have hpre := hsat.preimage hleft
  exact leftPoint_zero_not_mem_sat (closure_minimal hsubset hpre hclosure)

end OMA.P_mo_319180

theorem OMA.solution : type_of% @OMA.S_mo_319180.main := by
  constructor
  · intro X Y _ _ f hf hsep hloc hcompact
    exact OMA.P_mo_319180.piClosed_of_compact_fibers hf hsep hloc hcompact
  · exact OMA.P_mo_319180.no_piClosed_without_compact_fibers

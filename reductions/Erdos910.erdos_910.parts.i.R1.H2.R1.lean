import OMAReductions.R_Erdos910_erdos_910_parts_i_R1
import Mathlib

-- Reduction Erdos910.erdos_910.parts.i.R1.H2.R1 of step Erdos910.erdos_910.parts.i.R1.H2
-- Credit: @Rainbows4Blood

/-!
Erdős 910(i). A compact connected metric space with at least two points contains a connected
noncompact subset. One consequence is that any connected set containing a nondegenerate continuum
has a nonhomeomorphic connected subset. Independently, a separable metric subspace of a
Euclidean space has at most continuum many homeomorphic copies in the ambient space.
We isolate the remaining punctiform spaces according to the presence of a widely connected
subspace (one in which every nondegenerate connected subset is dense).
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R1


section

open Set Metric Topology

/-- In a compact Hausdorff space, every open neighborhood of a component contains a
clopen neighborhood of that component. -/
theorem clopen_neighborhood {A : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    (a : A) {U : Set A} (hU : IsOpen U) (hc : connectedComponent a ⊆ U) :
    ∃ V : Set A, IsClopen V ∧ a ∈ V ∧ V ⊆ U := by
  let I := {V : Set A // IsClopen V ∧ a ∈ V}
  have he : Uᶜ ∩ (⋂ i : I, i.val) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => hx.1 (hc hx.2))
  obtain ⟨F,hF⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun i : I => i.val) (fun i => i.property.1.isClosed) he
  refine ⟨⋂ i ∈ F, i.val, isClopen_biInter_finset (fun i _ => i.property.1), ?_, ?_⟩
  · exact mem_iInter₂.mpr fun i _ => i.property.2
  · intro y hy
    by_contra h
    exact (eq_empty_iff_forall_notMem.mp hF y) ⟨h,hy⟩

/-- A component of a proper compact closed subset of a connected Hausdorff space
meets its boundary. -/
theorem component_hits_boundary {A : Type*} [TopologicalSpace A] [T2Space A]
    [PreconnectedSpace A] {K : Set A} (hk : IsCompact K) (hproper : K ≠ univ)
    {a : A} (ha : a ∈ K) :
    ∃ b ∈ connectedComponentIn K a, b ∈ frontier K := by
  classical
  let a' : K := ⟨a,ha⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  by_contra! h
  let U := (Subtype.val : K → A) ⁻¹' interior K
  have hsub : connectedComponent a' ⊆ U := by
    intro y hy
    have hc : (y : A) ∈ connectedComponentIn K a := by
      rw [connectedComponentIn_eq_image ha]
      exact ⟨y,hy,rfl⟩
    by_contra hnot
    exact h y hc ⟨subset_closure y.property, hnot⟩
  obtain ⟨V,hV,haV,hVU⟩ := clopen_neighborhood a'
    (isOpen_interior.preimage continuous_subtype_val) hsub
  let W := (Subtype.val : K → A) '' V
  have hclosed : IsClosed W := (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨O,hO,hpre⟩ := isOpen_induced_iff.mp hV.isOpen
  have hform : W = O ∩ interior K := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by rwa [← hpre] at hx, hVU hx⟩
    · rintro ⟨ho,hi⟩
      exact ⟨⟨y,interior_subset hi⟩, hpre ▸ ho, rfl⟩
  have hall : W = univ := IsClopen.eq_univ ⟨hclosed,hform ▸ hO.inter isOpen_interior⟩
    ⟨a,a',haV,rfl⟩
  exact hproper (univ_subset_iff.mp (hall ▸ (image_subset_iff.mpr (fun x _ => x.property) : W ⊆ K)))


/-- An open-ball component in a nondegenerate continuum cannot be compact
when a point of the space lies at the radius of the ball. -/
theorem exists_connected_noncompact (A : Type*) [MetricSpace A] [CompactSpace A]
    [PreconnectedSpace A] [Nontrivial A] :
    ∃ U : Set A, IsConnected U ∧ U.Nontrivial ∧ ¬ IsCompact U := by
  obtain ⟨x,y,hy⟩ := exists_pair_ne A
  let r := dist y x
  have hr : 0 < r := dist_pos.mpr hy.symm
  let U := connectedComponentIn (ball x r) x
  have hc : IsConnected U := isConnected_connectedComponentIn_iff.mpr (mem_ball_self hr)
  have hU : U ⊆ ball x r := connectedComponentIn_subset _ _
  have hn : ¬ IsCompact U := by
    intro hK
    obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn (f := fun a => dist a x) hc.nonempty
      (continuous_id.dist continuous_const).continuousOn
    have hzlt := mem_ball.mp (hU hz)
    obtain ⟨t,hzt,htr⟩ := exists_between hzlt
    have hKp : closedBall x t ≠ univ := by
      intro e
      have h : y ∈ closedBall x t := e ▸ mem_univ y
      exact (not_le_of_gt htr) (mem_closedBall.mp h)
    obtain ⟨b,hb,hfront⟩ := component_hits_boundary isClosed_closedBall.isCompact hKp
      (mem_closedBall_self (dist_nonneg.trans hzt.le))
    have hbd : dist b x = t := mem_sphere.mp (frontier_closedBall_subset_sphere hfront)
    have hbU : b ∈ U := connectedComponentIn_mono x (closedBall_subset_ball htr) hb
    exact (not_le_of_gt hzt) (hbd ▸ (hmax hbU))
  exact ⟨U,hc,by
    by_contra h
    exact hn (not_nontrivial_iff.mp h).finite.isCompact,hn⟩

end

section

open Set TopologicalSpace
open scoped Cardinal

/-- A continuous map into Euclidean space is determined on a countable dense sequence. -/
theorem count_maps {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) [Nonempty X] :
    Cardinal.mk C(X, EuclideanSpace ℝ (Fin n)) ≤ 𝔠 := by
  let s := denseSeq X
  let E (f : C(X, EuclideanSpace ℝ (Fin n))) (v : ℕ × Fin n) := f (s v.1) v.2
  have hi : Function.Injective E := by
    intro f g he
    apply DFunLike.ext'
    apply (denseRange_denseSeq X).equalizer f.continuous g.continuous
    funext k
    ext j
    exact congrFun he (k,j)
  calc
    _ ≤ Cardinal.mk ((ℕ × Fin n) → ℝ) := Cardinal.mk_le_of_injective hi
    _ = 𝔠 ^ Cardinal.mk (ℕ × Fin n) := by simp [Cardinal.mk_real]
    _ ≤ 𝔠 ^ Cardinal.aleph0 := Cardinal.power_le_power_left Cardinal.continuum_ne_zero
      Cardinal.mk_le_aleph0
    _ = _ := Cardinal.continuum_power_aleph0

/-- At most continuum many connected subsets can be distinct homeomorphic copies of X. -/
theorem distinct_type_of_many {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (hx : X.Nonempty)
    (h : 𝔠 < Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_contra! hh
  let I := {Y : Set (EuclideanSpace ℝ (Fin n)) | Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}
  let e (i : I) : X ≃ₜ i.val := (hh i.val i.property.1 i.property.2.1 i.property.2.2).some.symm
  let f (i : I) : C(X, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => (e i x).val, continuous_subtype_val.comp (e i).continuous⟩
  have hr (i : I) : range (f i) = i.val := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => hx ▸ (e i x).property, fun hy =>
      ⟨(e i).symm ⟨y,hy⟩, congrArg Subtype.val ((e i).apply_symm_apply ⟨y,hy⟩)⟩⟩
  have hi : Function.Injective f := by
    intro i j hij
    exact Subtype.ext ((hr i).symm.trans ((hij ▸ hr j) : range (f i) = j.val))
  have : Nonempty X := hx.to_subtype
  exact h.not_ge ((Cardinal.mk_le_of_injective hi).trans (count_maps X))

end

open Set
open scoped Cardinal

/-- Each Euclidean set containing a nondegenerate continuum has a witness.
Compactness distinguishes the witness from the ambient set in both cases. -/
theorem witness_of_subcontinuum {A : Type*} [MetricSpace A] {X : Set A}
    (hc : IsConnected X) (hn : X.Nontrivial) {K : Set A} (hKX : K ⊆ X)
    (hK : IsCompact K) (hcK : IsConnected K) (hnK : K.Nontrivial) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  by_cases hX : IsCompact X
  · have : ConnectedSpace X := isConnected_iff_connectedSpace.mp hc
    have : Nontrivial X := hn.coe_sort
    have : CompactSpace X := isCompact_iff_compactSpace.mp hX
    obtain ⟨U,hcU,hnU,hU⟩ := exists_connected_noncompact X
    let Y := (Subtype.val : X → A) '' U
    refine ⟨Y, ?_, hcU.image _ continuous_subtype_val.continuousOn,
      hnU.image Subtype.val_injective, ?_⟩
    · rintro _ ⟨y,_,rfl⟩
      exact y.property
    · rintro ⟨e⟩
      exact hU (Subtype.isCompact_iff.mpr
        (isCompact_iff_compactSpace.mpr e.symm.compactSpace : IsCompact Y))
  · refine ⟨K,hKX,hcK,hnK,?_⟩
    rintro ⟨e⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact hX (isCompact_iff_compactSpace.mpr e.compactSpace)

/-- Either a given subspace is a witness, or any witness inside it also works in X. -/
theorem witness_lifts {A : Type*} [TopologicalSpace A] {X T : Set A} (ht : T ⊆ X)
    (hc : IsConnected T) (hn : T.Nontrivial)
    (h : ∃ Y ⊆ T, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ T)) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  by_cases eqv : Nonempty (T ≃ₜ X)
  · obtain ⟨e⟩ := eqv
    obtain ⟨Y,hy,hcy,hny,hne⟩ := h
    exact ⟨Y,hy.trans ht,hcy,hny,fun ⟨f⟩ => hne ⟨f.trans e.symm⟩⟩
  · exact ⟨T,ht,hc,hn,eqv⟩

/-- Widely connected punctiform spaces with at most continuum many nontrivial connected subsets. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (¬ ∃ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X ∧ IsCompact K ∧ IsConnected K ∧ K.Nontrivial) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (∀ Y : Set (EuclideanSpace ℝ (Fin n)), Y ⊆ X → IsConnected Y → Y.Nontrivial → X ⊆ closure Y) →
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X)

/-- Punctiform spaces with few connected subsets and no nondegenerate widely connected subspace. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (¬ ∃ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X ∧ IsCompact K ∧ IsConnected K ∧ K.Nontrivial) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (¬ ∃ T : Set (EuclideanSpace ℝ (Fin n)), T ⊆ X ∧ IsConnected T ∧ T.Nontrivial ∧
      (∀ Y : Set (EuclideanSpace ℝ (Fin n)), Y ⊆ T → IsConnected Y → Y.Nontrivial → T ⊆ closure Y)) →
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R1.H2 := by
  intro h1 h2 n X hc hn _
  by_cases hk : ∃ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X ∧ IsCompact K ∧ IsConnected K ∧ K.Nontrivial
  · obtain ⟨K,hKX,hK,hcK,hnK⟩ := hk
    exact witness_of_subcontinuum hc hn hKX hK hcK hnK
  by_cases hs : Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠
  · by_cases hw : ∃ T : Set (EuclideanSpace ℝ (Fin n)), T ⊆ X ∧ IsConnected T ∧ T.Nontrivial ∧
      (∀ Y : Set (EuclideanSpace ℝ (Fin n)), Y ⊆ T → IsConnected Y → Y.Nontrivial → T ⊆ closure Y)
    · obtain ⟨T,ht,hcT,hnT,hwT⟩ := hw
      apply witness_lifts ht hcT hnT
      by_cases hsT : Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
          Y ⊆ T ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠
      · apply h1 n T hcT hnT ?_ hsT hwT
        rintro ⟨K,hKT,hK,hcK,hnK⟩
        exact hk ⟨K,hKT.trans ht,hK,hcK,hnK⟩
      · exact distinct_type_of_many T hnT.nonempty (lt_of_not_ge hsT)
    · exact h2 n X hc hn hk hs hw
  · exact distinct_type_of_many X hn.nonempty (lt_of_not_ge hs)

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R1

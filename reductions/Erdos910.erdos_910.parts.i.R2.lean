import FormalConjectures.ErdosProblems.«910»
import Mathlib.Topology.Separation.Profinite

/-!
A compact connected subset with at least two points contains a noncompact
connected subset with at least two points. Thus the two cannot both be
homeomorphic to the ambient set. The remaining sets are punctiform. In H1,
deleting a single point leaves a totally disconnected set. In H2, even a
nondegenerate connected subset admitting such a point is absent.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R2

open Set Topology Filter

def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton) →
    (∃ p ∈ X, IsTotallyDisconnected (X \ {p})) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ∀ p ∈ Z, ¬ IsTotallyDisconnected (Z \ {p})) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- In a compact Hausdorff space a component inside an open set can be
enclosed by a clopen subset of that open set. -/
lemma clopen_around_component {A : Type*} [TopologicalSpace A] [T2Space A]
    [CompactSpace A] (a : A) {V : Set A} (hV : IsOpen V) (h : connectedComponent a ⊆ V) :
    ∃ W : Set A, IsClopen W ∧ a ∈ W ∧ W ⊆ V := by
  let I := {W : Set A // IsClopen W ∧ a ∈ W}
  letI : Nonempty I := ⟨⟨univ, isClopen_univ, mem_univ a⟩⟩
  have hd : Directed (· ⊇ ·) (fun i : I => i.val) := by
    intro i j
    exact ⟨⟨i.val ∩ j.val, i.2.1.inter j.2.1, i.2.2, j.2.2⟩,
      inter_subset_left, inter_subset_right⟩
  have hn (y : A) (hy : y ∈ ⋂ i : I, i.val) : V ∈ 𝓝 y := by
    apply hV.mem_nhds
    apply h
    rw [connectedComponent_eq_iInter_isClopen]
    exact hy
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace hd (fun i => i.2.1.isClosed) hn
  exact ⟨i.val, i.2.1, i.2.2, hi⟩

/-- A component of a proper open subset of a connected locally compact
Hausdorff space cannot be compact. -/
lemma component_not_compact {A : Type*} [TopologicalSpace A] [T2Space A]
    [LocallyCompactSpace A] [PreconnectedSpace A] {U : Set A}
    (hU : IsOpen U) (hu : U ≠ univ) {a : A} (ha : a ∈ U) :
    ¬ IsCompact (connectedComponentIn U a) := by
  intro hc
  obtain ⟨K, hk, hck, hku⟩ :=
    exists_compact_between hc hU (connectedComponentIn_subset U a)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have haK : a ∈ K := interior_subset (hck (mem_connectedComponentIn ha))
  let b : K := ⟨a, haK⟩
  have hcomp : connectedComponent b ⊆ (Subtype.val : K → A) ⁻¹' interior K := by
    intro y hy
    apply hck
    apply connectedComponentIn_mono a hku
    rw [connectedComponentIn_eq_image haK]
    exact ⟨y, hy, rfl⟩
  obtain ⟨W, hw, hbw, hwi⟩ := clopen_around_component b
    (isOpen_interior.preimage continuous_subtype_val) hcomp
  let S := (Subtype.val : K → A) '' W
  have hsclosed : IsClosed S := (hw.isClosed.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp hw.isOpen
  have hs : S = O ∩ interior K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyo : y ∈ (Subtype.val : K → A) ⁻¹' O := by
        rw [he]
        exact hy
      exact ⟨hyo, hwi hy⟩
    · rintro ⟨hxo, hxi⟩
      refine ⟨⟨x, interior_subset hxi⟩, ?_, rfl⟩
      rw [← he]
      exact hxo
  have hsopen : IsOpen S := by
    rw [hs]
    exact ho.inter isOpen_interior
  have hall : S = univ := IsClopen.eq_univ ⟨hsclosed, hsopen⟩ ⟨a, b, hbw, rfl⟩
  apply hu
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ S := hall.symm ▸ mem_univ x
  rw [hs] at hx
  exact hku (interior_subset hx.2)

lemma compactness_transfer {A : Type*} [TopologicalSpace A] {S T : Set A}
    (e : S ≃ₜ T) : IsCompact S ↔ IsCompact T := by
  rw [isCompact_iff_isCompact_univ (s := S), isCompact_iff_isCompact_univ (s := T)]
  simpa only [preimage_univ] using (e.isCompact_preimage (s := Set.univ))

lemma continuum_case {A : Type*} [TopologicalSpace A] [T2Space A] {X C : Set A}
    (hCX : C ⊆ X) (hc : IsCompact C) (hcon : IsConnected C) (hnt : C.Nontrivial) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_cases hx : IsCompact X
  · letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
    letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp hcon
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    let p : C := ⟨b, hb⟩
    let q : C := ⟨a, ha⟩
    let U : Set C := {p}ᶜ
    have hq : q ∈ U := fun e => hab (congrArg Subtype.val (show q = p from e))
    have hu : U ≠ univ := by
      intro e
      have hp : p ∈ U := e.symm ▸ mem_univ p
      exact hp rfl
    let D := connectedComponentIn U q
    have hd : IsConnected D := isConnected_connectedComponentIn_iff.mpr hq
    have hn : ¬ IsCompact D := component_not_compact isClosed_singleton.isOpen_compl hu hq
    let f : C → A := Subtype.val
    refine ⟨f '' D, ?_, hd.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
    · rintro _ ⟨y, _, rfl⟩
      exact hCX y.2
    · have hD : D.Nontrivial := by
        by_contra h
        exact hn (Set.not_nontrivial_iff.mp h).isCompact
      obtain ⟨u, hu', v, hv', huv⟩ := hD
      exact ⟨f u, ⟨u, hu', rfl⟩, f v, ⟨v, hv', rfl⟩, fun e => huv (Subtype.ext e)⟩
    · rintro ⟨e⟩
      exact hn (Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ((compactness_transfer e).mpr hx))
  · exact ⟨C, hCX, hcon, hnt, fun ⟨e⟩ => hx ((compactness_transfer e).mp hc)⟩

theorem main : H1 → H2 → type_of% @Erdos910.erdos_910.parts.i := by
  classical
  intro h1 h2 n X hX hnt
  by_cases hp : ∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton
  · by_cases hd : ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧
        ∃ p ∈ Z, IsTotallyDisconnected (Z \ {p})
    · obtain ⟨Z, hz, hzc, hzn, hdisp⟩ := hd
      obtain ⟨Y, hy, hyc, hyn, hne⟩ :=
        h1 n Z hzc hzn (fun C hC => hp C (hC.trans hz)) hdisp
      by_cases he : Nonempty (Z ≃ₜ X)
      · obtain ⟨e⟩ := he
        exact ⟨Y, hy.trans hz, hyc, hyn, fun ⟨f⟩ => hne ⟨f.trans e.symm⟩⟩
      · exact ⟨Z, hz, hzc, hzn, he⟩
    · apply h2 n X hX hnt hp
      intro Z hz hc hn p hpm htd
      exact hd ⟨Z, hz, hc, hn, p, hpm, htd⟩
  · push_neg at hp
    obtain ⟨C, hCX, hc, hcon, hns⟩ := hp
    apply continuum_case hCX hc hcon
    first | exact hns | exact Set.not_subsingleton_iff.mp hns

end OMA.R_Erdos910_erdos_910_parts_i_R2

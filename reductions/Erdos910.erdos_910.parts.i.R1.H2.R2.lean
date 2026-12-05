import OMAReductions.R_Erdos910_erdos_910_parts_i_R1

/-! If there are more than continuum many connected nontrivial subsets, counting
continuous maps gives a witness, as used in the earlier reduction in PR #146147.
For the remaining spaces, the presence of two disjoint connected nontrivial subsets
forces countably many disjoint copies of the whole space in any counterexample.
No copy can be contained in the closure of a different copy: arbitrary subsets of
that copy could then be added to the other one while preserving connectedness. -/

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2

open Set Cardinal
open scoped Cardinal

variable {α : Type*} [TopologicalSpace α]

/-- Restriction to a countable dense set bounds the number of continuous maps. -/
theorem count_continuous_maps {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace.SeparableSpace A] [T2Space B] (hB : #B ≤ 𝔠) :
    #(C(A, B)) ≤ 𝔠 := by
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense A
  let restrict (f : C(A, B)) : D → B := fun x => f x.val
  have hinj : Function.Injective restrict := by
    intro f g h
    apply DFunLike.coe_injective
    exact hdense.denseRange_val.equalizer f.continuous g.continuous h
  calc
    #(C(A, B)) ≤ #(D → B) := Cardinal.mk_le_of_injective hinj
    _ = #B ^ #D := by simp
    _ ≤ 𝔠 ^ #D := Cardinal.power_le_power_right hB
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero hcount.le_aleph0
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- Every copy has a different range for any choice of its parametrization. -/
theorem nonhomeomorphic_of_many_subsets {E : Type} [TopologicalSpace E] [T2Space E]
    (X : Set E) [TopologicalSpace.SeparableSpace X] (hE : #E ≤ 𝔠)
    (hmany : 𝔠 < #{Y : Set E // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  classical
  by_contra! hall
  let S := {Y : Set E // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}
  let parametrization (Y : S) : X ≃ₜ Y.1 := (hall Y.1 Y.2.1 Y.2.2.1 Y.2.2.2).some.symm
  let realize (Y : S) : C(X, E) :=
    ⟨fun x => (parametrization Y x).val, continuous_subtype_val.comp (parametrization Y).continuous⟩
  have hrange (Y : S) : Set.range (realize Y) = Y.1 := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (parametrization Y x).property,
      fun hy => ⟨(parametrization Y).symm ⟨y, hy⟩, congrArg Subtype.val ((parametrization Y).apply_symm_apply _)⟩⟩
  have hinj : Function.Injective realize := by
    intro Y Z h
    apply Subtype.ext
    rw [← hrange Y, ← hrange Z, h]
  exact hmany.not_ge ((Cardinal.mk_le_of_injective hinj).trans (count_continuous_maps hE))

theorem euclidean_card_le_continuum (n : ℕ) : #(EuclideanSpace ℝ (Fin n)) ≤ 𝔠 := by
  calc
    #(EuclideanSpace ℝ (Fin n)) = #(Fin n → ℝ) :=
      Cardinal.mk_congr (WithLp.equiv 2 (Fin n → ℝ))
    _ = 𝔠 ^ #(Fin n) := by simp [Cardinal.mk_real]
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- Every subset of the available boundary points gives a different connected
superset of the core. -/
theorem connected_intermediate_cardinality {α : Type} [TopologicalSpace α]
    {X Y : Set α} (hYX : Y ⊆ X) (hconn : IsConnected Y)
    (hsize : Y.Nontrivial) (hboundary : 𝔠 ≤ Cardinal.mk ↥((closure Y ∩ X) \ Y)) :
    2 ^ 𝔠 ≤ Cardinal.mk {Z : Set α // Z ⊆ X ∧ IsConnected Z ∧ Z.Nontrivial} := by
  let A := (closure Y ∩ X) \ Y
  let extend (S : Set A) : {Z : Set α // Z ⊆ X ∧ IsConnected Z ∧ Z.Nontrivial} :=
    ⟨Y ∪ Subtype.val '' S, by
      apply Set.union_subset hYX
      rintro _ ⟨a, _, rfl⟩
      exact a.property.1.2, by
      apply hconn.subset_closure Set.subset_union_left
      apply Set.union_subset subset_closure
      rintro _ ⟨a, _, rfl⟩
      exact a.property.1.1, hsize.mono Set.subset_union_left⟩
  have recover (S : Set A) (a : A) : a.val ∈ (extend S).val ↔ a ∈ S := by
    change a.val ∈ Y ∪ Subtype.val '' S ↔ a ∈ S
    constructor
    · rintro (ha | ⟨b, hb, he⟩)
      · exact (a.property.2 ha).elim
      · exact Subtype.val_injective he ▸ hb
    · intro ha
      exact Or.inr ⟨a, ha, rfl⟩
  have hinj : Function.Injective extend := by
    intro S T h
    have heq : (extend S).val = (extend T).val := congrArg Subtype.val h
    ext a
    rw [← recover S a, ← recover T a, heq]
  calc
    2 ^ 𝔠 ≤ 2 ^ Cardinal.mk A := Cardinal.power_le_power_left two_ne_zero hboundary
    _ = Cardinal.mk (Set A) := Cardinal.mk_set.symm
    _ ≤ _ := Cardinal.mk_le_of_injective hinj

/-- Distances to one endpoint cover a nontrivial real interval. -/
theorem continuum_le_mk_connected {α : Type} [MetricSpace α] {B : Set α}
    (hc : IsConnected B) (hn : B.Nontrivial) : 𝔠 ≤ Cardinal.mk B := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  have hdist : Continuous (dist a) := continuous_const.dist continuous_id
  have hinter : Set.Icc 0 (dist a b) ⊆ (dist a) '' B := by
    simpa only [dist_self] using hc.isPreconnected.intermediate_value ha hb
      hdist.continuousOn
  calc
    𝔠 = Cardinal.mk (Set.Icc 0 (dist a b)) := (Cardinal.mk_Icc_real (dist_pos.mpr hab)).symm
    _ ≤ Cardinal.mk ↥((dist a) '' B) := Cardinal.mk_le_mk_of_subset hinter
    _ ≤ _ := Cardinal.mk_image_le

/-- Two disjoint connected sets, one accumulating on all of the other,
give more than continuum many connected subsets of their common ambient set. -/
theorem many_connected_of_disjoint_closure {α : Type} [MetricSpace α]
    {X Y B : Set α} (hYX : Y ⊆ X) (hBX : B ⊆ X) (hconn : IsConnected Y)
    (hsize : Y.Nontrivial) (hBc : IsConnected B) (hBn : B.Nontrivial)
    (hclosure : B ⊆ closure Y) (hdisj : Disjoint B Y) :
    2 ^ 𝔠 ≤ Cardinal.mk {Z : Set α // Z ⊆ X ∧ IsConnected Z ∧ Z.Nontrivial} := by
  apply connected_intermediate_cardinality hYX hconn hsize
  apply (continuum_le_mk_connected hBc hBn).trans
  apply Cardinal.mk_le_mk_of_subset
  intro b hb
  exact ⟨⟨hclosure hb, hBX hb⟩, Set.disjoint_left.mp hdisj hb⟩

/-- Two disjoint copies generate a countable disjoint family by nesting one copy
and taking its sibling at every depth. -/
theorem pairwise_disjoint_iterates {T : Type*} (f g : T → T) (hf : Function.Injective f)
    (hfg : Disjoint (range f) (range g)) :
    Pairwise (fun i j : ℕ => Disjoint (range (f^[i] ∘ g)) (range (f^[j] ∘ g))) := by
  have ordered (i j : ℕ) (hij : i < j) :
      Disjoint (range (f^[i] ∘ g)) (range (f^[j] ∘ g)) := by
    apply disjoint_range_iff.mpr
    intro a b h
    change f^[i] (g a) = f^[j] (g b) at h
    let k := j - i - 1
    have hsub : j = i + k.succ := by dsimp [k]; omega
    rw [hsub, Function.iterate_add_apply, Function.iterate_succ_apply'] at h
    have heq := hf.iterate i h
    exact disjoint_range_iff.mp hfg (f^[k] (g b)) a heq.symm
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

/-- In a counterexample, two disjoint nontrivial connected subsets force countably many
pairwise disjoint copies of the entire space, each connected and nontrivial. -/
theorem witness_or_countably_many_copies {X A B : Set α} (hcX : IsConnected X) (hnX : X.Nontrivial)
    (hAX : A ⊆ X) (hcA : IsConnected A) (hnA : A.Nontrivial)
    (hBX : B ⊆ X) (hcB : IsConnected B) (hnB : B.Nontrivial) (hab : Disjoint A B) :
    (∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)) ∨
    ∃ F : ℕ → Set α, (∀ i, F i ⊆ X ∧ IsConnected (F i) ∧ (F i).Nontrivial ∧
      Nonempty (F i ≃ₜ X)) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) := by
  classical
  by_cases h : ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)
  · exact Or.inl h
  right
  have homeo {Y : Set α} (hs : Y ⊆ X) (hc : IsConnected Y) (hn : Y.Nontrivial) :
      Nonempty (Y ≃ₜ X) := by
    by_contra hno
    exact h ⟨Y, hs, hc, hn, hno⟩
  obtain ⟨eA⟩ := homeo hAX hcA hnA
  obtain ⟨eB⟩ := homeo hBX hcB hnB
  let f : X → X := Set.inclusion hAX ∘ eA.symm
  let g : X → X := Set.inclusion hBX ∘ eB.symm
  have hf : Topology.IsEmbedding f := (Topology.IsEmbedding.inclusion hAX).comp eA.symm.isEmbedding
  have hg : Topology.IsEmbedding g := (Topology.IsEmbedding.inclusion hBX).comp eB.symm.isEmbedding
  have hfg : Disjoint (range f) (range g) := by
    refine disjoint_range_iff.mpr fun a b heq => ?_
    have hp : ((eA.symm a : A) : α) = ((eB.symm b : B) : α) := congrArg Subtype.val heq
    exact disjoint_left.mp hab (eA.symm a).property (hp ▸ (eB.symm b).property)
  let q (i : ℕ) : X → α := Subtype.val ∘ (f^[i] ∘ g)
  have hfIter (i : ℕ) : Topology.IsEmbedding (f^[i]) := by
    induction i with
    | zero => exact Topology.IsEmbedding.id
    | succ i hi => exact hi.comp hf
  have hq (i : ℕ) : Topology.IsEmbedding (q i) :=
    Topology.IsEmbedding.subtypeVal.comp ((hfIter i).comp hg)
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp hcX
  let : Nontrivial X := hnX.coe_sort
  refine ⟨fun i => range (q i), fun i => ⟨?_, isConnected_range (hq i).continuous, ?_,
    ⟨(hq i).toHomeomorph.symm⟩⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (f^[i] (g x)).property
  · obtain ⟨a, b, hne⟩ := exists_pair_ne X
    exact ⟨q i a, mem_range_self _, q i b, mem_range_self _, (hq i).injective.ne hne⟩
  · intro i j hij
    exact disjoint_range_iff.mpr fun a b eq =>
      disjoint_range_iff.mp (pairwise_disjoint_iterates f g hf.injective hfg hij) a b (Subtype.ext eq)

/-- Segment-free spaces where every two connected nontrivial subsets intersect. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    ¬ (∃ a b : EuclideanSpace ℝ (Fin n), a ≠ b ∧ segment ℝ a b ⊆ X) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    ¬ (∃ A ⊆ X, IsConnected A ∧ A.Nontrivial ∧
      ∃ B ⊆ X, IsConnected B ∧ B.Nontrivial ∧ Disjoint A B) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- Segment-free spaces admitting countably many disjoint copies, with no copy
contained in the closure of another. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    ¬ (∃ a b : EuclideanSpace ℝ (Fin n), a ≠ b ∧ segment ℝ a b ⊆ X) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), (∀ i, F i ⊆ X ∧ IsConnected (F i) ∧
      (F i).Nontrivial ∧ Nonempty (F i ≃ₜ X)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j) ∧ ¬ F i ⊆ closure (F j))) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R1.H2 := by
  intro h1 h2 n X hc hn hseg
  by_cases small : Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) //
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠
  · by_cases split : ∃ A ⊆ X, IsConnected A ∧ A.Nontrivial ∧
        ∃ B ⊆ X, IsConnected B ∧ B.Nontrivial ∧ Disjoint A B
    · obtain ⟨A, hAX, hAc, hAn, B, hBX, hBc, hBn, hd⟩ := split
      rcases witness_or_countably_many_copies hc hn hAX hAc hAn hBX hBc hBn hd with
        solved | ⟨F, hF, hdis⟩
      · exact solved
      · apply h2 n X hc hn hseg small
        refine ⟨F, hF, fun i j hij => ⟨hdis hij, ?_⟩⟩
        intro hcl
        have lower := many_connected_of_disjoint_closure (hF j).1 (hF i).1
          (hF j).2.1 (hF j).2.2.1 (hF i).2.1 (hF i).2.2.1 hcl (hdis hij)
        exact (Cardinal.cantor 𝔠).not_ge (lower.trans small)
    · exact h1 n X hc hn hseg small split
  · exact nonhomeomorphic_of_many_subsets X (euclidean_card_le_continuum n) (lt_of_not_ge small)

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2

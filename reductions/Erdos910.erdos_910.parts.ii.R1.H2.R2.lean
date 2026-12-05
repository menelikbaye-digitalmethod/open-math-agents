import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1

/-! A Borel Euclidean subspace with arcs from a common base has a connected dense
countable union of compact arc images. Unless it is a countable union of arcs and
points, its complement in the subspace is an uncountable Borel set. Every subset
of that complement can be added to the dense union while preserving connectedness. -/

namespace OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R2

open Set Cardinal
open scoped Cardinal

def H1 : Prop := ∀ (dimension : ℕ) (arcs : ℕ → C(unitInterval, EuclideanSpace ℝ (Fin dimension)))
    (points : ℕ → EuclideanSpace ℝ (Fin dimension)),
    (∀ index, Function.Injective (arcs index) ∨ ∃ point, ∀ time, arcs index time = point) →
    smallInductiveDimension ((⋃ index, range (arcs index)) ∪ range points : Set (EuclideanSpace ℝ (Fin dimension))) ≤ 1

def H2 : Prop := ∀ (dimension : ℕ) (space : Set (EuclideanSpace ℝ (Fin dimension))),
    IsConnected space → 1 < smallInductiveDimension space → ¬ (2 ≤ dimension ∧ (interior space).Nonempty) →
    (∀ subspace ⊆ space, MeasurableSet subspace →
      (∃ base ∈ subspace, ∀ tip ∈ subspace, ∃ arc : C(unitInterval, EuclideanSpace ℝ (Fin dimension)),
        (Function.Injective arc ∨ ∃ point, ∀ time, arc time = point) ∧
        range arc ⊆ subspace ∧ arc 0 = base ∧ arc 1 = tip) → smallInductiveDimension subspace ≤ 1) →
    𝔠 < Cardinal.mk {part : Set (EuclideanSpace ℝ (Fin dimension)) |
      part ⊆ space ∧ IsConnected part ∧ part.Nontrivial}

section BorelSubspaces

private theorem selection_bound {ambient : Type} [TopologicalSpace ambient] [T1Space ambient]
    [MeasurableSpace ambient] [StandardBorelSpace ambient]
    {core subspace space : Set ambient} (nested : core ⊆ subspace) (inside : subspace ⊆ space)
    (dense : subspace ⊆ closure core) (connected : IsConnected core)
    (borel : MeasurableSet (subspace \ core)) (large : ¬ (subspace \ core).Countable) :
    2 ^ 𝔠 ≤ Cardinal.mk {part : Set ambient | part ⊆ space ∧ IsConnected part ∧ part.Nontrivial} := by
  classical
  let rest := subspace \ core
  let standard : StandardBorelSpace rest := borel.standardBorel
  have uncountable : ¬ Countable rest := fun countable => large (Set.countable_coe_iff.mp countable)
  have size : Cardinal.mk rest = 𝔠 := (Cardinal.mk_congr
    (PolishSpace.measurableEquivOfNotCountable (β := ℝ) uncountable not_countable).toEquiv).trans Cardinal.mk_real
  have nontrivial : core.Nontrivial := by
    obtain ⟨base, member⟩ := connected.nonempty
    by_contra absent
    have singleton : core ⊆ {base} := by
      intro point pointIn
      exact Set.mem_singleton_iff.mpr <| by
        by_contra different
        exact absent ((Set.nontrivial_iff_exists_ne member).mpr ⟨point, pointIn, different⟩)
    apply large
    exact (Set.countable_singleton base).mono <| fun point inRest =>
      (closure_minimal singleton isClosed_singleton) (dense inRest.1)
  let assign : Set rest → {part : Set ambient | part ⊆ space ∧ IsConnected part ∧ part.Nontrivial} := fun chosen =>
    let extra := (Subtype.val : rest → ambient) '' chosen
    have intoSubspace : extra ⊆ subspace := by rintro point ⟨element, _, rfl⟩; exact element.property.1
    have included : core ∪ extra ⊆ subspace := Set.union_subset nested intoSubspace
    ⟨core ∪ extra, included.trans inside, connected.subset_closure Set.subset_union_left (included.trans dense),
      nontrivial.mono Set.subset_union_left⟩
  have recover (chosen : Set rest) (element : rest) : element.val ∈ (assign chosen).val ↔ element ∈ chosen := by
    constructor
    · rintro (within | ⟨other, picked, equal⟩)
      · exact (element.property.2 within).elim
      · exact (Subtype.ext equal : other = element) ▸ picked
    · intro picked
      exact Or.inr ⟨element, picked, rfl⟩
  have injective : Function.Injective assign := by
    intro left right same
    ext element
    rw [← recover left element, ← recover right element, same]
  calc
    2 ^ 𝔠 = Cardinal.mk (Set rest) := by rw [Cardinal.mk_set, size]
    _ ≤ _ := Cardinal.mk_le_of_injective injective

private theorem countable_extension {ambient : Type} [TopologicalSpace ambient]
    {core subspace : Set ambient} (nested : core ⊆ subspace) {base : ambient} (member : base ∈ core)
    (small : (subspace \ core).Countable) : ∃ points : ℕ → ambient, core ∪ range points = subspace := by
  have enumeration := (small.union (Set.countable_singleton base)).exists_eq_range
    (show ((subspace \ core) ∪ {base}).Nonempty from ⟨base, Or.inr rfl⟩)
  obtain ⟨points, same⟩ := enumeration
  refine ⟨points, ?_⟩
  rw [← same]
  ext point
  constructor
  · rintro (found | ⟨found, _⟩ | equal)
    · exact nested found
    · exact found
    · rw [Set.mem_singleton_iff.mp equal]; exact nested member
  · intro found
    by_cases present : point ∈ core
    · exact Or.inl present
    · exact Or.inr (Or.inl ⟨found, present⟩)

theorem borel_arc_family (dimensionBound : H1) {dimension : ℕ}
    {subspace space : Set (EuclideanSpace ℝ (Fin dimension))} (inside : subspace ⊆ space)
    (borel : MeasurableSet subspace) (high : 1 < smallInductiveDimension subspace)
    {base : EuclideanSpace ℝ (Fin dimension)} (member : base ∈ subspace)
    (join : ∀ tip ∈ subspace, ∃ arc : C(unitInterval, EuclideanSpace ℝ (Fin dimension)),
      (Function.Injective arc ∨ ∃ point, ∀ time, arc time = point) ∧
      range arc ⊆ subspace ∧ arc 0 = base ∧ arc 1 = tip) :
    2 ^ 𝔠 ≤ Cardinal.mk {part : Set (EuclideanSpace ℝ (Fin dimension)) |
      part ⊆ space ∧ IsConnected part ∧ part.Nontrivial} := by
  classical
  let inhabited : Nonempty subspace := ⟨⟨base, member⟩⟩
  let targets := TopologicalSpace.denseSeq subspace
  choose arcs shapes included initial terminal using fun index => join (targets index) (targets index).property
  let core := ⋃ index : ℕ, range (arcs index)
  have nested : core ⊆ subspace := Set.iUnion_subset fun index => included index
  have baseIn (index : ℕ) : base ∈ range (arcs index) := ⟨0, initial index⟩
  have coreConnected : IsConnected core := IsConnected.iUnion_of_reflTransGen
    (fun index => isConnected_range (arcs index).continuous)
    (fun left right => Relation.ReflTransGen.single ⟨base, baseIn left, baseIn right⟩)
  have measurableCore : MeasurableSet core := MeasurableSet.iUnion fun index =>
    (isCompact_range (arcs index).continuous).isClosed.measurableSet
  have network : (Subtype.val : subspace → EuclideanSpace ℝ (Fin dimension)) '' range targets ⊆ core := by
    rintro point ⟨_, ⟨index, rfl⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨index, ⟨1, terminal index⟩⟩
  have dense : subspace ⊆ closure core := by
    intro point pointIn
    have near : (⟨point, pointIn⟩ : subspace) ∈ closure (range targets) :=
      TopologicalSpace.denseRange_denseSeq subspace _
    exact (closure_mono network) (mem_closure_image continuous_subtype_val.continuousAt near)
  apply selection_bound nested inside dense coreConnected (borel.diff measurableCore)
  intro countable
  obtain ⟨points, covered⟩ := countable_extension nested (Set.mem_iUnion.mpr ⟨0, baseIn 0⟩) countable
  have low := dimensionBound dimension arcs points shapes
  change smallInductiveDimension (core ∪ range points : Set (EuclideanSpace ℝ (Fin dimension))) ≤ 1 at low
  rw [covered] at low
  exact (not_lt_of_ge low) high

end BorelSubspaces

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_ii_R1.H2 := by
  intro dimensionBound residual dimension space connected high outside
  by_contra! small
  apply (not_lt_of_ge small)
  apply residual dimension space connected high outside
  intro subspace inside borel joined
  by_contra! large
  obtain ⟨base, member, join⟩ := joined
  have power := borel_arc_family dimensionBound inside borel large member join
  exact (not_lt_of_ge small) ((Cardinal.cantor 𝔠).trans_le power)

end OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R2

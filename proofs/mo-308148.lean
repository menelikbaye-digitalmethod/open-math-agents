import OMAStatements.S_mo_308148

open Set Cardinal Ordinal CantorBendixson
open scoped OnePoint CantorBendixson

universe u

private structure Piece (a : Ordinal.{u}) where
  X : Type u
  top : TopologicalSpace X
  compact : @CompactSpace X top
  haus : @T2Space X top
  count : Countable X
  survives : (iteratedDerivedSet (univ : Set X) a).Nonempty

private instance {a} (k : Piece a) : TopologicalSpace k.X := k.top
private instance {a} (k : Piece a) : CompactSpace k.X := k.compact
private instance {a} (k : Piece a) : T2Space k.X := k.haus
private instance {a} (k : Piece a) : Countable k.X := k.count

private theorem preservesStage {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (hi : Function.Injective f) (a : Ordinal.{u}) :
    f '' (univ : Set X)ᵈ[a] ⊆ (univ : Set Y)ᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [iteratedDerivedSet_succ, relDerivedSet_apply] at hx ⊢
    exact ⟨derivedSet_mono _ _ ih (hc.image_derivedSet hi ⟨_, hx.1, rfl⟩), ih ⟨_, hx.2, rfl⟩⟩
  | limit a ha ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [iteratedDerivedSet_limit ha, mem_iInter] at hx ⊢
    exact fun i => ih i.val i.property ⟨_, hx i, rfl⟩

private instance {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] : WeaklyLocallyCompactSpace (Σ i, X i) where
  exists_compact_mem_nhds x := ⟨range (Sigma.mk x.1), isCompact_range continuous_sigmaMk,
    isOpen_range_sigmaMk.mem_nhds ⟨x.2, rfl⟩⟩

private abbrev bouquet {ι : Type*} (X : ι → Type*) := OnePoint (Σ i, X i)

private def inclusion {ι : Type*} {X : ι → Type*} (i : ι) (x : X i) : bouquet X :=
  OnePoint.some ⟨i, x⟩

private theorem includeStage {ι : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    (i : ι) {a : Ordinal.{u}} {x : X i} (hx : x ∈ (univ : Set (X i))ᵈ[a]) :
    inclusion i x ∈ (univ : Set (bouquet X))ᵈ[a] :=
  preservesStage (OnePoint.continuous_coe.comp continuous_sigmaMk)
    (OnePoint.coe_injective.comp sigma_mk_injective) a ⟨x, hx, rfl⟩

private noncomputable def buildPiece (a : Ordinal.{u}) (hc : Countable a.ToType) : Piece a := by
  classical
  induction a using Ordinal.limitRecOn with
  | zero =>
    exact ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, by simp⟩
  | add_one a ih =>
    have hc' : Countable a.ToType := by
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [Cardinal.mk_toType]
      exact (Ordinal.card_le_card (by simp : a ≤ a + 1)).trans (by
        simpa using (Cardinal.mk_le_aleph0_iff.mpr hc))
    let k := ih hc'
    let X := fun _ : ULift.{u} ℕ => k.X
    haveI : Countable (bouquet X) := inferInstanceAs (Countable (Option (Σ i, X i)))
    refine ⟨bouquet X, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    obtain ⟨x, hx⟩ := k.survives
    let f : ℕ → bouquet X := fun i => inclusion (X := X) (ULift.up i) x
    have hinj : Function.Injective f := by
      intro i j e
      exact congrArg (fun z : Σ i, X i => z.1.down) (OnePoint.coe_injective e)
    have hInf : ((univ : Set (bouquet X))ᵈ[a]).Infinite :=
      (Set.infinite_range_of_injective hinj).mono (by
        rintro _ ⟨i, rfl⟩
        exact includeStage (X := X) (ULift.up i) hx)
    have hclosed := isClosed_iteratedDerivedSet (X := bouquet X) isClosed_univ a
    obtain ⟨y, hy, hp⟩ := hInf.exists_accPt_of_subset_isCompact hclosed.isCompact (fun _ h => h)
    exact ⟨y, by rw [iteratedDerivedSet_succ, relDerivedSet_apply]; exact ⟨hp, hy⟩⟩
  | limit a ha ih =>
    let k (i : a.ToType) : Piece i.toOrd.val := ih i.toOrd.val i.toOrd.property (by
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [Cardinal.mk_toType]
      exact (Ordinal.card_le_card i.toOrd.property.le).trans (by
        simpa using (Cardinal.mk_le_aleph0_iff.mpr hc)))
    let X := fun i => (k i).X
    haveI : Countable (bouquet X) := inferInstanceAs (Countable (Option (Σ i, X i)))
    refine ⟨bouquet X, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [iteratedDerivedSet_limit ha]
    haveI : Nonempty (Iio a) := ⟨⟨0, ha.bot_lt⟩⟩
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro i j
      exact ⟨max i j, iteratedDerivedSet_antitone _ (le_max_left i j : i ≤ max i j),
        iteratedDerivedSet_antitone _ (le_max_right i j : j ≤ max i j)⟩
    · intro b
      let i := Ordinal.ToType.mk b
      obtain ⟨x, hx⟩ := (k i).survives
      exact ⟨_, includeStage (X := X) i (a := b.val) (by simpa [i] using hx)⟩
    · exact fun b => (isClosed_iteratedDerivedSet isClosed_univ _).isCompact
    · exact fun b => isClosed_iteratedDerivedSet isClosed_univ _

private theorem sigmaBorel {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, Countable (X i)] (s : Set (Σ i, X i)) :
    @MeasurableSet (Σ i, X i) (borel (Σ i, X i)) s := by
  classical
  choose code hcode using (fun i => Countable.exists_injective_nat (X i))
  let layer (n : ℕ) : Set (Σ i, X i) := {x | x ∈ s ∧ code x.1 x.2 = n}
  have hLayer (n : ℕ) : IsClosed (layer n) := by
    apply isClosed_sigma_iff.mpr
    intro i
    apply Set.Subsingleton.isClosed
    intro x hx y hy
    exact hcode i (hx.2.trans hy.2.symm)
  have eqn : s = ⋃ n, layer n := by
    ext x
    simp [layer]
  letI := borel (Σ i, X i)
  haveI : BorelSpace (Σ i, X i) := ⟨rfl⟩
  rw [eqn]
  exact MeasurableSet.iUnion fun n => (hLayer n).measurableSet

private theorem bouquetBorel {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, Countable (X i)] (s : Set (bouquet X)) :
    @MeasurableSet (bouquet X) (borel (bouquet X)) s := by
  letI := borel (Σ i, X i)
  haveI : BorelSpace (Σ i, X i) := ⟨rfl⟩
  letI := borel (bouquet X)
  haveI : BorelSpace (bouquet X) := ⟨rfl⟩
  have h₁ := OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image'
    (sigmaBorel (OnePoint.some ⁻¹' s))
  have h₂ : (s ∩ {∞}).Finite := (finite_singleton _).subset inter_subset_right
  have e : s = OnePoint.some '' (OnePoint.some ⁻¹' s) ∪ (s ∩ {∞}) := by
    ext x
    induction x using OnePoint.rec <;> simp
  rw [e]
  exact h₁.union h₂.measurableSet

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308148.main) := by
  classical
  intro hall
  let k (i : (ω_ 1 : Ordinal).ToType) := buildPiece i.toOrd.val (by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_toType, ← Cardinal.lt_aleph_one_iff]
    exact Cardinal.lt_omega_iff_card_lt.mp i.toOrd.property)
  let X := fun i => (k i).X
  obtain ⟨a, ha, he⟩ := (hall (bouquet X)).mp (bouquetBorel (X := X))
  have small : a < ω_ 1 := by
    apply Cardinal.lt_omega_iff_card_lt.mpr
    apply Cardinal.lt_aleph_one_iff.mpr
    simpa using (Cardinal.mk_le_aleph0_iff.mpr ha)
  let i := Ordinal.ToType.mk ⟨a, small⟩
  obtain ⟨x, hx⟩ := (k i).survives
  have hm := includeStage (X := X) i (a := a) (x := x) (by simpa [i] using hx)
  simpa [he] using hm

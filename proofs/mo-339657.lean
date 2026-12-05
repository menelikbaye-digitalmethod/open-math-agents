import OMAStatements.S_mo_339657
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Ultrafilter

/-!
The construction follows Alexander V. Osipov, Countably Compact Hausdorff
Extensions of Regular Spaces.
https://www.researchgate.net/publication/417611224_Countably_Compact_Hausdorff_Extensions_of_Regular_Spaces

The points are the open traces of certain countably supported ultrafilters.
-/

open Set Filter Topology TopologicalSpace

namespace OMA.S_mo_339657

section

variable {X : Type*} [TopologicalSpace X]

private def Admissible (p : Ultrafilter X) : Prop :=
  (∃ S : Set X, S.Countable ∧ S ∈ p) ∧
  ∀ U : Opens X, (U : Set X) ∈ p → ∀ T : Set X, T.Countable → T ⊆ (U : Set X)ᶜ →
    ∃ B : Set X, B ∈ p ∧ B ⊆ U ∧ Disjoint (closure B) T

private theorem admissible_pure [T1Space X] (x : X) : Admissible (pure x : Ultrafilter X) := by
  refine ⟨⟨{x}, countable_singleton x, Ultrafilter.mem_pure.mpr (mem_singleton x)⟩, ?_⟩
  intro U hU T _ hTU
  have hx : x ∈ U := Ultrafilter.mem_pure.mp hU
  refine ⟨{x}, Ultrafilter.mem_pure.mpr (mem_singleton x), singleton_subset_iff.mpr hx, ?_⟩
  rw [isClosed_singleton.closure_eq, disjoint_singleton_left]
  exact fun ht => hTU ht hx

private theorem countable_separatingCover [RegularSpace X] {A T : Set X} (hA : A.Countable)
    (hAT : Disjoint A (closure T)) : HasSeparatingCover A T := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact Set.hasSeparatingCover_empty_left T
  obtain ⟨a, ha⟩ := hA.exists_eq_range hne
  have hloc (n : ℕ) : ∃ V : Set X, a n ∈ V ∧ IsOpen V ∧ Disjoint (closure V) T := by
    have hin : a n ∈ A := ha ▸ mem_range_self n
    have hn : a n ∉ closure T := fun h => Set.disjoint_left.mp hAT hin h
    obtain ⟨V, ⟨hv, hvo⟩, hsub⟩ :=
      (hasBasis_opens_closure (a n)).mem_iff.mp (isClosed_closure.compl_mem_nhds hn)
    exact ⟨V, hv, hvo, Set.disjoint_left.mpr fun _ hV hT => hsub hV (subset_closure hT)⟩
  choose V hv hvo hdisj using hloc
  refine ⟨V, ?_, fun n => ⟨hvo n, hdisj n⟩⟩
  rw [ha]
  rintro _ ⟨n, rfl⟩
  exact mem_iUnion_of_mem n (hv n)

omit [TopologicalSpace X] in
private theorem mem_bind_iff {p : ℕ → Ultrafilter X} {q : Ultrafilter ℕ} {B : Set X} :
    B ∈ q.bind p ↔ {n | B ∈ p n} ∈ q := by
  change B ∈ Filter.bind (q : Filter ℕ) (fun n => (p n : Filter X)) ↔ _
  rfl

/-- Remove the first finitely many forbidden neighborhoods at each index. For each
point to be avoided, the remaining initial pieces have a closed finite union. -/
private theorem admissible_bind (p : ℕ → Ultrafilter X) (hp : ∀ n, Admissible (p n))
    (havoid : ∀ x : X, ∃ O : Opens X, x ∈ O ∧ ∀ᶠ n in atTop, (O : Set X) ∉ p n)
    (q : Ultrafilter ℕ) : Admissible (q.bind p) := by
  classical
  choose S hSc hSp using fun n => (hp n).1
  refine ⟨⟨⋃ n, S n, countable_iUnion hSc, mem_bind_iff.mpr ?_⟩, ?_⟩
  · have h : {n | (⋃ i, S i) ∈ p n} = univ :=
      eq_univ_of_forall fun n => mem_of_superset (hSp n) (subset_iUnion S n)
    rw [h]
    exact univ_mem
  intro U hU T hTc hTU
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨U, hU, Subset.rfl, disjoint_empty _⟩
  obtain ⟨t, ht⟩ := hTc.exists_eq_range hT
  choose O htO hO using fun i => havoid (t i)
  have hpieces (n : ℕ) : ∃ B : Set X, B ⊆ U ∧ Disjoint (closure B) T ∧
      ((U : Set X) ∈ p n → B ∈ p n) := by
    by_cases hn : (U : Set X) ∈ p n
    · obtain ⟨B, hb, hsub, hd⟩ := (hp n).2 U hn T hTc hTU
      exact ⟨B, hsub, hd, fun _ => hb⟩
    · exact ⟨∅, empty_subset _, by simp, fun h => (hn h).elim⟩
  choose B hBU hBT hBp using hpieces
  let bad (n : ℕ) : Set ℕ := {i | i ≤ n ∧ (O i : Set X) ∉ p n}
  let C (n : ℕ) : Set X := B n ∩ ⋂ i ∈ bad n, (O i : Set X)ᶜ
  have hCB (n : ℕ) : C n ⊆ B n := inter_subset_left
  have hCp (n : ℕ) (hn : (U : Set X) ∈ p n) : C n ∈ p n := by
    have hf : (bad n).Finite := (finite_Iic n).subset fun _ hi => hi.1
    exact inter_mem (hBp n hn) ((Filter.biInter_mem hf).mpr fun i hi =>
      Ultrafilter.compl_mem_iff_notMem.mpr hi.2)
  refine ⟨⋃ n, C n, mem_bind_iff.mpr ?_, iUnion_subset fun n => (hCB n).trans (hBU n), ?_⟩
  · exact mem_of_superset (mem_bind_iff.mp hU) fun n hn =>
      mem_of_superset (hCp n hn) (subset_iUnion C n)
  · rw [Set.disjoint_right]
    intro x hx
    obtain ⟨i, rfl⟩ := ht ▸ hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hO i)
    let K : Set X := (O i : Set X)ᶜ ∪ ⋃ n ∈ Iio (max i N), closure (B n)
    have hK : IsClosed K :=
      (O i).isOpen.isClosed_compl.union ((finite_Iio _).isClosed_biUnion fun _ _ =>
        isClosed_closure)
    have hCK : (⋃ n, C n) ⊆ K := by
      refine iUnion_subset fun n z hz => ?_
      by_cases hn : n < max i N
      · exact Or.inr (mem_iUnion₂.mpr ⟨n, hn, subset_closure (hCB n hz)⟩)
      · have hle : max i N ≤ n := le_of_not_gt hn
        have hi : i ∈ bad n := ⟨(le_max_left i N).trans hle, hN n ((le_max_right i N).trans hle)⟩
        exact Or.inl (mem_iInter₂.mp hz.2 i hi)
    intro hxC
    rcases closure_minimal hCK hK hxC with hxO | hxB
    · exact hxO (htO i)
    · obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hxB
      exact Set.disjoint_left.mp (hBT n) hn (ht ▸ mem_range_self i)

private def trace (p : Ultrafilter X) : Set (Opens X) := {U | (U : Set X) ∈ p}

private def Extension (X : Type*) [TopologicalSpace X] :=
  Set.range (fun p : {p : Ultrafilter X // Admissible p} => trace p.1)

private def point (p : Ultrafilter X) (hp : Admissible p) : Extension X :=
  ⟨trace p, ⟨⟨p, hp⟩, rfl⟩⟩

private theorem exists_point (y : Extension X) :
    ∃ (p : Ultrafilter X) (hp : Admissible p), point p hp = y := by
  obtain ⟨⟨p, hp⟩, heq⟩ := y.property
  exact ⟨p, hp, Subtype.ext heq⟩

private def basic (U : Opens X) : Set (Extension X) := {y | U ∈ y.val}

private instance : TopologicalSpace (Extension X) := generateFrom (range basic)

private theorem basic_top : basic (⊤ : Opens X) = univ := by
  ext y
  obtain ⟨p, hp, rfl⟩ := exists_point y
  exact iff_true_intro (show (univ : Set X) ∈ p from univ_mem)

private theorem basic_inf (U V : Opens X) : basic (U ⊓ V) = basic U ∩ basic V := by
  ext y
  obtain ⟨p, hp, rfl⟩ := exists_point y
  exact inter_mem_iff

private theorem basic_basis : IsTopologicalBasis (range (basic : Opens X → Set (Extension X))) := by
  have h := isTopologicalBasis_of_subbasis_of_inter
    (t := (inferInstance : TopologicalSpace (Extension X)))
    (r := range (basic : Opens X → Set (Extension X))) rfl (by
      rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
      exact ⟨U ⊓ V, basic_inf U V⟩)
  have ht : (univ : Set (Extension X)) ∈ range basic := ⟨⊤, basic_top⟩
  rwa [insert_eq_of_mem ht] at h

private theorem isOpen_basic (U : Opens X) : IsOpen (basic U) := basic_basis.isOpen (mem_range_self U)

private theorem nhds_basic (y : Extension X) :
    (𝓝 y).HasBasis (fun U : Opens X => y ∈ basic U) basic := by
  apply (basic_basis.nhds_hasBasis (a := y)).to_hasBasis'
  · rintro _ ⟨⟨U, rfl⟩, hU⟩
    exact ⟨U, hU, Subset.rfl⟩
  · exact fun U hU => (isOpen_basic U).mem_nhds hU

private theorem separated_points [RegularSpace X] (y z : Extension X)
    (U : Opens X) (hy : y ∈ basic U) (hz : z ∉ basic U) :
    SeparatedNhds ({y} : Set (Extension X)) {z} := by
  obtain ⟨p, hp, rfl⟩ := exists_point y
  obtain ⟨q, hq, rfl⟩ := exists_point z
  change (U : Set X) ∈ p at hy
  change (U : Set X) ∉ q at hz
  obtain ⟨S, hSc, hSq⟩ := hq.1
  let T := S ∩ (U : Set X)ᶜ
  have hTc : T.Countable := hSc.mono inter_subset_left
  have hTq : T ∈ q := inter_mem hSq (Ultrafilter.compl_mem_iff_notMem.mpr hz)
  obtain ⟨B, hBp, hBU, hBT⟩ := hp.2 U hy T hTc inter_subset_right
  obtain ⟨P, hPc, hPp⟩ := hp.1
  let A := P ∩ B
  have hAc : A.Countable := hPc.mono inter_subset_left
  have hAp : A ∈ p := inter_mem hPp hBp
  have hAB : A ⊆ B := inter_subset_right
  have hAT : Disjoint A (closure T) :=
    Set.disjoint_left.mpr fun _ hA hT =>
      closure_minimal inter_subset_right U.isOpen.isClosed_compl hT (hBU (hAB hA))
  have hTA : Disjoint T (closure A) := hBT.symm.mono_right (closure_mono hAB)
  obtain ⟨V, W, hVo, hWo, hAV, hTW, hVW⟩ := hasSeparatingCovers_iff_separatedNhds.mp
    ⟨countable_separatingCover hAc hAT, countable_separatingCover hTc hTA⟩
  let V' : Opens X := ⟨V, hVo⟩
  let W' : Opens X := ⟨W, hWo⟩
  refine ⟨basic V', basic W', isOpen_basic V', isOpen_basic W', ?_, ?_, ?_⟩
  · exact singleton_subset_iff.mpr (show V ∈ p from mem_of_superset hAp hAV)
  · exact singleton_subset_iff.mpr (show W ∈ q from mem_of_superset hTq hTW)
  · rw [Set.disjoint_left]
    intro x hxV hxW
    obtain ⟨r, hr, rfl⟩ := exists_point x
    have hi : V ∩ W ∈ r := inter_mem (show V ∈ r from hxV) (show W ∈ r from hxW)
    have hempty : V ∩ W = (∅ : Set X) := hVW.eq_bot
    rw [hempty] at hi
    exact Ultrafilter.empty_notMem (f := r) hi

private theorem extension_t2 [RegularSpace X] : T2Space (Extension X) := by
  classical
  constructor
  intro y z hne
  have htrace : y.val ≠ z.val := fun h => hne (Subtype.ext h)
  have hsep : SeparatedNhds ({y} : Set (Extension X)) {z} := by
    by_cases h : ∃ U : Opens X, y ∈ basic U ∧ z ∉ basic U
    · obtain ⟨U, hy, hz⟩ := h
      exact separated_points y z U hy hz
    · obtain ⟨U, hz, hy⟩ : ∃ U : Opens X, z ∈ basic U ∧ y ∉ basic U := by
        by_contra! hn
        apply htrace
        ext U
        exact ⟨fun hy => by by_contra hz; exact h ⟨U, hy, hz⟩, hn U⟩
      exact (separated_points z y U hz hy).symm
  obtain ⟨V, W, hV, hW, hy, hz, hd⟩ := hsep
  exact ⟨V, W, hV, hW, hy (mem_singleton y), hz (mem_singleton z), hd⟩

private def includePoint [T1Space X] (x : X) : Extension X := point (pure x) (admissible_pure x)

private theorem preimage_basic [T1Space X] (U : Opens X) :
    includePoint ⁻¹' basic U = (U : Set X) :=
  Set.ext fun _ => Ultrafilter.mem_pure

private theorem includePoint_embedding [T2Space X] : IsEmbedding (includePoint : X → Extension X) := by
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_, ?_⟩
  · have hX : (𝓝 x).HasBasis (fun U : Opens X => x ∈ U) (fun U => (U : Set X)) := by
      refine ⟨fun s => ⟨?_, ?_⟩⟩
      · intro hs
        obtain ⟨V, ⟨hx, hV⟩, hsub⟩ := (nhds_basis_opens x).mem_iff.mp hs
        exact ⟨⟨V, hV⟩, hx, hsub⟩
      · rintro ⟨U, hU, hsub⟩
        exact mem_of_superset (U.isOpen.mem_nhds hU) hsub
    apply hX.eq_of_same_basis
    have hmem (U : Opens X) : includePoint x ∈ basic U ↔ x ∈ U := Ultrafilter.mem_pure
    simpa only [preimage_basic, hmem] using (nhds_basic (includePoint x)).comap includePoint
  · intro x y hxy
    by_contra hne
    have hy : y ∈ ({x} : Set X)ᶜ := by simpa [eq_comm] using hne
    let U : Opens X := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hmem : includePoint y ∈ basic U := Ultrafilter.mem_pure.mpr hy
    rw [← hxy] at hmem
    exact (Ultrafilter.mem_pure.mp hmem : x ∈ ({x} : Set X)ᶜ) (mem_singleton x)

private theorem extension_countablyCompact [T1Space X] :
    IsCountablyCompact (univ : Set (Extension X)) := by
  classical
  refine IsCountablyCompact.of_seq_clusterPt fun y _ => ?_
  by_cases h : ∃ x : X, MapClusterPt (includePoint x) atTop y
  · obtain ⟨x, hx⟩ := h
    exact ⟨includePoint x, mem_univ _, hx⟩
  choose p hp heq using fun n => exists_point (y n)
  have hav (x : X) : ∃ U : Opens X, x ∈ U ∧ ∀ᶠ n in atTop, (U : Set X) ∉ p n := by
    have hn : ¬ MapClusterPt (includePoint x) atTop y := fun hx => h ⟨x, hx⟩
    rw [mapClusterPt_iff_frequently] at hn
    push Not at hn
    obtain ⟨s, hs, hev⟩ := hn
    obtain ⟨U, hU, hUs⟩ := (nhds_basic (includePoint x)).mem_iff.mp hs
    refine ⟨U, Ultrafilter.mem_pure.mp hU, hev.mono fun n hn hpn => hn (hUs ?_)⟩
    rw [← heq n]
    exact hpn
  let q := Ultrafilter.of (atTop : Filter ℕ)
  let z := point (q.bind p) (admissible_bind p hp hav q)
  refine ⟨z, mem_univ _, mapClusterPt_iff_ultrafilter.mpr ⟨q, Ultrafilter.of_le _, ?_⟩⟩
  refine (nhds_basic z).tendsto_right_iff.mpr fun U hU => ?_
  have hu : (U : Set X) ∈ q.bind p := hU
  have hqu : {n | (U : Set X) ∈ p n} ∈ q := mem_bind_iff.mp hu
  refine mem_of_superset hqu fun n hn => ?_
  change y n ∈ basic U
  rw [← heq n]
  exact hn

end

end OMA.S_mo_339657

theorem OMA.solution : type_of% @OMA.S_mo_339657.main := by
  intro X _ _
  exact ⟨OMA.S_mo_339657.Extension X, inferInstance, OMA.S_mo_339657.extension_t2,
    OMA.S_mo_339657.extension_countablyCompact, OMA.S_mo_339657.includePoint,
    OMA.S_mo_339657.includePoint_embedding⟩

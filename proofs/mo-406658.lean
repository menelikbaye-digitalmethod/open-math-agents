/-
Problem: https://mathoverflow.net/questions/406658
Blackadar, Operator Algebras, II.10.4.3 invokes the asserted basis.
This proof uses compact subgroup averages of rank-one operators; finite-dimensional
invariant pieces with different kernels give orthogonal sectors, each separable
via a second-countable quotient.
-/
import OMAStatements.S_mo_406658


section

open Set Filter Topology
open scoped Pointwise

namespace MO406658

section GroupTopology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma refineCompactNeighborhood (U C : Set G) (hU : IsCompact U)
    (h1 : U ∈ 𝓝 (1 : G)) (hC : IsCompact C) :
    ∃ V : Set G, IsCompact V ∧ V ∈ 𝓝 (1 : G) ∧ V⁻¹ = V ∧
      V * V ⊆ interior U ∧ ∀ g ∈ C, ∀ z ∈ V, g * z * g⁻¹ ∈ U := by
  let f : G × G → G := fun p => p.1 * p.2 * p.1⁻¹
  have hf : Continuous f := by fun_prop
  have hU' : (1 : G) ∈ interior U := mem_interior_iff_mem_nhds.mpr h1
  have hprod : C ×ˢ ({1} : Set G) ⊆ f ⁻¹' interior U := by
    rintro ⟨g, z⟩ ⟨_, hz⟩
    have hz' : z = 1 := by simpa using hz
    subst z
    simpa only [mem_preimage, f, mul_one, mul_inv_cancel] using hU'
  obtain ⟨A,W,_,hW,hCA,hW1,hAW⟩ :=
    generalized_tube_lemma hC isCompact_singleton (isOpen_interior.preimage hf) hprod
  have hW' : (1 : G) ∈ W := hW1 (by simp)
  have hnb : interior U ∩ W ∈ 𝓝 (1 : G) :=
    inter_mem (isOpen_interior.mem_nhds hU') (hW.mem_nhds hW')
  obtain ⟨V,hVn,hVc,hVi,hVp⟩ := exists_closed_nhds_one_inv_eq_mul_subset hnb
  have hVsub : V ⊆ interior U ∩ W := by
    intro z hz
    apply hVp
    rw [← mul_one z]
    exact Set.mul_mem_mul hz (mem_of_mem_nhds hVn)
  refine ⟨V,hU.of_isClosed_subset hVc (hVsub.trans (inter_subset_left.trans interior_subset)),
    hVn,hVi,hVp.trans inter_subset_left,?_⟩
  intro g hg z hz
  have h : (g,z) ∈ f ⁻¹' interior U := hAW ⟨hCA hg,(hVsub hz).2⟩
  exact interior_subset h

theorem compactNormalTower (U : Set G) (hU : U ∈ 𝓝 (1 : G))
    [SigmaCompactSpace G] :
    ∃ K : Subgroup G, K.Normal ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U ∧
      ∃ V : ℕ → Set G, Antitone V ∧ (∀ n, IsCompact (V n)) ∧
        (∀ n, (K : Set G) ⊆ interior (V n)) ∧ (⋂ n, V n) = (K : Set G) := by
  classical
  obtain ⟨V0,hV0,hV01,hV0U⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  let CompactNbhd := {s : Set G // IsCompact s ∧ s ∈ 𝓝 (1 : G)}
  let build (n : ℕ) (a : CompactNbhd) :=
    refineCompactNeighborhood a.val (compactCovering G n) a.prop.1 a.prop.2
      (isCompact_compactCovering G n)
  let Vaux : ℕ → CompactNbhd := Nat.rec ⟨V0,hV0,mem_interior_iff_mem_nhds.mp hV01⟩
    (fun n s => ⟨(build n s).choose,(build n s).choose_spec.1,(build n s).choose_spec.2.1⟩)
  let V (n : ℕ) : Set G := (Vaux n).val
  have hVprod (n : ℕ) : V (n+1) * V (n+1) ⊆ interior (V n) :=
    (build n (Vaux n)).choose_spec.2.2.2.1
  have hVinv (n : ℕ) : (V (n+1))⁻¹ = V (n+1) :=
    (build n (Vaux n)).choose_spec.2.2.1
  have hVconj (n : ℕ) (g : G) (hg : g ∈ compactCovering G n) (x : G)
      (hx : x ∈ V (n+1)) : g*x*g⁻¹ ∈ V n :=
    (build n (Vaux n)).choose_spec.2.2.2.2 g hg x hx
  have hn1 (n : ℕ) : (1 : G) ∈ V n := mem_of_mem_nhds (Vaux n).prop.2
  have hstep (n : ℕ) : V (n+1) ⊆ interior (V n) := fun z hz =>
    hVprod n (mul_one z ▸ Set.mul_mem_mul hz (hn1 (n+1)))
  have hanti : Antitone V := antitone_nat_of_succ_le fun n => (hstep n).trans interior_subset
  let K : Subgroup G :=
    { carrier := ⋂ n, V n
      one_mem' := mem_iInter.mpr hn1
      mul_mem' := by
        intro x y hx hy
        exact mem_iInter.mpr fun n => interior_subset (hVprod n
          (Set.mul_mem_mul (mem_iInter.mp hx (n+1)) (mem_iInter.mp hy (n+1))))
      inv_mem' := by
        intro x hx
        refine mem_iInter.mpr fun n => hanti (Nat.le_succ n) ?_
        rw [← hVinv n]
        exact Set.inv_mem_inv.mpr (mem_iInter.mp hx (n+1)) }
  refine ⟨K,?_,?_,?_,V,hanti,(fun n => (Vaux n).prop.1),?_,rfl⟩
  · constructor
    intro x hx g
    obtain ⟨m,hm⟩ := exists_mem_compactCovering g
    refine mem_iInter.mpr fun n => hanti (le_max_left n m) ?_
    apply hVconj (max n m) g (compactCovering_subset G (le_max_right n m) hm) x
    exact mem_iInter.mp hx (max n m + 1)
  · have hclosed : IsClosed (⋂ n, V n) := isClosed_iInter (fun n => (Vaux n).prop.1.isClosed)
    exact (Vaux 0).prop.1.of_isClosed_subset hclosed (iInter_subset _ 0)
  · exact (iInter_subset V 0).trans (hV0U.trans interior_subset)
  · intro n x hx
    exact hstep n (mem_iInter.mp hx (n+1))

omit [LocallyCompactSpace G] in
theorem secondCountable_quotient_of_compactTower [SigmaCompactSpace G] (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (V : ℕ → Set G) (hanti : Antitone V)
    (hV : ∀ n, IsCompact (V n)) (hIv : ∀ n, (K : Set G) ⊆ interior (V n))
    (hi : (⋂ n, V n) = (K : Set G)) :
    SecondCountableTopology (G ⧸ K) := by
  classical
  let q : G → G ⧸ K := QuotientGroup.mk
  have q_open : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have q_cont : Continuous q := (QuotientGroup.isQuotientMap_mk K).continuous
  have q_surj : Function.Surjective q := (QuotientGroup.isQuotientMap_mk K).surjective
  let C (n : ℕ) (g : G) := (fun x => g⁻¹*x) ⁻¹' interior (V n)
  have C_open (n : ℕ) (g : G) : IsOpen (C n g) :=
    isOpen_interior.preimage (by fun_prop)
  have cover (n : ℕ) : (univ : Set G) ⊆ ⋃ g, C n g := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ?_⟩
    change x⁻¹*x ∈ interior (V n)
    rw [inv_mul_cancel]
    exact hIv n K.one_mem
  choose seq hseq using fun n => isLindelof_univ.indexed_countable_subcover
    (C n) (C_open n) (cover n)
  let S : ℕ × ℕ → Set (G ⧸ K) := fun p => q '' C p.1 (seq p.1 p.2)
  have hb : TopologicalSpace.IsTopologicalBasis (range S) := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨n,i⟩,rfl⟩
      exact q_open _ (C_open n _)
    intro y U hy hU
    obtain ⟨x,rfl⟩ := q_surj y
    let W : Set G := (fun z => x*z) ⁻¹' (q ⁻¹' U)
    have hW : IsOpen W := (hU.preimage q_cont).preimage (by fun_prop)
    have hKW : (K : Set G) ⊆ W := by
      intro k hk
      have hxk : q x = q (x*k) := by
        apply QuotientGroup.eq.mpr
        rw [← mul_assoc,inv_mul_cancel,one_mul]
        exact hk
      change q (x*k) ∈ U
      exact hxk ▸ hy
    let f : G × G → G := fun z => z.1⁻¹*z.2
    have hKW2 : (K : Set G) ×ˢ (K : Set G) ⊆ f ⁻¹' W := by
      rintro ⟨k,l⟩ ⟨hk,hl⟩
      exact hKW (K.mul_mem (K.inv_mem hk) hl)
    obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩ :=
      generalized_tube_lemma hK hK (hW.preimage (by fun_prop)) hKW2
    have hV' : Directed (· ⊇ ·) V :=
      fun m n => ⟨max m n, hanti (le_max_left _ _), hanti (le_max_right _ _)⟩
    obtain ⟨n,hn⟩ := exists_subset_nhds_of_isCompact hV' hV
      (U := A ∩ B) (by
        intro k hk
        rw [hi] at hk
        exact (hA.inter hB).mem_nhds ⟨hKA hk,hKB hk⟩)
    obtain ⟨i,hxi⟩ := mem_iUnion.mp (hseq n (mem_univ x))
    refine ⟨S (n,i),mem_range_self _,⟨x,hxi,rfl⟩,?_⟩
    rintro _ ⟨z,hzi,rfl⟩
    let g := seq n i
    have hleft : g⁻¹*x ∈ V n := interior_subset hxi
    have hright : g⁻¹*z ∈ V n := interior_subset hzi
    have hw : f (g⁻¹*x,g⁻¹*z) ∈ W :=
      hAB ⟨(hn hleft).1,(hn hright).2⟩
    have hz : x * ((g⁻¹*x)⁻¹*(g⁻¹*z)) = z := by group
    change q (x * ((g⁻¹*x)⁻¹*(g⁻¹*z))) ∈ U at hw
    rwa [hz] at hw
  exact hb.secondCountableTopology (countable_range S)

end GroupTopology

end MO406658

end

section

open Set

namespace MO406658

/-- A relatively countable intersection in a compact neighborhood tower also gives a
compact neighborhood tower, so its quotient is second countable. -/
theorem secondCountable_quotient_of_relative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    (K N : Subgroup G) (hNK : N ≤ K) (hN : IsCompact (N : Set G))
    (V : ℕ → Set G) (hVnb : ∀ n, (K : Set G) ⊆ interior (V n))
    (hVK : (⋂ n, V n) = (K : Set G))
    (U : ℕ → Set G) (hU : ∀ n, IsOpen (U n))
    (hUN : ∀ n, (N : Set G) ⊆ U n)
    (hUeq : (K : Set G) ∩ (⋂ n, U n) = (N : Set G)) :
    SecondCountableTopology (G ⧸ N) := by
  choose C hCcompact hCclosed hCnb hCsub using
    fun n : ℕ => exists_compact_closed_between hN (isOpen_interior.inter (hU n))
      (fun x hx => ⟨hVnb n (hNK hx), hUN n hx⟩)
  let W : ℕ → Set G := Nat.rec (C 0) (fun n s => s ∩ C (n + 1))
  have hWle (n : ℕ) : W n ⊆ C n := by
    cases n
    · exact Subset.rfl
    · exact inter_subset_right
  have hWanti : Antitone W :=
    antitone_nat_of_succ_le (fun _ => inter_subset_left)
  have hWcompact (n : ℕ) : IsCompact (W n) := by
    induction n with
    | zero => exact hCcompact 0
    | succ n ih => exact ih.inter_right (hCclosed (n + 1))
  have hWnb (n : ℕ) : (N : Set G) ⊆ interior (W n) := by
    induction n with
    | zero => exact hCnb 0
    | succ n ih =>
      change (N : Set G) ⊆ interior (W n ∩ C (n + 1))
      rw [interior_inter]
      exact subset_inter ih (hCnb (n + 1))
  have hWeq : (⋂ n, W n) = (N : Set G) := by
    apply Subset.antisymm
    · intro x hx
      have hxCV (n : ℕ) : x ∈ interior (V n) ∩ U n :=
        hCsub n (hWle n (mem_iInter.mp hx n))
      have hxK : x ∈ (K : Set G) := by
        rw [← hVK]
        exact mem_iInter.mpr fun n => interior_subset (hxCV n).1
      rw [← hUeq]
      exact ⟨hxK, mem_iInter.mpr fun n => (hxCV n).2⟩
    · intro x hx
      exact mem_iInter.mpr fun n => interior_subset (hWnb n hx)
  exact secondCountable_quotient_of_compactTower N hN W hWanti hWcompact hWnb hWeq

end MO406658

end

section

open Set TopologicalSpace InnerProductSpace
open scoped InnerProductSpace

namespace MO406658

theorem basisInDenseSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (D : Submodule ℂ H) (hD : Dense (D : Set H)) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H), ∀ i, b i ∈ D := by
  classical
  obtain ⟨u,hu⟩ := exists_dense_seq D
  let f : ℕ → H := Subtype.val ∘ u
  have hf : DenseRange f := hD.denseRange_val.comp hu continuous_subtype_val
  let g := gramSchmidtNormed ℂ f
  let ι := {i : ℕ // g i ≠ 0}
  let v : ι → H := fun i => g i.1
  have hspan : Submodule.span ℂ (range v) = Submodule.span ℂ (range g) := by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact mem_range_self i.1)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : g i = 0
      · rw [hi]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (mem_range_self (f := v) ⟨i,hi⟩)
  have hv : Orthonormal ℂ v := gramSchmidtNormed_orthonormal' f
  have ht : ⊤ ≤ (Submodule.span ℂ (range v)).topologicalClosure := by
    rw [hspan, span_gramSchmidtNormed_range, span_gramSchmidt, top_le_iff]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp
      (hf.mono (fun _ hx => Submodule.subset_span hx))
  refine ⟨ι,HilbertBasis.mk hv ht,?_⟩
  intro i
  rw [HilbertBasis.coe_mk]
  apply (show Submodule.span ℂ (range v) ≤ D from ?_)
  exact Submodule.subset_span (mem_range_self i)
  rw [hspan, span_gramSchmidtNormed_range, span_gramSchmidt]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (u i).prop)

end MO406658

end

section

open Set
open scoped InnerProductSpace

namespace MO406658

universe u v w

/-- The union of orthonormal bases of pairwise orthogonal subspaces with dense span is
an orthonormal basis of the ambient Hilbert space. -/
theorem basis_iSup {ι : Type u} {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : ι → Submodule ℂ H) [∀ i, CompleteSpace (F i)]
    (horth : Pairwise (fun i j => F i ⟂ F j))
    (hdense : Dense ((⨆ i, F i : Submodule ℂ H) : Set H))
    (β : ι → Type w) (b : ∀ i, HilbertBasis (β i) ℂ (F i)) :
    ∃ B : HilbertBasis (Σ i, β i) ℂ H, ∀ i j, B ⟨i, j⟩ = (b i j : H) := by
  classical
  let L (i : ι) := (F i).subtypeₗᵢ
  let v (j : Σ i, β i) := L j.1 (b j.1 j.2)
  have hL : OrthogonalFamily ℂ (fun i => F i) L :=
    OrthogonalFamily.of_pairwise horth
  have hv : Orthonormal ℂ v :=
    hL.orthonormal_sigma_orthonormal (fun i => (b i).orthonormal)
  let S := Submodule.span ℂ (range v)
  have hF (i : ι) : F i ≤ S.topologicalClosure := by
    intro x hx
    let P := Submodule.span ℂ (range (b i))
    have hle : P.map (L i).toLinearMap ≤ S := by
      rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span (mem_range_self (f := v) ⟨i, j⟩)
    apply Submodule.topologicalClosure_mono hle
    apply P.topologicalClosure_map (L i).toContinuousLinearMap
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [show P.topologicalClosure = ⊤ from (b i).dense_span]
    trivial
  have hS : ⊤ ≤ S.topologicalClosure := by
    have hiSup : (⨆ i, F i).topologicalClosure ≤ S.topologicalClosure :=
      (⨆ i, F i).topologicalClosure_minimal (iSup_le hF) S.isClosed_topologicalClosure
    rw [Submodule.dense_iff_topologicalClosure_eq_top.mp hdense] at hiSup
    exact hiSup
  refine ⟨HilbertBasis.mk hv hS, fun i j => ?_⟩
  rw [HilbertBasis.coe_mk]
  rfl

end MO406658

end

section

open Set Filter Topology
open scoped Pointwise

namespace MO406658

theorem existsOpenSigmaCompactSubgroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ SigmaCompactSpace H := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  let H := Subgroup.closure K
  refine ⟨H, H.isOpen_of_mem_nhds (Filter.mem_of_superset hK1 Subgroup.subset_closure), ?_⟩
  apply (isSigmaCompact_iff_sigmaCompactSpace (s := (H : Set G))).mp
  let D := K ∪ K⁻¹
  have hDc : IsCompact D := hK.union hK.inv
  have hpow : (H : Set G) = ⋃ n : ℕ, D ^ n := by
    ext x
    change x ∈ H.toSubmonoid ↔ x ∈ ⋃ n : ℕ, D ^ n
    rw [Subgroup.closure_toSubmonoid]
    constructor
    · intro hx
      induction hx using Submonoid.closure_induction with
      | mem a ha =>
        change a ∈ D at ha
        exact mem_iUnion.mpr ⟨1, by simpa using ha⟩
      | one =>
        exact mem_iUnion.mpr ⟨0, by simp⟩
      | mul a b _ _ ha hb =>
        obtain ⟨m, hm⟩ := mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := mem_iUnion.mp hb
        exact mem_iUnion.mpr ⟨m + n, by
          rw [pow_add]
          exact Set.mul_mem_mul hm hn⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      clear hx
      change x ∈ Submonoid.closure D
      induction n generalizing x with
      | zero =>
        have hx : x = 1 := by simpa only [pow_zero, Set.mem_one] using hn
        rw [hx]
        exact one_mem _
      | succ n ih =>
        rw [pow_succ] at hn
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hn
        exact mul_mem (ih a ha) (Submonoid.subset_closure hb)
  rw [hpow]
  apply isSigmaCompact_iUnion_of_isCompact
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    exact (isCompact_singleton : IsCompact ({1} : Set G))
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hDc

open MeasureTheory
open scoped InnerProductSpace ENNReal

section ZeroExtension

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {e : A → B} (he : MeasurableEmbedding e) (μ : Measure B)

omit [MeasurableSpace A] [MeasurableSpace B] in
private lemma extendZero_off (u : A → ℂ) {x : B} (hx : x ∉ range e) :
    Function.extend e u 0 x = 0 := by
  apply Function.extend_apply'
  exact hx

omit [MeasurableSpace A] [MeasurableSpace B] in
private lemma extendZero_support (u : A → ℂ) :
    (Function.extend e u 0).support ⊆ range e := by
  intro x hx
  by_contra hn
  exact hx (extendZero_off (e := e) u hn)

include he

private lemma extendZero_norm (u : A → ℂ) :
    eLpNorm (Function.extend e u 0) 2 μ = eLpNorm u 2 (μ.comap e) := by
  rw [← eLpNorm_restrict_eq_of_support_subset (extendZero_support (e := e) u),
    ← he.map_comap, he.eLpNorm_map_measure]
  congr 1
  funext x
  exact he.injective.extend_apply _ _ x

private lemma extendZero_memLp (u : Lp ℂ 2 (μ.comap e)) :
    MemLp (Function.extend e (u : A → ℂ) 0) 2 μ :=
  ⟨(he.stronglyMeasurable_extend (Lp.stronglyMeasurable u)
      stronglyMeasurable_const).aestronglyMeasurable,
    by rw [extendZero_norm he μ]; exact (Lp.memLp u).2⟩

/-- Zero extension carries a.e. equality for the pulled-back measure to a.e. equality. -/
theorem extendZero_ae {u v : A → ℂ} (h : u =ᵐ[μ.comap e] v) :
    Function.extend e u 0 =ᵐ[μ] Function.extend e v 0 := by
  have h' : Function.extend e u 0 =ᵐ[μ.restrict (range e)] Function.extend e v 0 := by
    rw [← he.map_comap, Filter.EventuallyEq, he.ae_map_iff]
    simpa only [Filter.EventuallyEq, he.injective.extend_apply] using h
  have hw := (ae_restrict_iff' he.measurableSet_range).mp h'
  filter_upwards [hw] with x hx
  by_cases hs : x ∈ range e
  · exact hx hs
  · rw [extendZero_off u hs, extendZero_off v hs]

/-- The isometric map obtained by extending an L² representative by zero off the embedding. -/
noncomputable def zeroExtendLp : Lp ℂ 2 (μ.comap e) →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun u := (extendZero_memLp he μ u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine ((extendZero_memLp he μ (u + v)).coeFn_toLp).trans ?_
    refine (extendZero_ae he μ (Lp.coeFn_add u v)).trans ?_
    filter_upwards [Lp.coeFn_add ((extendZero_memLp he μ u).toLp _)
      ((extendZero_memLp he μ v).toLp _),
      (extendZero_memLp he μ u).coeFn_toLp, (extendZero_memLp he μ v).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    by_cases hx : x ∈ range e
    · obtain ⟨y, rfl⟩ := hx
      simp only [he.injective.extend_apply, Pi.add_apply]
    · simp only [extendZero_off _ hx, add_zero]
  map_smul' c u := by
    apply Lp.ext
    refine ((extendZero_memLp he μ (c • u)).coeFn_toLp).trans ?_
    refine (extendZero_ae he μ (Lp.coeFn_smul c u)).trans ?_
    filter_upwards [Lp.coeFn_smul c ((extendZero_memLp he μ u).toLp _),
      (extendZero_memLp he μ u).coeFn_toLp] with x h₁ h₂
    change _ = (c • (extendZero_memLp he μ u).toLp _) x
    rw [h₁, Pi.smul_apply, h₂]
    by_cases hx : x ∈ range e
    · obtain ⟨y, rfl⟩ := hx
      simp only [he.injective.extend_apply, Pi.smul_apply]
    · simp only [extendZero_off _ hx, smul_zero]
  norm_map' u := by
    change ‖(extendZero_memLp he μ u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, extendZero_norm he μ, Lp.norm_def]

theorem zeroExtendLp_coe (u : Lp ℂ 2 (μ.comap e)) :
    (zeroExtendLp he μ u : B → ℂ) =ᵐ[μ] Function.extend e (u : A → ℂ) 0 :=
  (extendZero_memLp he μ u).coeFn_toLp

theorem zeroExtendLp_inner_of_disjoint {C : Type*} [MeasurableSpace C]
    {e' : C → B} (he' : MeasurableEmbedding e')
    (hdisj : Disjoint (range e) (range e'))
    (u : Lp ℂ 2 (μ.comap e)) (v : Lp ℂ 2 (μ.comap e')) :
    ⟪zeroExtendLp he μ u, zeroExtendLp he' μ v⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def, ← integral_zero B]
  apply integral_congr_ae
  filter_upwards [zeroExtendLp_coe he μ u, zeroExtendLp_coe he' μ v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ range e
  · have hx' : x ∉ range e' := fun hx' => Set.disjoint_left.mp hdisj hx hx'
    rw [extendZero_off _ hx', inner_zero_right]
  · rw [extendZero_off _ hx, inner_zero_left]

end ZeroExtension

section ContinuousExtension

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
  {e : A → B} (he : IsOpenEmbedding e) (hc : IsClosed (range e))

include he hc

omit [T2Space B] in
private lemma extendZero_continuous {f : A → ℂ} (hf : Continuous f) :
    Continuous (Function.extend e f 0) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ range e
  · obtain ⟨a, rfl⟩ := hx
    apply he.continuousAt_iff.mp
    have h : Function.extend e f 0 ∘ e = f := by
      funext y
      exact he.injective.extend_apply _ _ y
    rw [h]
    exact hf.continuousAt
  · apply (continuousAt_const : ContinuousAt (fun _ : B => (0 : ℂ)) x).congr
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    exact (extendZero_off f hy).symm

omit hc in
private lemma extendZero_compact {f : A → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (Function.extend e f 0) := by
  have hK : IsCompact (e '' tsupport f) := hf.image he.continuous
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx
  obtain ⟨a, rfl⟩ := extendZero_support f hx
  refine ⟨a, subset_closure ?_, rfl⟩
  change f a ≠ 0
  exact fun h => hx (by rw [he.injective.extend_apply, h])

end ContinuousExtension

section GluePieces

universe u

variable {A B I : Type u} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B]
  [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.Regular]

omit [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [BorelSpace B] [μ.Regular] in
private lemma coeFn_finset_sum {J : Type*} (s : Finset J) (v : J → Lp ℂ 2 μ) :
    ((∑ i ∈ s, v i : Lp ℂ 2 μ) : B → ℂ) =ᵐ[μ] fun z => ∑ i ∈ s, v i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ((0 : Lp ℂ 2 μ) : B → ℂ) =ᵐ[μ] (0 : B → ℂ)
    exact Lp.coeFn_zero ℂ 2 μ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Lp.coeFn_add (v i) (∑ j ∈ s, v j)).trans (ih.mono fun z hz => by
      rw [Pi.add_apply, hz])

omit [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [BorelSpace B] [μ.Regular] in
private lemma ae_finset_sum {J : Type*} (s : Finset J) {f g : J → B → ℂ}
    (h : ∀ i, f i =ᵐ[μ] g i) :
    (fun z => ∑ i ∈ s, f i z) =ᵐ[μ] fun z => ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    filter_upwards [h i, ih] with z h₁ h₂
    simp only [Finset.sum_insert hi, h₁, h₂]

private theorem denseBasis_maps_into_closure {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L : E →ₗᵢ[ℂ] F) (b : HilbertBasis J ℂ E) (S : Submodule ℂ F)
    (hb : ∀ j, L (b j) ∈ S) (x : E) :
    L x ∈ S.topologicalClosure := by
  let P := Submodule.span ℂ (range b)
  have hle : P.map L.toLinearMap ≤ S := by
    rw [Submodule.map_le_iff_le_comap]
    exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hb j)
  apply (Submodule.topologicalClosure_mono hle)
  apply P.topologicalClosure_map L.toContinuousLinearMap
  exact ⟨x, by rw [show P.topologicalClosure = ⊤ from b.dense_span]; trivial, rfl⟩

omit [T2Space B] [LocallyCompactSpace B] [μ.Regular] in
private theorem compactSupport_piecewise_zeroExtend
    (e : I → A → B) (he : ∀ i, IsOpenEmbedding (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hcover : ∀ z : B, ∃ i, z ∈ range (e i))
    (f : B → ℂ) (hfc : HasCompactSupport f) (hf : MemLp f 2 μ) :
    ∃ s : Finset I, ∃ hp : ∀ i : I, MemLp (f ∘ e i) 2 (μ.comap (e i)),
      (∑ i ∈ s, zeroExtendLp (he i).measurableEmbedding μ ((hp i).toLp _)) = hf.toLp f := by
  classical
  -- Only finitely many pieces are needed to cover the compact support.
  obtain ⟨s, hs⟩ := hfc.elim_finite_subcover (fun i => range (e i))
    (fun i => (he i).isOpen_range) (fun z _ => mem_iUnion.mpr (hcover z))
  have hp (i : I) : MemLp (f ∘ e i) 2 (μ.comap (e i)) := by
    apply ((he i).measurableEmbedding.memLp_map_measure_iff).mp
    rw [(he i).measurableEmbedding.map_comap]
    exact hf.mono_measure Measure.restrict_le_self
  let v (i : I) := zeroExtendLp (he i).measurableEmbedding μ ((hp i).toLp _)
  have hv (i : I) : (v i : B → ℂ) =ᵐ[μ] Function.extend (e i) (f ∘ e i) 0 :=
    (zeroExtendLp_coe (he i).measurableEmbedding μ ((hp i).toLp _)).trans
      (extendZero_ae (he i).measurableEmbedding μ (hp i).coeFn_toLp)
  have hpoint (z : B) : (∑ i ∈ s, Function.extend (e i) (f ∘ e i) 0 z) = f z := by
    by_cases hz : z ∈ ⋃ i ∈ s, range (e i)
    · obtain ⟨i, hi, a, ha⟩ := mem_iUnion₂.mp hz
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [← ha, (he i).injective.extend_apply]
        rfl
      · intro j _ hji
        exact extendZero_off _ (fun hj => Set.disjoint_left.mp (hdisj hji) hj ⟨a, ha⟩)
    · have hzero : f z = 0 := by
        by_contra hne
        exact hz (hs (subset_closure hne))
      rw [hzero]
      apply Finset.sum_eq_zero
      intro i hi
      exact extendZero_off _ (fun hzi => hz (mem_iUnion₂.mpr ⟨i, hi, hzi⟩))
  have hsum : (∑ i ∈ s, v i) = hf.toLp f := by
    apply Lp.ext
    have hpoint_ae : (fun z => ∑ i ∈ s, Function.extend (e i) (f ∘ e i) 0 z) =ᵐ[μ] f :=
      Eventually.of_forall hpoint
    exact (coeFn_finset_sum μ s v).trans
      ((ae_finset_sum μ s hv).trans
        (hpoint_ae.trans hf.coeFn_toLp.symm))
  exact ⟨s, hp, hsum⟩

private theorem topologicalClosure_eq_top_of_compactSupport [NormalSpace B]
    (S : Submodule ℂ (Lp ℂ 2 μ))
    (hcompact : ∀ f : B → ℂ, HasCompactSupport f → ∀ hf : MemLp f 2 μ,
      hf.toLp f ∈ S.topologicalClosure) :
    S.topologicalClosure = ⊤ := by
  apply top_unique
  intro u _
  change u ∈ (S.topologicalClosure : Set (Lp ℂ 2 μ))
  rw [← S.isClosed_topologicalClosure.closure_eq]
  apply (Metric.mem_closure_iff).mpr
  intro ε hε
  have hε' : ENNReal.ofReal (ε / 2) ≠ 0 := by positivity
  obtain ⟨f, hc, hdist, _, hf⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by simp) hε'
  refine ⟨hf.toLp f, hcompact f hc hf, ?_⟩
  have hd : edist u (hf.toLp f) ≤ ENNReal.ofReal (ε / 2) := by
    simpa only [Lp.toLp_coeFn] using
      (Lp.edist_toLp_toLp (u : B → ℂ) f (Lp.memLp u) hf).trans_le hdist
  exact edist_lt_ofReal.mp (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)))

set_option maxHeartbeats 400000 in
theorem glueByClopenImages [NormalSpace B]
    (e : I → A → B) (he : ∀ i, IsOpenEmbedding (e i))
    (hclosed : ∀ i, IsClosed (range (e i)))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hcover : ∀ z : B, ∃ i, z ∈ range (e i))
    (κ : I → Type u) (b : ∀ i, HilbertBasis (κ i) ℂ (Lp ℂ 2 (μ.comap (e i))))
    (hrep : ∀ i j, ∃ f : C(A, ℂ), HasCompactSupport f ∧
      (b i j : A → ℂ) =ᵐ[μ.comap (e i)] f) :
    ∃ (ι : Type u) (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ)),
      ∀ i, ∃ f : C(B, ℂ), HasCompactSupport f ∧ (basis i : B → ℂ) =ᵐ[μ] f := by
  classical
  let L (i : I) : Lp ℂ 2 (μ.comap (e i)) →ₗᵢ[ℂ] Lp ℂ 2 μ := zeroExtendLp (he i).measurableEmbedding μ
  let w (j : Σ i, κ i) := L j.1 (b j.1 j.2)
  have hw : Orthonormal ℂ w := by
    constructor
    · rintro ⟨i, j⟩
      change ‖L i (b i j)‖ = 1
      rw [LinearIsometry.norm_map]
      exact (b i).orthonormal.1 j
    · rintro ⟨i, j⟩ ⟨k, l⟩ hne
      by_cases hik : i = k
      · subst k
        change ⟪L i (b i j), L i (b i l)⟫_ℂ = 0
        rw [LinearIsometry.inner_map_map]
        exact (b i).orthonormal.2 (fun hjl => hne (by cases hjl; rfl))
      · exact zeroExtendLp_inner_of_disjoint (he i).measurableEmbedding μ
          (he k).measurableEmbedding (hdisj hik) (b i j) (b k l)
  let S : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (range w)
  have hLp (i : I) (u : Lp ℂ 2 (μ.comap (e i))) : L i u ∈ S.topologicalClosure :=
    denseBasis_maps_into_closure (L i) (b i) S
      (fun j => Submodule.subset_span (mem_range_self (f := w) ⟨i, j⟩)) u
  have hS : S.topologicalClosure = ⊤ := by
    apply topologicalClosure_eq_top_of_compactSupport μ S
    intro f hc hf
    obtain ⟨s, hp, hsum⟩ := compactSupport_piecewise_zeroExtend μ e he hdisj hcover f hc hf
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ => hLp i ((hp i).toLp (f ∘ e i))
  refine ⟨Σ i, κ i, HilbertBasis.mk hw hS.ge, ?_⟩
  rintro ⟨i, j⟩
  obtain ⟨f, hf, hrepr⟩ := hrep i j
  refine ⟨⟨Function.extend (e i) (f : A → ℂ) 0,
    extendZero_continuous (he i) (hclosed i) f.continuous⟩,
    extendZero_compact (he i) hf, ?_⟩
  rw [HilbertBasis.coe_mk]
  exact (zeroExtendLp_coe (he i).measurableEmbedding μ (b i j)).trans
    (extendZero_ae (he i).measurableEmbedding μ hrepr)

end GluePieces

section GroupGluing

universe u

private theorem normalOfOpenPartition {X Y J : Type*}
    [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y]
    (e : J → X → Y) (he : ∀ j, IsOpenEmbedding (e j))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hc : ∀ y : Y, ∃ i, y ∈ range (e i)) : NormalSpace Y := by
  classical
  refine ⟨?_⟩
  intro s t hs ht hst
  choose U V hU hV hsU htV hUV using fun i =>
    normal_separation (hs.preimage (he i).continuous) (ht.preimage (he i).continuous)
      (hst.preimage (e i))
  refine ⟨⋃ i, e i '' U i, ⋃ i, e i '' V i,
    isOpen_iUnion (fun i => (he i).isOpenMap _ (hU i)),
    isOpen_iUnion (fun i => (he i).isOpenMap _ (hV i)), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, a, rfl⟩ := hc z
    exact mem_iUnion.mpr ⟨i, ⟨a, hsU i hz, rfl⟩⟩
  · intro z hz
    obtain ⟨i, a, rfl⟩ := hc z
    exact mem_iUnion.mpr ⟨i, ⟨a, htV i hz, rfl⟩⟩
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.mp hz
    obtain ⟨j, b, hb, heq⟩ := mem_iUnion.mp hz'
    by_cases h : i = j
    · subst j
      have hab := (he i).injective heq
      subst b
      exact Set.disjoint_left.mp (hUV i) ha hb
    · exact Set.disjoint_left.mp (hd h) ⟨a, rfl⟩ ⟨b, heq⟩


/-- An orthonormal basis available on every σ-compact group yields one on any
locally compact group by extending bases on the disjoint open cosets. -/
theorem glue_sigmaCompact
    (aux : ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      [SigmaCompactSpace G]
      (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [μ.Regular],
      ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)),
        ∀ i, ∃ f : C(G, ℂ), HasCompactSupport f ∧ (b i : G → ℂ) =ᵐ[μ] f) :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [μ.Regular],
      ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)),
        ∀ i, ∃ f : C(G, ℂ), HasCompactSupport f ∧ (b i : G → ℂ) =ᵐ[μ] f := by
  classical
  intro G _ _ _ _ _ _ _ μ _ _ _
  obtain ⟨H, hH, hSigma⟩ := existsOpenSigmaCompactSubgroup G
  let : SigmaCompactSpace H := hSigma
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let q (x : G) : G ⧸ H := QuotientGroup.mk x
  let rep (i : G ⧸ H) : G := Quotient.out i
  have hrep (i : G ⧸ H) : q (rep i) = i := Quotient.out_eq' i
  let e (i : G ⧸ H) (a : H) := rep i * (a : G)
  have hsub : IsOpenEmbedding (Subtype.val : H → G) := hH.isOpenEmbedding_subtypeVal
  have he (i : G ⧸ H) : IsOpenEmbedding (e i) :=
    (Homeomorph.mulLeft (rep i)).isOpenEmbedding.comp hsub
  have hr (i : G ⧸ H) : range (e i) = q ⁻¹' {i} := by
    ext z
    change (∃ a : H, rep i * (a : G) = z) ↔ q z = i
    constructor
    · rintro ⟨a, rfl⟩
      exact (QuotientGroup.mk_mul_of_mem (rep i) a.property).trans (hrep i)
    · intro hz
      have ha : (rep i)⁻¹ * z ∈ H :=
        QuotientGroup.eq.mp ((hrep i).trans hz.symm)
      exact ⟨⟨_, ha⟩, mul_inv_cancel_left _ _⟩
  have hc (i : G ⧸ H) : IsClosed (range (e i)) := by
    have heq : range (e i) = Homeomorph.mulLeft (rep i) '' (H : Set G) := by
      ext z
      constructor
      · rintro ⟨a, h⟩
        exact ⟨a, a.property, h⟩
      · rintro ⟨a, ha, h⟩
        exact ⟨⟨a, ha⟩, h⟩
    rw [heq]
    exact (Homeomorph.mulLeft (rep i)).isClosedMap _ (H.isClosed_of_isOpen hH)
  have hdisj : Pairwise fun i j : G ⧸ H => Disjoint (range (e i)) (range (e j)) := by
    intro i j hij
    rw [hr, hr]
    exact (disjoint_singleton.mpr hij).preimage q
  have hcover (z : G) : ∃ i, z ∈ range (e i) := by
    refine ⟨q z, ?_⟩
    rw [hr]
    rfl
  let ν := μ.comap (Subtype.val : H → G)
  let : ν.IsMulLeftInvariant := Measure.IsMulLeftInvariant.comap μ
    (f := H.subtype) hsub.measurableEmbedding
  let : ν.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap μ hsub
  let : ν.Regular := Measure.Regular.comap' μ hsub
  have hν (i : G ⧸ H) : μ.comap (e i) = ν := by
    ext s hs
    rw [(he i).measurableEmbedding.comap_apply, hsub.measurableEmbedding.comap_apply]
    change μ ((fun a : H => rep i * (a : G)) '' s) = μ ((Subtype.val : H → G) '' s)
    rw [← image_image]
    have hpre : ((fun a : G => (rep i)⁻¹ * a) ⁻¹' ((Subtype.val : H → G) '' s)) =
        (fun a : G => rep i * a) '' ((Subtype.val : H → G) '' s) := by
      ext a
      constructor
      · intro ha
        exact ⟨_, ha, mul_inv_cancel_left _ _⟩
      · rintro ⟨a, ha, rfl⟩
        simpa only [mem_preimage, inv_mul_cancel_left] using ha
    rw [← hpre, measure_preimage_mul]
  have hb : ∀ i : G ⧸ H, ∃ (κ : Type u) (b : HilbertBasis κ ℂ (Lp ℂ 2 (μ.comap (e i)))),
      ∀ j, ∃ f : C(H, ℂ), HasCompactSupport f ∧ (b j : H → ℂ) =ᵐ[μ.comap (e i)] f := by
    intro i
    rw [hν i]
    exact aux H ν
  choose κ b hb using hb
  let : NormalSpace G := normalOfOpenPartition e he hdisj hcover
  exact glueByClopenImages μ e he hc hdisj hcover κ b hb

end GroupGluing

end MO406658

end

section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped Pointwise

namespace MO406658

/-- Continuous functions invariant by the left action of a compact subgroup factor through
the right-coset quotient. In a second-countable quotient their pullbacks lie in a closed
separable Hilbert subspace. -/
theorem separable_quotient_lift {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (N : Subgroup G) (hN : IsCompact (N : Set G))
    [SecondCountableTopology (G ⧸ N)] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] :
    ∃ F : Submodule ℂ (Lp ℂ 2 μ), IsClosed (F : Set (Lp ℂ 2 μ)) ∧ SeparableSpace F ∧
      ∀ (x : Lp ℂ 2 μ) (f : C(G, ℂ)), (x : G → ℂ) =ᵐ[μ] f →
        (∀ n ∈ N, ∀ g, f (n * g) = f g) → x ∈ F := by
  classical
  let Q := G ⧸ N
  let : IsClosed (N : Set G) := hN.isClosed
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let π : G → Q := QuotientGroup.mk
  let q : G → Q := π ∘ Inv.inv
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hq : Continuous q := hπ.comp continuous_inv
  let ν : Measure Q := Measure.map q μ
  have hmp : MeasurePreserving q μ ν := ⟨hq.measurable, rfl⟩
  let cover : ℕ → Set Q := fun n => π '' compactCovering G n
  have hcover (n : ℕ) : IsCompact (cover n) := (isCompact_compactCovering G n).image hπ
  have hpre (n : ℕ) : IsCompact (q ⁻¹' cover n) := by
    change IsCompact (Inv.inv ⁻¹' ((QuotientGroup.mk : G → G ⧸ N) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ N) '' compactCovering G n)))
    rw [QuotientGroup.preimage_image_mk_eq_mul]
    exact ((isCompact_compactCovering G n).mul hN).inv
  have hfull : ⋃ n, cover n = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨g, rfl⟩ : ∃ g : G, π g = x := QuotientGroup.mk_surjective x
    have hg : g ∈ ⋃ n, compactCovering G n := by rw [iUnion_compactCovering]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hg
    exact mem_iUnion.mpr ⟨n, mem_image_of_mem π hn⟩
  let : SigmaFinite ν := ⟨⟨{
    set := cover
    set_mem := fun _ => trivial
    finite := fun n => by
      rw [show ν = Measure.map q μ from rfl, Measure.map_apply hq.measurable (hcover n).measurableSet]
      exact (hpre n).measure_lt_top
    spanning := hfull }⟩⟩
  let : SecondCountableTopology Q := inferInstance
  let : MeasurableSpace.CountablyGenerated Q := inferInstance
  let : MeasureTheory.IsSeparable ν := isSeparable_of_sigmaFinite ν
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp ℂ 2 ν) := inferInstance
  let liftLp : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ (p := 2) ℂ q hmp
  let F := liftLp.toLinearMap.range
  have hclosed : IsClosed (F : Set (Lp ℂ 2 μ)) := liftLp.isometry.isClosedEmbedding.isClosed_range
  have hsep : SeparableSpace F := by
    exact (liftLp.toLinearMap.surjective_rangeRestrict.denseRange).separableSpace
      (liftLp.continuous.subtype_mk _)
  refine ⟨F, hclosed, hsep, ?_⟩
  intro x f hxf hleft
  let fQ : Q → ℂ := Quotient.lift (fun g : G => f g⁻¹) (by
    intro a b hab
    have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
    have hinv : b⁻¹ * a ∈ N := by simpa using N.inv_mem hmem
    have hs := hleft (b⁻¹ * a) hinv a⁻¹
    simpa [mul_assoc] using hs.symm)
  have hπf : fQ ∘ π = fun g => f g⁻¹ := rfl
  have hfQ : Continuous fQ := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    (hπf.symm ▸ f.continuous.comp continuous_inv)
  have hfq : fQ ∘ q = (f : G → ℂ) := by
    funext g
    change f ((g⁻¹)⁻¹) = f g
    rw [inv_inv]
  have hfMem : MemLp (f : G → ℂ) 2 μ := (Lp.memLp x).ae_eq hxf
  have hfQMem : MemLp fQ 2 ν := by
    refine (memLp_map_measure_iff hfQ.measurable.aestronglyMeasurable hq.measurable.aemeasurable).mpr ?_
    rw [hfq]
    exact hfMem
  refine ⟨hfQMem.toLp fQ, ?_⟩
  apply Lp.ext
  change (Lp.compMeasurePreserving q hmp (hfQMem.toLp fQ) : G → ℂ) =ᵐ[μ] x
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  have hLift := hmp.quasiMeasurePreserving.ae_eq_comp (hfQMem.coeFn_toLp)
  rw [← hfq] at hxf
  exact hLift.trans hxf.symm

end MO406658

end

section

open Filter Set MeasureTheory TopologicalSpace
open scoped Pointwise

namespace MO406658

/-- A continuous family with common compact support can be integrated in `Lp` using
the space of continuous functions on that compact support. -/
theorem compact_family_average {K G : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure K) [IsFiniteMeasure ν] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (S : Set G) (hS : IsCompact S) (F : C(K × G, ℂ))
    (hSzero : ∀ k x, x ∉ S → F (k, x) = 0)
    (v : K → Lp ℂ 2 μ) (hv : ∀ k, (v k : G → ℂ) =ᵐ[μ] fun x => F (k, x)) :
    ∃ g : C(G, ℂ), HasCompactSupport g ∧
      ((∫ k, v k ∂ν : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] g := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let i : S → G := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hS.measurableSet
  have hir : range i = S := Subtype.range_coe
  let μS := μ.comap i
  let : IsFiniteMeasure μS := ⟨by
    change μ.comap i univ < ⊤
    rw [Measure.comap_apply i hi.injective hi.measurableSet_image' μ MeasurableSet.univ,
      image_univ, hir]
    exact hS.measure_lt_top⟩
  let Z := zeroExtendLp hi μ
  let J : C(S, ℂ) →L[ℂ] Lp ℂ 2 μ :=
    Z.toContinuousLinearMap.comp (ContinuousMap.toLp 2 μS ℂ)
  let FS : C(K × S, ℂ) := ⟨fun p => F (p.1, i p.2),
    F.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let h : K → C(S, ℂ) := FS.curry
  have hh : Continuous h := FS.curry.continuous
  have hint : Integrable h ν :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ (u : C(S, ℂ)) : (J u : G → ℂ) =ᵐ[μ] Function.extend i u 0 := by
    exact (zeroExtendLp_coe hi μ (ContinuousMap.toLp 2 μS ℂ u)).trans
      (extendZero_ae hi μ (ContinuousMap.coeFn_toLp μS u))
  have hpoint (k : K) : J (h k) = v k := by
    apply Lp.ext
    refine (hJ (h k)).trans (Filter.EventuallyEq.trans (Eventually.of_forall ?_) (hv k).symm)
    intro x
    by_cases hx : x ∈ range i
    · obtain ⟨a, rfl⟩ := hx
      exact hi.injective.extend_apply _ _ a
    · rw [Function.extend_apply' _ _ _ hx]
      exact (hSzero k x (hir ▸ hx)).symm
  let F' : C(G × K, ℂ) := ⟨fun p => F p.swap, F.continuous.comp continuous_swap⟩
  let I : C(K, ℂ) →L[ℂ] ℂ := (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 ν ℂ)
  let g : C(G, ℂ) := ⟨fun x => I (F'.curry x), I.continuous.comp F'.curry.continuous⟩
  have hg (x : G) : g x = ∫ k, F (k, x) ∂ν := by
    change L1.integralCLM' ℂ (ContinuousMap.toLp 1 ν ℂ (F'.curry x)) = _
    rw [← L1.integral_eq', L1.integral_eq_integral]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp ν (F'.curry x))
  have hgz (x : G) (hx : x ∉ S) : g x = 0 := by
    simp [hg, hSzero _ _ hx]
  refine ⟨g, HasCompactSupport.intro' hS hS.isClosed hgz, ?_⟩
  rw [show v = J ∘ h from funext fun k => (hpoint k).symm]
  simp only [Function.comp_def, J.integral_comp_comm hint]
  refine (hJ (∫ k, h k ∂ν)).trans (Eventually.of_forall ?_)
  intro x
  by_cases hx : x ∈ range i
  · obtain ⟨a, rfl⟩ := hx
    rw [hi.injective.extend_apply, hg]
    exact ((ContinuousMap.evalCLM ℂ a).integral_comp_comm hint).symm
  · rw [Function.extend_apply' _ _ _ hx, hgz x (hir ▸ hx)]
    rfl

/-- Weighted left translates of one compactly supported representative remain
compactly supported after Haar averaging over a compact subgroup. -/
theorem weighted_average {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : C(G, ℂ)) (hf : HasCompactSupport f) (c : C(K, ℂ))
    (v : K → Lp ℂ 2 μ)
    (hv : ∀ k, (v k : G → ℂ) =ᵐ[μ] fun x => f ((k : G)⁻¹ * x)) :
    ∃ g : C(G, ℂ), HasCompactSupport g ∧
      ((∫ k, c k • v k ∂ν : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] g := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := (K : Set G) * tsupport f
  let F : C(K × G, ℂ) := ⟨fun p => c p.1 * f ((p.1 : G)⁻¹ * p.2),
    (c.continuous.comp continuous_fst).mul (f.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd))⟩
  refine compact_family_average ν μ S (hK.mul hf) F ?_ (fun k => c k • v k) ?_
  · intro k x hx
    change c k * f ((k : G)⁻¹ * x) = 0
    have hn : (k : G)⁻¹ * x ∉ tsupport f := by
      intro h
      exact hx ⟨k, k.prop, (k : G)⁻¹ * x, h, by simp⟩
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  · intro k
    filter_upwards [Lp.coeFn_smul (c k) (v k), hv k] with x h₁ h₂
    change _ = c k * f ((k : G)⁻¹ * x)
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

end MO406658

end

section

open Set TopologicalSpace
open scoped InnerProductSpace

namespace MO406658

universe u

/-- When the closures of the sectors of a dense family are separable and pairwise
orthogonal, Gram–Schmidt within each sector gives a basis in the original subspace. -/
theorem basis_by_orthogonal_sectors {ι κ H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ι → Submodule ℂ H) (key : ι → κ) (D : Submodule ℂ H)
    (hD : ∀ i, P i ≤ D) (horth : ∀ i j, key i ≠ key j → P i ⟂ P j)
    (hdense : Dense ((⨆ i, P i : Submodule ℂ H) : Set H))
    (hsep : ∀ i, ∃ F : Submodule ℂ H, IsClosed (F : Set H) ∧ SeparableSpace F ∧
      ∀ j, key j = key i → P j ≤ F) :
    ∃ (β : Type u) (b : HilbertBasis β ℂ H), ∀ i, b i ∈ D := by
  classical
  let Q := range key
  let U (q : Q) := ⨆ i : {i : ι // key i = q.val}, P i.val
  let V (q : Q) := (U q).topologicalClosure
  have hUD (q : Q) : U q ≤ D := iSup_le (fun i => hD i.val)
  have hVclosed (q : Q) : IsClosed (V q : Set H) := (U q).isClosed_topologicalClosure
  let : ∀ q, CompleteSpace (V q) := fun q => (hVclosed q).completeSpace_coe
  have hVsep (q : Q) : SeparableSpace (V q) := by
    obtain ⟨i, hi⟩ := q.prop
    obtain ⟨F, hFc, hFs, hF⟩ := hsep i
    have hle : V q ≤ F := (U q).topologicalClosure_minimal
      (iSup_le (fun j => hF j.val (j.prop.trans hi.symm))) hFc
    let : SeparableSpace F := hFs
    let : SecondCountableTopology (V q) :=
      (Topology.IsEmbedding.inclusion (show (V q : Set H) ⊆ F from hle)).secondCountableTopology
    infer_instance
  have hVorth : Pairwise (fun q r => V q ⟂ V r) := by
    intro q r hqr
    have hU : U q ⟂ U r := by
      simp only [U, Submodule.isOrtho_iSup_left, Submodule.isOrtho_iSup_right]
      intro i j
      exact horth j.val i.val (fun hij => hqr (Subtype.ext (j.prop.symm.trans (hij.trans i.prop))))
    rw [Submodule.isOrtho_iff_le] at hU ⊢
    change (U q).topologicalClosure ≤ (U r).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure]
    exact (U q).topologicalClosure_minimal hU (U r).isClosed_orthogonal
  have hVdense : Dense ((⨆ q, V q : Submodule ℂ H) : Set H) := by
    apply hdense.mono
    show (⨆ i, P i : Submodule ℂ H) ≤ ⨆ q, V q
    apply iSup_le
    intro i
    let q : Q := ⟨key i, mem_range_self i⟩
    exact (le_iSup (fun j : {j : ι // key j = q.val} => P j.val) ⟨i, rfl⟩).trans
      (((U q).le_topologicalClosure).trans (le_iSup V q))
  let W (q : Q) := (U q).comap (V q).subtype
  have hWdense (q : Q) : Dense (W q : Set (V q)) := by
    intro x
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change (x : H) ∈ closure ((Subtype.val : V q → H) '' (W q : Set (V q)))
    have himage : (Subtype.val : V q → H) '' (W q : Set (V q)) = (U q : Set H) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hy
        exact ⟨⟨y, (U q).le_topologicalClosure hy⟩, hy, rfl⟩
    rw [himage]
    exact x.prop
  have hBasis (q : Q) : ∃ (β : Type) (b : HilbertBasis β ℂ (V q)), ∀ i, b i ∈ W q := by
    let : SeparableSpace (V q) := hVsep q
    exact basisInDenseSubspace (W q) (hWdense q)
  choose β b hb using hBasis
  obtain ⟨B, hB⟩ := basis_iSup V hVorth hVdense β b
  refine ⟨_, B, ?_⟩
  rintro ⟨q, i⟩
  rw [hB q i]
  exact hUD q (hb q i)

end MO406658

end

section

open Set MeasureTheory
open scoped InnerProductSpace

namespace MO406658

section CompactRepresentation

variable {K H : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Averaging a rank-one operator over the compact group gives a compact
self-adjoint operator that commutes with the representation. -/
theorem exists_rank_average (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsOpenPosMeasure μ]
    (ρ : K →* H ≃ₗᵢ[ℂ] H) (hρ : ∀ x : H, Continuous fun k => ρ k x)
    (D : Submodule ℂ H) (hD : ∀ (c : K → ℂ), Continuous c → ∀ v ∈ D,
      (∫ k, c k • ρ k v ∂μ) ∈ D)
    (v : H) (hv : v ∈ D) :
    ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ T.IsSymmetric ∧
      (∀ k x, T (ρ k x) = ρ k (T x)) ∧ (∀ x, T x ∈ D) ∧
      ∀ x, ⟪v,x⟫_ℂ ≠ 0 → T x ≠ 0 := by
  let R (k : K) : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (ρ k v) (ρ k v)
  have hR : Continuous R := by
    simp only [R, InnerProductSpace.rankOne_def]
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp (hρ v))).clm_apply (hρ v)
  have hRi : Integrable R μ := hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T : H →L[ℂ] H := ∫ k, R k ∂μ
  have hTapply (x : H) : T x = ∫ k, R k x ∂μ := by
    exact ((ContinuousLinearMap.apply ℂ H x).integral_comp_comm hRi).symm
  have hTr (x y : H) : ⟪x, T y⟫_ℂ = ∫ k, ⟪x,R k y⟫_ℂ ∂μ := by
    rw [hTapply]
    exact ((innerSL ℂ x).integral_comp_comm ((ContinuousLinearMap.apply ℂ H y).integrable_comp hRi)).symm
  have hcT : IsCompactOperator T := by
    let C := compactOperator (RingHom.id ℂ) H H
    have closed : IsClosed (C : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
    let : CompleteSpace C := closed.completeSpace_coe
    have comp (k : K) : R k ∈ C := by
      change IsCompactOperator (R k)
      simp only [R, InnerProductSpace.rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (ρ k v))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (ρ k v))
    let F (k : K) : C := ⟨R k, comp k⟩
    have hF : Continuous F := hR.subtype_mk _
    have hFi : Integrable F μ :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have z : C.subtypeL (∫ k, F k ∂μ) = T := (C.subtypeL.integral_comp_comm hFi).symm
    change T ∈ C
    rw [← z]
    exact (∫ k, F k ∂μ).prop
  have hsT : T.IsSymmetric := by
    intro x y
    calc
      ⟪T x,y⟫_ℂ = star ⟪y,T x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = star (∫ k, ⟪y,R k x⟫_ℂ ∂μ) := by rw [hTr]
      _ = ∫ k, star ⟪y,R k x⟫_ℂ ∂μ := integral_conj.symm
      _ = ∫ k, ⟪x,R k y⟫_ℂ ∂μ := by
        congr 1
        ext k
        dsimp only [R]
        simp only [InnerProductSpace.inner_right_rankOne_apply, star_mul]
        change (starRingEnd ℂ) ⟪ρ k v,x⟫_ℂ * (starRingEnd ℂ) ⟪y,ρ k v⟫_ℂ = _
        rw [inner_conj_symm,inner_conj_symm]
      _ = ⟪x,T y⟫_ℂ := (hTr _ _).symm
  have hnT (x : H) (hx : ⟪v,x⟫_ℂ ≠ 0) : T x ≠ 0 := by
    intro hz
    let f (k : K) := ‖⟪ρ k v,x⟫_ℂ‖ ^ 2
    have hf : Continuous f := ((hρ v).inner continuous_const).norm.pow _
    have hfi : Integrable f μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpos : 0 < ∫ k, f k ∂μ := by
      apply integral_pos_of_integrable_nonneg_nonzero (x := 1) hf hfi (fun _ => sq_nonneg _)
      simpa [f] using hx
    have hpoint (k : K) : ⟪x,R k x⟫_ℂ = (f k : ℂ) := by
      dsimp only [R,f]
      rw [InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm, mul_comm]
      exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq])
    have h := hTr x x
    rw [hz] at h
    rw [inner_zero_right] at h
    have heq : (∫ k, ⟪x,R k x⟫_ℂ ∂μ) = ((∫ k, f k ∂μ : ℝ) : ℂ) :=
      (integral_congr_ae (Filter.Eventually.of_forall hpoint)).trans integral_ofReal
    rw [heq] at h
    exact hpos.ne' (Complex.ofReal_eq_zero.mp h.symm)
  have hcomm (g : K) (x : H) : T (ρ g x) = ρ g (T x) := by
    rw [hTapply, hTapply]
    refine (integral_mul_left_eq_self (fun k => R k (ρ g x)) g).symm.trans ?_
    have eq (k : K) : R (g*k) (ρ g x) = ρ g (R k x) := by
      have ev (w : H) : ρ (g*k) w = ρ g (ρ k w) := by rw [map_mul]; rfl
      simp only [R, ev, InnerProductSpace.rankOne_apply,
        LinearIsometryEquiv.inner_map_map, map_smul]
    simp_rw [eq]
    exact (ρ g).toLinearIsometry.integral_comp_comm _
  exact ⟨T,hcT,hsT,hcomm,fun x => hTapply x ▸
    hD (fun k => ⟪ρ k v,x⟫_ℂ) ((hρ v).inner continuous_const) v hv,hnT⟩

end CompactRepresentation

end MO406658

end

section

open Set Submodule
open scoped InnerProductSpace

namespace MO406658

section Pieces
variable {K H : Type*} [Group K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Invariant (ρ : K →* H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H) : Prop :=
  ∀ k x, x ∈ S → ρ k x ∈ S

def IrreduciblePiece (ρ : K →* H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H) : Prop :=
  S ≠ ⊥ ∧ FiniteDimensional ℂ S ∧ Invariant ρ S ∧
    ∀ T : Submodule ℂ H, T ≤ S → Invariant ρ T → T = ⊥ ∨ T = S

def kernelOn (ρ : K →* H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H) : Subgroup K where
  carrier := {k | ∀ x ∈ S, ρ k x = x}
  one_mem' := by intro x _; rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb x hx
    rw [map_mul]
    change ρ a (ρ b x) = x
    rw [hb x hx,ha x hx]
  inv_mem' := by
    intro a ha x hx
    have hh := congrArg (ρ a⁻¹) (ha x hx)
    have eq : ρ a⁻¹ (ρ a x) = x := by
      change (ρ a⁻¹ * ρ a) x = x
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    exact hh.symm.trans eq

private lemma action_inv_apply (ρ : K →* H ≃ₗᵢ[ℂ] H) (k : K) (x : H) :
    ρ k (ρ k⁻¹ x) = x := by
  change (ρ k * ρ k⁻¹) x = x
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

theorem Invariant.orthogonal {ρ : K →* H ≃ₗᵢ[ℂ] H} {S : Submodule ℂ H}
    (hS : Invariant ρ S) : Invariant ρ Sᗮ := by
  intro k x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hh := hx (ρ k⁻¹ y) (hS k⁻¹ y hy)
  have eq := (ρ k).inner_map_map (ρ k⁻¹ y) x
  rwa [action_inv_apply,hh] at eq

theorem Invariant.inf {ρ : K →* H ≃ₗᵢ[ℂ] H} {S T : Submodule ℂ H}
    (hS : Invariant ρ S) (hT : Invariant ρ T) : Invariant ρ (S ⊓ T) :=
  fun k x hx => ⟨hS k x hx.1,hT k x hx.2⟩

private theorem projection_intertwines {ρ : K →* H ≃ₗᵢ[ℂ] H} {S : Submodule ℂ H}
    [S.HasOrthogonalProjection] (hS : Invariant ρ S) (k : K) (x : H) :
    S.starProjection (ρ k x) = ρ k (S.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact hS k _ (S.orthogonalProjectionOnto x).prop
  · rw [← map_sub]
    exact hS.orthogonal k _ (Submodule.sub_starProjection_mem_orthogonal _)

theorem piece_orthogonal_of_ne_kernel (ρ : K →* H ≃ₗᵢ[ℂ] H)
    {S T : Submodule ℂ H} (hS : IrreduciblePiece ρ S) (hT : IrreduciblePiece ρ T)
    (hne : kernelOn ρ S ≠ kernelOn ρ T) : S ⟂ T := by
  let : FiniteDimensional ℂ T := hT.2.1
  let P := T.starProjection
  let I := S.map P.toLinearMap
  let J := S ⊓ P.toLinearMap.ker
  have hI_le : I ≤ T := by
    rintro x ⟨y,_,rfl⟩
    exact (T.orthogonalProjectionOnto _).prop
  have hI : Invariant ρ I := by
    rintro k _ ⟨y,hy,rfl⟩
    refine ⟨ρ k y,hS.2.2.1 k y hy,?_⟩
    exact projection_intertwines hT.2.2.1 k y
  have hJ : Invariant ρ J := by
    intro k x hx
    refine ⟨hS.2.2.1 k x hx.1,?_⟩
    have eq : P x = 0 := hx.2
    change P (ρ k x) = 0
    rw [projection_intertwines hT.2.2.1,eq,map_zero]
  rcases hT.2.2.2 I hI_le hI with hi|hi
  · apply Submodule.isOrtho_iff_le.mpr
    intro x hx
    have hPx : P x ∈ I := ⟨x,hx,rfl⟩
    rw [hi,Submodule.mem_bot] at hPx
    have horth := T.sub_starProjection_mem_orthogonal x
    rwa [show T.starProjection x = 0 from hPx,sub_zero] at horth
  exfalso
  apply hne
  have hj : J = ⊥ := by
    rcases hS.2.2.2 J inf_le_left hJ with hj|hj
    · exact hj
    exfalso
    apply hT.1
    rw [← hi,Submodule.eq_bot_iff]
    rintro y ⟨x,hx,rfl⟩
    have hJx : x ∈ J := hj ▸ hx
    exact hJx.2
  ext k
  change (∀ x ∈ S, ρ k x = x) ↔ (∀ x ∈ T, ρ k x = x)
  constructor
  · intro h x hx
    have : x ∈ I := hi.symm ▸ hx
    obtain ⟨y,hy,rfl⟩ := this
    change ρ k (T.starProjection y) = T.starProjection y
    rw [← projection_intertwines hT.2.2.1,h y hy]
  · intro h x hx
    have hdiff : ρ k x-x ∈ J := by
      refine ⟨S.sub_mem (hS.2.2.1 k x hx) hx,?_⟩
      change P (ρ k x-x) = 0
      have hPx : T.starProjection x ∈ T := (T.orthogonalProjectionOnto x).prop
      rw [map_sub, projection_intertwines hT.2.2.1, h _ hPx]
      exact sub_self _
    rw [hj,Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff

theorem finite_le_pieceSup (ρ : K →* H ≃ₗᵢ[ℂ] H) (D S : Submodule ℂ H)
    [FiniteDimensional ℂ S] (hSD : S ≤ D) (hS : Invariant ρ S) :
    S ≤ ⨆ T : {T : Submodule ℂ H // IrreduciblePiece ρ T ∧ T ≤ D}, T.val := by
  let W := ⨆ T : {T : Submodule ℂ H // IrreduciblePiece ρ T ∧ T ≤ D}, T.val
  change S ≤ W
  have main : ∀ n (U : Submodule ℂ H), FiniteDimensional ℂ U →
      Module.finrank ℂ U = n → U ≤ D → Invariant ρ U → U ≤ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hfin hd hUD hU
      let : FiniteDimensional ℂ U := hfin
      by_cases hzero : U = ⊥
      · exact hzero.le.trans bot_le
      by_cases hmin : ∀ T : Submodule ℂ H, T ≤ U → Invariant ρ T → T = ⊥ ∨ T = U
      · let U' : {T : Submodule ℂ H // IrreduciblePiece ρ T ∧ T ≤ D} :=
          ⟨U, ⟨hzero,hfin,hU,hmin⟩, hUD⟩
        exact le_iSup (fun T : {T : Submodule ℂ H // IrreduciblePiece ρ T ∧ T ≤ D} => T.val) U'
      push Not at hmin
      obtain ⟨T,hTU,hT,hT0,hTne⟩ := hmin
      let V := U ⊓ Tᗮ
      have hVU : V ≤ U := inf_le_left
      let : FiniteDimensional ℂ T := FiniteDimensional.of_injective
        (Submodule.inclusion hTU) (Submodule.inclusion_injective _)
      let : FiniteDimensional ℂ V := FiniteDimensional.of_injective
        (Submodule.inclusion hVU) (Submodule.inclusion_injective _)
      have hVne : V ≠ U := by
        intro e
        have hsub : T ≤ Tᗮ := hTU.trans (show U ≤ Tᗮ from e ▸ (inf_le_right : V ≤ Tᗮ))
        have hle : T ≤ T ⊓ Tᗮ := le_inf le_rfl hsub
        rw [T.inf_orthogonal_eq_bot] at hle
        exact hT0 (eq_bot_iff.mpr hle)
      have ltT := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hTU hTne)
      have ltV := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hVU hVne)
      have hTW := ih _ (hd ▸ ltT) T inferInstance rfl (hTU.trans hUD) hT
      have hVW := ih _ (hd ▸ ltV) V inferInstance rfl (hVU.trans hUD) (hU.inf hT.orthogonal)
      have split : T ⊔ V = U := by
        simpa only [V,inf_comm] using Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hTU
      rw [← split]
      exact sup_le hTW hVW
  exact main _ S inferInstance rfl hSD hS

end Pieces

end MO406658

end

section

open Set
open scoped InnerProductSpace

namespace MO406658

/-- The ranges of separating compact symmetric operators are controlled by their
nonzero eigenspaces. Finite-dimensional invariant subspaces from these operators
therefore already span densely. -/
theorem dense_of_rank_averages {K H : Type*} [Group K] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : K →* H ≃ₗᵢ[ℂ] H) (D W : Submodule ℂ H) (hDense : Dense (D : Set H))
    (hRank : ∀ v ∈ D, ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ T.IsSymmetric ∧
      (∀ k x, T (ρ k x) = ρ k (T x)) ∧ (∀ x, T x ∈ D) ∧
      ∀ x, ⟪v, x⟫_ℂ ≠ 0 → T x ≠ 0)
    (hFinite : ∀ (S : Submodule ℂ H), FiniteDimensional ℂ S → S ≤ D →
      (∀ k x, x ∈ S → ρ k x ∈ S) → S ≤ W) :
    Dense (W : Set H) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have hbot : Wᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply hDense.eq_zero_of_inner_right ℂ
    intro v hv
    by_contra hne
    obtain ⟨T, hcompact, hsymm, hcomm, hD, hnonzero⟩ := hRank v hv
    have hTx : T x ≠ 0 := hnonzero x hne
    let E (c : ℂ) := Module.End.eigenspace T.toLinearMap c
    have horth (c : ℂ) (y : H) (hy : y ∈ E c) : ⟪y, T x⟫_ℂ = 0 := by
      have hyc : T y = c • y := Module.End.mem_eigenspace_iff.mp hy
      have heq : ⟪T y, x⟫_ℂ = ⟪y, T x⟫_ℂ := hsymm y x
      rw [← heq, hyc]
      by_cases hc : c = 0
      · simp [hc]
      have hEW : E c ≤ W := by
        apply hFinite (E c) (ContinuousLinearMap.finite_dimensional_eigenspace hcompact c hc)
        · intro z hz
          have hz' : T z = c • z := Module.End.mem_eigenspace_iff.mp hz
          exact (D.smul_mem_iff hc).mp (hz' ▸ hD z)
        · intro k z hz
          have hz' : T z = c • z := Module.End.mem_eigenspace_iff.mp hz
          apply Module.End.mem_eigenspace_iff.mpr
          change T (ρ k z) = c • ρ k z
          rw [hcomm, hz', map_smul]
      rw [inner_smul_left, Submodule.inner_right_of_mem_orthogonal (hEW hy) hx, mul_zero]
    have hord : (⨆ c, E c) ⟂ (Submodule.span ℂ {T x}) := by
      apply Submodule.isOrtho_iSup_left.mpr
      intro c
      apply Submodule.isOrtho_iff_le.mpr
      intro y hy
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (horth c y hy)
    have hmem : T x ∈ (⨆ c, E c)ᗮ :=
      Submodule.isOrtho_iff_le.mp hord.symm (Submodule.mem_span_singleton_self _)
    have htotal : (⨆ c, E c)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcompact hsymm
    rw [htotal, Submodule.mem_bot] at hmem
    exact hTx hmem
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]

end MO406658

end

section

open Set Topology
open scoped InnerProductSpace

namespace MO406658

/-- Inside a compact subgroup, the common fixer of a finite-dimensional subspace
is closed and is a countable intersection of relatively open sets. -/
theorem relative_opens_of_finite_fixes {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (R : Subgroup K)
    (ρ : K →* H ≃ₗᵢ[ℂ] H) (hρ : ∀ x : H, Continuous fun k => ρ k x)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (hR : ∀ k : K, k ∈ R ↔ ∀ x ∈ S, ρ k x = x) :
    IsCompact ((R.map K.subtype : Subgroup G) : Set G) ∧
      ∃ U : ℕ → Set G, (∀ n, IsOpen (U n)) ∧
        (∀ n, ((R.map K.subtype : Subgroup G) : Set G) ⊆ U n) ∧
        (K : Set G) ∩ (⋂ n, U n) = ((R.map K.subtype : Subgroup G) : Set G) := by
  classical
  let b := Module.finBasis ℂ S
  let f (k : K) (i : Fin (Module.finrank ℂ S)) := ρ k (b i : H)
  let z (i : Fin (Module.finrank ℂ S)) := (b i : H)
  have hf : Continuous f := continuous_pi fun i => hρ _
  have hpre : (R : Set K) = f ⁻¹' {z} := by
    ext k
    change k ∈ R ↔ f k = z
    rw [hR]
    constructor
    · intro hk
      exact funext fun i => hk _ (b i).property
    · intro hk x hx
      have hmap : (ρ k).toLinearIsometry.toLinearMap.comp S.subtype = S.subtype := by
        apply b.ext
        intro i
        exact congrFun hk i
      exact LinearMap.congr_fun hmap ⟨x, hx⟩
  have hc : IsClosed (R : Set K) := by
    rw [hpre]
    exact isClosed_singleton.preimage hf
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc' : IsCompact (R : Set K) := hc.isCompact
  have hδ : IsGδ (R : Set K) := by
    rw [hpre]
    exact (IsClosed.isGδ isClosed_singleton).preimage hf
  obtain ⟨V, hVo, hV⟩ := hδ.eq_iInter_nat
  have hOpen (n : ℕ) : ∃ U : Set G, IsOpen U ∧ (Subtype.val : K → G) ⁻¹' U = V n :=
    isOpen_induced_iff.mp (hVo n)
  choose U hU hUV using hOpen
  refine ⟨hc'.image continuous_subtype_val, U, hU, ?_, ?_⟩
  · intro n g hg
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
    change (k : G) ∈ U n
    change k ∈ (Subtype.val : K → G) ⁻¹' U n
    rw [hUV n]
    exact mem_iInter.mp (hV ▸ hk : k ∈ ⋂ i, V i) n
  · ext g
    constructor
    · intro hg
      let k : K := ⟨g, hg.1⟩
      have hk : k ∈ R := by
        change k ∈ (R : Set K)
        rw [hV]
        apply mem_iInter.mpr
        intro n
        rw [← hUV n]
        exact mem_iInter.mp hg.2 n
      exact Subgroup.mem_map.mpr ⟨k, hk, rfl⟩
    · intro hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
      refine ⟨k.property, mem_iInter.mpr fun n => ?_⟩
      change k ∈ (Subtype.val : K → G) ⁻¹' U n
      rw [hUV n]
      exact mem_iInter.mp (hV ▸ hk : k ∈ ⋂ i, V i) n

end MO406658

end

section

open Set Filter MeasureTheory
open scoped ENNReal

namespace MO406658

section Supported

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

def compactLp (μ : Measure G) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {v | ∃ f : C(G,ℂ), HasCompactSupport f ∧ (v : G → ℂ) =ᵐ[μ] f}
  zero_mem' := ⟨0,HasCompactSupport.zero,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨f,hf,hv⟩ ⟨g,hg,hw⟩
    refine ⟨f+g,hf.add hg,?_⟩
    filter_upwards [Lp.coeFn_add v w,hv,hw] with x hx hfx hgx
    exact hx.trans (congrArg₂ (·+·) hfx hgx)
  smul_mem' := by
    rintro c v ⟨f,hf,hv⟩
    refine ⟨c • f,hf.smul_left,?_⟩
    filter_upwards [Lp.coeFn_smul c v,hv] with x hx hfx
    exact hx.trans (congrArg (c • ·) hfx)

theorem compactLp_dense [T2Space G] [LocallyCompactSpace G] [NormalSpace G] [BorelSpace G]
    (μ : Measure G) [μ.Regular] : Dense (compactLp μ : Set (Lp ℂ 2 μ)) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hε' : ENNReal.ofReal (ε / 2) ≠ 0 := by positivity
  obtain ⟨g,hg,hle,hc,hm⟩ := (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) hε'
  refine ⟨hm.toLp g,⟨⟨g,hc⟩,hg,hm.coeFn_toLp⟩,?_⟩
  have hd : edist x (hm.toLp g) ≤ ENNReal.ofReal (ε / 2) := by
    simpa only [Lp.toLp_coeFn] using
      (Lp.edist_toLp_toLp (x : G → ℂ) g (Lp.memLp x) hm).trans_le hle
  exact edist_lt_ofReal.mp (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)))
end Supported

section Translation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

noncomputable def leftLp (μ : Measure G) [μ.IsMulLeftInvariant] :
    G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun g :=
    { toFun := fun x => DomMulAct.mk g⁻¹ • x
      invFun := fun x => DomMulAct.mk g • x
      left_inv := fun x => by dsimp only; rw [smul_smul]; simp
      right_inv := fun x => by dsimp only; rw [smul_smul]; simp
      map_add' := fun x y => DomMulAct.smul_Lp_add _ _ _
      map_smul' := fun c x => smul_comm _ _ _
      norm_map' := DomMulAct.norm_smul_Lp _ }
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change DomMulAct.mk (1:G)⁻¹ • x = x; simp
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    change DomMulAct.mk (g*h)⁻¹ • x = DomMulAct.mk g⁻¹ • (DomMulAct.mk h⁻¹ • x)
    rw [smul_smul,mul_inv_rev]
    rfl

theorem leftLp_continuous [T2Space G] [LocallyCompactSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [μ.Regular] (x : Lp ℂ 2 μ) : Continuous fun g => leftLp μ g x := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

theorem leftLp_rep (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (x : Lp ℂ 2 μ) {f : G → ℂ} (hf : (x : G → ℂ) =ᵐ[μ] f) :
    (leftLp μ g x : G → ℂ) =ᵐ[μ] fun y => f (g⁻¹*y) :=
  (DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g⁻¹) x).trans
    ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hf)

theorem fixed_pointwise (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (g : G) (x : Lp ℂ 2 μ) (h : leftLp μ g⁻¹ x = x)
    (f : C(G,ℂ)) (hf : (x : G→ℂ) =ᵐ[μ] f) (y : G) : f (g*y) = f y := by
  have he := leftLp_rep μ g⁻¹ x hf
  rw [h,inv_inv] at he
  have hp : (fun y => f (g*y)) = (f : G→ℂ) :=
    ((f.continuous.comp (continuous_const.mul continuous_id)).ae_eq_iff_eq μ f.continuous).mp
      (he.symm.trans hf)
  exact congrFun hp y

end Translation
end MO406658

end

open Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace MO406658

universe u

private theorem sigma_basis (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [SigmaCompactSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [μ.Regular] :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)), ∀ i, ∃ f : C(G,ℂ),
      HasCompactSupport f ∧ (b i : G → ℂ) =ᵐ[μ] f := by
  classical
  obtain ⟨K, _, hK, _, V, _, _, hVnb, hVK⟩ :=
    compactNormalTower (G := G) Set.univ Filter.univ_mem
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ν : Measure K := Measure.haar
  let H := Lp ℂ 2 μ
  let ρ : K →* (H ≃ₗᵢ[ℂ] H) := (leftLp μ).comp K.subtype
  have hρ (x : H) : Continuous fun k => ρ k x :=
    (leftLp_continuous μ x).comp continuous_subtype_val
  let D := compactLp μ
  have hD (c : K → ℂ) (hc : Continuous c) (v : H) (hv : v ∈ D) :
      (∫ k, c k • ρ k v ∂ν) ∈ D := by
    obtain ⟨f,hf,hfv⟩ := hv
    exact weighted_average K hK ν μ f hf ⟨c,hc⟩ (fun k => ρ k v)
      (fun k => leftLp_rep μ k v hfv)
  let Piece := {S : Submodule ℂ H // IrreduciblePiece ρ S ∧ S ≤ D}
  let P : Piece → Submodule ℂ H := Subtype.val
  let key (i : Piece) : Subgroup K := kernelOn ρ (P i)
  have hspan : Dense ((⨆ i, P i : Submodule ℂ H) : Set H) := by
    refine dense_of_rank_averages ρ D _ (compactLp_dense μ)
      (fun v hv => exists_rank_average ν ρ hρ D hD v hv) ?_
    intro S hfin hSD hS
    let : FiniteDimensional ℂ S := hfin
    exact finite_le_pieceSup ρ D S hSD hS
  have hsep (i : Piece) :
      ∃ F : Submodule ℂ H, IsClosed (F : Set H) ∧ SeparableSpace F ∧
        ∀ j, key j = key i → P j ≤ F := by
    let R := key i
    let N := R.map K.subtype
    let : FiniteDimensional ℂ (P i) := i.prop.1.2.1
    obtain ⟨hN,U,hU,hUN,hUeq⟩ :=
      relative_opens_of_finite_fixes K hK R ρ hρ (P i) (fun _ => Iff.rfl)
    have hNK : N ≤ K := by
      rintro x hx
      obtain ⟨g, _, rfl⟩ := Subgroup.mem_map.mp hx
      exact g.prop
    let : SecondCountableTopology (G ⧸ N) :=
      secondCountable_quotient_of_relative K N hNK hN V hVnb hVK U hU hUN hUeq
    obtain ⟨F,hFc,hFs,hF⟩ := separable_quotient_lift N hN μ
    refine ⟨F,hFc,hFs,?_⟩
    intro j hj v hv
    obtain ⟨f,hf,hrepr⟩ := j.prop.2 hv
    apply hF v f hrepr
    intro n hn g
    obtain ⟨k,hk,rfl⟩ := Subgroup.mem_map.mp hn
    have hk' : k⁻¹ ∈ key j := by
      rw [hj]
      exact R.inv_mem hk
    exact fixed_pointwise μ (k : G) v (hk' v hv) f hrepr g
  exact basis_by_orthogonal_sectors P key D (fun i => i.prop.2)
    (fun i j h => piece_orthogonal_of_ne_kernel ρ i.prop.1 j.prop.1 h) hspan hsep

end MO406658

theorem OMA.solution : type_of% @OMA.S_mo_406658.main :=
  MO406658.glue_sigmaCompact MO406658.sigma_basis

import FormalConjectures.ErdosProblems.«910»

/-! A ZFC counterexample to Erdős 910(ii). Tymchatyn and Yang, Houston J. Math. 30 (2004),
Example 5.1, provide an earlier witness. Below we formalize a related closed-set transversal
following Morayne and Wójcik (arXiv:0811.2808), and prove the needed dimension facts. -/


namespace Erdos910Jones
open Set Cardinal TopologicalSpace Topology
open scoped Cardinal

/-- An indexed family with at least as many choices in each fiber as there are
indices admits distinct representatives, without regularity assumptions. -/
theorem distinct_representatives {I X : Type} (F : I → Set X) (h : ∀ i, #I ≤ #(F i)) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ F i := by
  classical
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt I
  have available (i : I) (g : ∀ j, j < i → X) :
      ∃ x ∈ F i, x ∉ range (fun j : Iio i => g j.1 j.2) := by
    by_contra! hall
    have hle := mk_le_mk_of_subset (show F i ⊆ range (fun j : Iio i => g j.1 j.2) from hall)
    exact ((mk_Iio_lt i hord).trans_le ((h i).trans (hle.trans mk_range_le))).false
  let step (i : I) (g : ∀ j, j < i → X) := (available i g).choose
  let f : I → X := wellFounded_lt.fix step
  have step_eq (i : I) : f i = step i (fun j _ => f j) := WellFounded.fix_eq _ _ _
  have properties (i : I) : f i ∈ F i ∧ f i ∉ range (fun j : Iio i => f j.1) := by
    have hx := (available i (fun j _ => f j)).choose_spec
    change step i (fun j _ => f j) ∈ _ ∧ step i (fun j _ => f j) ∉ _ at hx
    rwa [← step_eq i] at hx
  refine ⟨f, ?_, fun i => (properties i).1⟩
  intro i j he
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((properties j).2 ⟨⟨i, hlt⟩, he⟩)
  · exact heq
  · exact False.elim ((properties i).2 ⟨⟨j, hgt⟩, he.symm⟩)

/-- Cardinal bound on the family of open sets of a second-countable space. -/
theorem mk_opens_le {X : Type} [TopologicalSpace X] [SecondCountableTopology X] :
    #(Opens X) ≤ 𝔠 := by
  let code (U : Opens X) : Set (countableBasis X) := {b | (b : Set X) ⊆ U}
  have inj : Function.Injective code := by
    intro U V h
    apply SetLike.ext
    intro x
    constructor
    · intro hx
      obtain ⟨b, hb, hxb, hbU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx U.isOpen
      have hm : (⟨b, hb⟩ : countableBasis X) ∈ code U := hbU
      rw [h] at hm
      exact hm hxb
    · intro hx
      obtain ⟨b, hb, hxb, hbV⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx V.isOpen
      have hm : (⟨b, hb⟩ : countableBasis X) ∈ code V := hbV
      rw [← h] at hm
      exact hm hxb
  apply (mk_le_of_injective inj).trans
  rw [mk_set]
  exact power_le_power_left (by norm_num) mk_le_aleph0

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane
def graphOf (f : ℝ → Plane) : Set Space := {p | p.2 = f p.1}
def Hits (f : ℝ → Plane) : Prop :=
  ∀ F : Set Space, IsClosed F → 𝔠 ≤ #(Prod.fst '' F) → ∃ x, (x, f x) ∈ F

theorem exists_graph : ∃ f : ℝ → Plane, Hits f := by
  classical
  let S := {F : Set Space | IsClosed F ∧ 𝔠 ≤ #(Prod.fst '' F)}
  let code (F : S) : Opens Space := ⟨F.1ᶜ, F.2.1.isOpen_compl⟩
  have hc : Function.Injective code := fun _ _ h => Subtype.ext (compl_injective (congrArg SetLike.coe h))
  have hs : #S ≤ 𝔠 := (mk_le_of_injective hc).trans mk_opens_le
  obtain ⟨t, ht, hm⟩ := distinct_representatives (fun F : S => Prod.fst '' F.1) (fun F => hs.trans F.2.2)
  have key (F : S) : ∃ y : Plane, (t F, y) ∈ F.1 := by
    obtain ⟨⟨x,y⟩,h,rfl'⟩ := hm F
    exact ⟨y, by simpa only [← rfl'] using h⟩
  choose v hv using key
  let f : ℝ → Plane := Function.extend t v (fun _ => 0)
  exact ⟨f, fun F hF hcard => by
    let i : S := ⟨F,hF,hcard⟩
    exact ⟨t i, by simpa [f, ht.extend_apply] using hv i⟩⟩

theorem intervals_le : #{s : Set ℝ | IsPreconnected s} ≤ 𝔠 := by
  have join {A B : Set (Set ℝ)} (ha : #A ≤ 𝔠) (hb : #B ≤ 𝔠) : #(A ∪ B : Set (Set ℝ)) ≤ 𝔠 :=
    (mk_union_le _ _).trans ((add_le_add ha hb).trans (add_eq_self aleph0_le_continuum).le)
  have unary (g : ℝ → Set ℝ) : #(range g) ≤ 𝔠 := mk_range_le.trans (by rw [mk_real])
  have binary (g : ℝ × ℝ → Set ℝ) : #(range g) ≤ 𝔠 :=
    mk_range_le.trans (by simp [mk_prod, mk_real, mul_eq_self aleph0_le_continuum])
  rw [setOfPred_isPreconnected_eq_of_ordered]
  repeat' first | apply join | apply unary | apply binary
  all_goals exact (mk_singleton _).le.trans (one_le_aleph0.trans aleph0_le_continuum)

theorem count_graph (f : ℝ → Plane) :
    #{s : Set Space | s ⊆ graphOf f ∧ IsConnected s ∧ s.Nontrivial} ≤ 𝔠 := by
  let P (s : {s : Set Space | s ⊆ graphOf f ∧ IsConnected s ∧ s.Nontrivial}) :
      {s : Set ℝ | IsPreconnected s} :=
    ⟨Prod.fst '' s.1, s.2.2.1.2.image _ continuous_fst.continuousOn⟩
  apply (mk_le_of_injective (f := P) ?_).trans intervals_le
  intro A B he
  have e : Prod.fst '' A.1 = Prod.fst '' B.1 := congrArg Subtype.val he
  have liftset (s t : Set Space) (hs : s ⊆ graphOf f) (ht : t ⊆ graphOf f)
      (hh : Prod.fst '' s ⊆ Prod.fst '' t) : s ⊆ t := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨z,w⟩, hp, hz⟩ := hh ⟨(x,y),h,rfl⟩
    change z = x at hz
    subst z
    have eq : w = y := (ht hp : w = f x).trans (hs h : y = f x).symm
    simpa [eq] using hp
  exact Subtype.ext (Subset.antisymm (liftset _ _ A.2.1 B.2.1 e.le) (liftset _ _ B.2.1 A.2.1 e.ge))

theorem hits_interval {f : ℝ → Plane} (hf : Hits f) (F : Set Space) (hF : IsClosed F)
    {U : Set ℝ} (hU : IsOpen U) (hn : U.Nonempty) (hsub : U ⊆ Prod.fst '' F) :
    ∃ x, (x,f x) ∈ F := by
  obtain ⟨a,b,hab,hi⟩ := hU.exists_Ioo_subset hn
  apply hf F hF
  exact (mk_Ioo_real hab).ge.trans (mk_le_mk_of_subset (hi.trans hsub))

theorem graph_dense {f : ℝ → Plane} (hf : Hits f) : Dense (graphOf f) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨⟨x,y⟩,hp⟩ := hne
  let g (t : ℝ) : Space := (t,y)
  have hcont : Continuous g := continuous_id.prodMk continuous_const
  obtain ⟨a,b,hab,hs⟩ := (hU.preimage hcont).exists_Ioo_subset ⟨x,hp⟩
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  let F : Set Space := Icc c d ×ˢ {y}
  have hcF : IsClosed F := isClosed_Icc.prod isClosed_singleton
  obtain ⟨q,hq⟩ := hits_interval hf F hcF isOpen_Ioo (nonempty_Ioo.mpr hcd)
    (show Ioo c d ⊆ Prod.fst '' F from fun t ht => ⟨(t,y),⟨Ioo_subset_Icc_self ht,rfl⟩,rfl⟩)
  have eq : f q = y := hq.2
  have inU : (q,y) ∈ U := hs ⟨hac.trans_le hq.1.1,hq.1.2.trans_lt hdb⟩
  exact ⟨(q,y),inU,eq.symm⟩

theorem graph_connected {f : ℝ → Plane} (hf : Hits f) : IsConnected (graphOf f) := by
  refine ⟨⟨(0,f 0),rfl⟩, ?_⟩
  intro U V hU hV hcover hmeetU hmeetV
  by_contra hn
  have hd := graph_dense hf
  have disj : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra he
    obtain ⟨q,hq,hX⟩ := hd.inter_open_nonempty _ (hU.inter hV) (nonempty_iff_ne_empty.mpr he)
    exact hn ⟨q,hX,hq⟩
  let A := Prod.fst '' U
  let B := Prod.fst '' V
  have ha : IsOpen A := isOpenMap_fst _ hU
  have hb : IsOpen B := isOpenMap_fst _ hV
  have cover : (univ : Set ℝ) ⊆ A ∪ B := by
    intro t _
    rcases hcover (show (t,f t) ∈ graphOf f from rfl) with h|h
    · exact Or.inl ⟨_,h,rfl⟩
    · exact Or.inr ⟨_,h,rfl⟩
  have neA : (Set.univ ∩ A).Nonempty := by
    obtain ⟨q,_,h⟩ := hmeetU
    exact ⟨q.1,trivial,⟨_,h,rfl⟩⟩
  have neB : (Set.univ ∩ B).Nonempty := by
    obtain ⟨q,_,h⟩ := hmeetV
    exact ⟨q.1,trivial,⟨_,h,rfl⟩⟩
  obtain ⟨q,_,hqab⟩ := isPreconnected_univ A B ha hb cover neA neB
  let F := (U ∪ V)ᶜ
  have sub : A ∩ B ⊆ Prod.fst '' F := by
    rintro t ⟨⟨⟨t₁,u⟩,hu,ht₁⟩,⟨⟨t₂,v⟩,hv,ht₂⟩⟩
    change t₁ = t at ht₁
    change t₂ = t at ht₂
    subst t₁
    subst t₂
    let g (p : Plane) : Space := (t,p)
    have hg : Continuous g := continuous_const.prodMk continuous_id
    by_contra hx
    have cov : Set.univ ⊆ (g ⁻¹' U) ∪ (g ⁻¹' V) := by
      intro p _
      by_contra nc
      exact hx ⟨(t,p),nc,rfl⟩
    obtain ⟨p,_,hpu,hpv⟩ := isPreconnected_univ _ _ (hU.preimage hg) (hV.preimage hg) cov
      ⟨u,trivial,hu⟩ ⟨v,trivial,hv⟩
    exact Set.disjoint_left.mp disj hpu hpv
  obtain ⟨t,ht⟩ := hits_interval hf F (hU.union hV).isClosed_compl (ha.inter hb) ⟨q,hqab⟩ sub
  exact ht (hcover (show (t,f t) ∈ graphOf f from rfl))

end Erdos910Jones


namespace Erdos910Jones
open Set Topology

/-- Every Gδ enlargement contains a whole vertical plane. -/
theorem plane_in_G {f : ℝ → Plane} (hf : Hits f) {G : Set Space}
    (hG : IsGδ G) (hX : graphOf f ⊆ G) :
    ∃ x : ℝ, ∀ y : Plane, (x,y) ∈ G := by
  obtain ⟨U,hU,he⟩ := hG.eq_iInter_nat
  have hs : IsSigmaCompact Gᶜ := by
    rw [he, compl_iInter]
    apply isSigmaCompact_iUnion
    exact fun n => isSigmaCompact_univ.of_isClosed_subset (hU n).isClosed_compl (subset_univ _)
  obtain ⟨K,hK,hcov⟩ := hs
  let P (n : ℕ) := Prod.fst '' K n
  have hP (n : ℕ) : IsClosed (P n) := ((hK n).image continuous_fst).isClosed
  have hd (n : ℕ) : Dense (P n)ᶜ := by
    rw [dense_iff_inter_open]
    intro V hV hn
    by_contra hem
    have inc : V ⊆ P n := by
      intro t ht
      by_contra bad
      exact hem ⟨t,ht,bad⟩
    obtain ⟨x,hx⟩ := hits_interval hf (K n) (hK n).isClosed hV hn inc
    exact (hcov ▸ (mem_iUnion.mpr ⟨n,hx⟩) : (x,f x) ∈ Gᶜ) (hX rfl)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen (fun n => (hP n).isOpen_compl) hd).nonempty
  refine ⟨x,fun y => ?_⟩
  by_contra hm
  have hm' : (x,y) ∈ ⋃ n, K n := by rw [hcov]; exact hm
  obtain ⟨n,hn⟩ := mem_iUnion.mp hm'
  exact (mem_iInter.mp hx n) ⟨(x,y),hn,rfl⟩

end Erdos910Jones


open Set Topology TopologicalSpace

namespace Erdos910JonesHull

variable {X M : Type} [TopologicalSpace X] [MetricSpace M]

/-- Extend a basic open set without creating new boundary points in the original subspace. -/
private theorem liftOpen {f : X → M} (hf : IsEmbedding f)
    {u : Set X} (hu : IsOpen u) {W : Set M} (hW : IsOpen W) (huW : u ⊆ f ⁻¹' W) :
    ∃ P : Set M, IsOpen P ∧ P ⊆ W ∧ f ⁻¹' P = u ∧ f ⁻¹' frontier P ⊆ frontier u := by
  let v := (closure u)ᶜ
  have hv : IsOpen v := isClosed_closure.isOpen_compl
  have hs : SeparatedNhds (f '' u) (f '' v) := by
    apply separatedNhds_iff_disjoint.mpr
    apply completely_normal
    · apply disjoint_left.mpr
      rintro _ hcl ⟨x,hx,rfl⟩
      exact hx ((hf.closure_eq_preimage_closure_image u).symm ▸ hcl)
    · apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ hcl
      have ht : v ⊆ uᶜ := fun y hy huy => hy (subset_closure huy)
      exact (closure_minimal ht hu.isClosed_compl
        ((hf.closure_eq_preimage_closure_image v).symm ▸ hcl)) hx
  obtain ⟨A,B,hA,hB,hAu,hBv,hAB⟩ := hs
  obtain ⟨O,hO,hOf⟩ := hf.isInducing.isOpen_iff.mp hu
  let P := A ∩ O ∩ W
  have hP : IsOpen P := (hA.inter hO).inter hW
  have hp : f ⁻¹' P = u := by
    apply Subset.antisymm
    · intro x hx; exact hOf ▸ (show x ∈ f ⁻¹' O from hx.1.2)
    · intro x hx
      exact ⟨⟨hAu ⟨x,hx,rfl⟩, show x ∈ f ⁻¹' O from hOf.symm ▸ hx⟩, huW hx⟩
  refine ⟨P, hP, fun _ hx => hx.2, hp, ?_⟩
  intro x hx
  rw [hu.frontier_eq]
  constructor
  · by_contra hn
    have hxb := hBv (show f x ∈ f '' v from ⟨x,hn,rfl⟩)
    have hdis : Disjoint P B := hAB.mono_left fun _ h => h.1.1
    exact (disjoint_left.mp (hdis.closure_left hB)) hx.1 hxb
  · intro hxu
    have hxP : f x ∈ P := show x ∈ f ⁻¹' P from hp.symm ▸ hxu
    exact hx.2 (hP.interior_eq.symm ▸ hxP)


/-- The inherited dimension bound includes every embedded subspace of the enlargement. -/
def Low (M : Type) [TopologicalSpace M] (n : ℕ) (G : Set M) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (g : Z → M), IsEmbedding g → range g ⊆ G →
    HasSmallInductiveDimensionLT Z n

variable [SecondCountableTopology M]

/-- Tumarkin's enlargement theorem for finite small inductive dimension. -/
theorem enlargement (n : ℕ) : ∀ {Y : Type} [TopologicalSpace Y] (f : Y → M),
    IsEmbedding f → HasSmallInductiveDimensionLT Y n →
    ∃ G : Set M, IsGδ G ∧ range f ⊆ G ∧ Low M n G := by
  classical
  induction n with
  | zero =>
    intro Y _ f hf hdim
    have : IsEmpty Y := hasSmallInductiveDimensionLT_zero_iff.mp hdim
    refine ⟨∅, isOpen_empty.isGδ, by rintro _ ⟨x,rfl⟩; exact isEmptyElim x, ?_⟩
    intro Z _ g hg hsub
    apply hasSmallInductiveDimensionLT_zero_iff.mpr
    exact ⟨fun z => hsub (mem_range_self z)⟩
  | succ n ih =>
    intro Y _ f hf hdim
    obtain ⟨B,hB,hLow⟩ : ∃ B : Set (Set Y), IsTopologicalBasis B ∧
        ∀ u ∈ B, HasSmallInductiveDimensionLT (frontier u) n := by
      cases hdim with
      | succ _ U hu hd => exact ⟨U,hu,hd⟩
    let : SecondCountableTopology Y := hf.secondCountableTopology
    obtain ⟨S,hSB,hSc,hS⟩ := hB.exists_countable
    let T := countableBasis M
    have hT : IsTopologicalBasis T := isBasis_countableBasis M
    let : Countable S := hSc.to_subtype
    let : Countable T := (countable_countableBasis M).to_subtype
    let I := {p : S × T // p.1.1 ⊆ f ⁻¹' p.2.1}
    have lifts (i : I) : ∃ P : Set M, IsOpen P ∧ P ⊆ i.val.2.val ∧
        f ⁻¹' P = i.val.1.val ∧ f ⁻¹' frontier P ⊆ frontier i.val.1.val :=
      liftOpen hf (hS.isOpen i.val.1.property) (hT.isOpen i.val.2.property) i.property
    choose P hPo hPw hPtr hPfr using lifts
    have next (i : I) := ih (f ∘ ((↑) : frontier i.val.1.val → Y))
      (hf.comp IsEmbedding.subtypeVal) (hLow _ (hSB i.val.1.property))
    choose H hHG hHincl hHLow using next
    let V (w : T) := ⋃ i : {i : I // i.val.2 = w}, P i.val
    let G₁ := ⋂ w : T, (w.valᶜ ∪ V w)
    let G₂ := ⋂ i : I, ((frontier (P i))ᶜ ∪ H i)
    have hG₁ : IsGδ G₁ := IsGδ.iInter fun w =>
      (hT.isOpen w.property).isClosed_compl.isGδ.union
        (isOpen_iUnion (fun i : {i : I // i.val.2 = w} => hPo i.val)).isGδ
    have hG₂ : IsGδ G₂ := IsGδ.iInter fun i =>
      isClosed_frontier.isOpen_compl.isGδ.union (hHG i)
    refine ⟨G₁ ∩ G₂,hG₁.inter hG₂, ?_, ?_⟩
    · rintro _ ⟨x,rfl⟩
      constructor
      · apply mem_iInter.mpr
        intro w
        by_cases hw : f x ∈ w.val
        · right
          obtain ⟨u,hu,hx,huW⟩ := hS.exists_subset_of_mem_open
            (show x ∈ f ⁻¹' w.val from hw) ((hT.isOpen w.property).preimage hf.continuous)
          let i : I := ⟨(⟨u,hu⟩,w),huW⟩
          exact mem_iUnion.mpr ⟨⟨i,rfl⟩, show x ∈ f ⁻¹' P i from (hPtr i).symm ▸ hx⟩
        · exact Or.inl hw
      · apply mem_iInter.mpr
        intro i
        by_cases hx : f x ∈ frontier (P i)
        · exact Or.inr (hHincl i ⟨⟨x, hPfr i hx⟩,rfl⟩)
        · exact Or.inl hx
    · intro Z _ g hg hsub
      apply HasSmallInductiveDimensionLT.succ n (range (fun i : I => g ⁻¹' P i))
      · apply isTopologicalBasis_of_isOpen_of_nhds
        · rintro _ ⟨i,rfl⟩; exact (hPo i).preimage hg.continuous
        · intro z U hz ho
          obtain ⟨O,hO,rfl⟩ := hg.isInducing.isOpen_iff.mp ho
          obtain ⟨w,hw,hzw,hwO⟩ := hT.exists_subset_of_mem_open
            (show g z ∈ O from hz) hO
          have hwV := mem_iInter.mp (hsub (mem_range_self z)).1 (⟨w,hw⟩ : T)
          obtain ⟨j,hj⟩ := mem_iUnion.mp (hwV.resolve_left (fun hh => hh hzw) :
            g z ∈ V ⟨w,hw⟩)
          let i := j.val
          have hit : i.val.2.val = w := congrArg Subtype.val j.property
          exact ⟨_,mem_range_self i,hj,preimage_mono ((hPw i).trans (hit.symm ▸ hwO))⟩
      · rintro _ ⟨i,rfl⟩
        apply hHLow i _ (g ∘ Subtype.val) (hg.comp IsEmbedding.subtypeVal)
        rintro _ ⟨⟨z,hz⟩,rfl⟩
        have ht := mem_iInter.mp (hsub (mem_range_self z)).2 i
        exact ht.resolve_left fun h => h (hg.continuous.frontier_preimage_subset (P i) hz)

end Erdos910JonesHull


open Set Complex Topology TopologicalSpace Metric Function

namespace Erdos910SquareDimension

/-- A continuous nonzero map of the plane cannot agree with the identity on the unit circle. -/
theorem no_extension_of_circle (f : ℂ → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
    (hid : ∀ z : ℂ, ‖z‖ = 1 → f z = z) : False := by
  let F : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨f z, hn z⟩, hf.subtype_mk _⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F 1 0 (Subtype.ext (by simpa [F] using (hid 1 (by simp)).symm))
  have hlog (z : ℂ) : exp (g z) = f z := congrArg Subtype.val (congrFun hg z)
  let a (t : ℝ) : ℂ := (t : ℂ) * I
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hun (t : ℝ) : ‖exp (a t)‖ = 1 := by simp [a, Complex.norm_exp]
  have he : (fun t : ℝ => g (exp (a t))) = (fun t : ℝ => a t + g 1) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (g.continuous.comp (continuous_exp.comp ha))
      (ha.add continuous_const) ?_ 0 ?_
    · funext t
      apply Subtype.ext
      change exp (g (exp (a t))) = exp (a t + g 1)
      rw [hlog, hid _ (hun t), Complex.exp_add, hlog, hid 1 (by simp), mul_one]
    · simp [a]
  have endpt := congrFun he (2 * Real.pi)
  have eperiod : exp (a (2 * Real.pi)) = 1 := by simp [a]
  change g (exp (a (2 * Real.pi))) = a (2 * Real.pi) + g 1 at endpt
  rw [eperiod] at endpt
  have hnz : a (2 * Real.pi) ≠ 0 := by dsimp [a]; exact mul_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero)) I_ne_zero
  exact hnz (add_right_cancel (by simpa using endpt.symm : a (2 * Real.pi) + g 1 = 0 + g 1))

/-- A compact zero-dimensional set admits a continuous logarithm of any nonvanishing map. -/
theorem compact_log {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hK : HasSmallInductiveDimensionLE K 0) (f : K → ℂ)
    (hc : Continuous f) (hn : ∀ k, f k ≠ 0) : ∃ g : C(K, ℂ), ∀ k, exp (g k) = f k := by
  classical
  let : TotallySeparatedSpace K :=
    totallySeparatedSpace_of_t0_of_basis_clopen (hasSmallInductiveDimensionLT_one_iff.mp hK)
  let V := f ⁻¹' slitPlane
  let W := (fun x => -f x) ⁻¹' slitPlane
  have hV : IsOpen V := isOpen_slitPlane.preimage hc
  have hW : IsOpen W := isOpen_slitPlane.preimage hc.neg
  have incl : Vᶜ ⊆ W := fun x hx => (mem_slitPlane_or_neg_mem_slitPlane (hn x)).resolve_left hx
  obtain ⟨C, hC, hsub, hneg⟩ := exists_clopen_of_closed_subset_open hV.isClosed_compl hW incl
  let g (k : K) := if k ∈ C then log (-f k) + Real.pi * I else log (f k)
  have hg : Continuous g := by
    apply continuous_if
    · intro k hk
      exfalso
      change k ∈ frontier C at hk
      simp [hC.frontier_eq] at hk
    · rw [show {k | k ∈ C} = C by rfl, hC.isClosed.closure_eq]
      apply ContinuousOn.add _ continuousOn_const
      intro k hk
      have hpk : -f k ∈ slitPlane := hneg hk
      exact ((continuousAt_clog hpk).comp (f := fun k : K => -f k) hc.neg.continuousAt).continuousWithinAt
    · rw [show {k | ¬ k ∈ C} = Cᶜ by rfl, hC.compl.isClosed.closure_eq]
      intro k hk
      have hmem : k ∈ V := by by_contra h; exact hk (hsub h)
      exact ((continuousAt_clog hmem).comp hc.continuousAt).continuousWithinAt
  refine ⟨⟨g, hg⟩, fun k => ?_⟩
  change exp (if k ∈ C then _ else _) = _
  split_ifs with hk
  · simp [exp_add, exp_log (neg_ne_zero.mpr (hn k)), Complex.exp_pi_mul_I]
  · exact exp_log (hn k)


/-- The complex plane has small inductive dimension greater than one. -/
theorem plane_dimension : ¬ HasSmallInductiveDimensionLE ℂ 1 := by
  classical
  intro (.succ _ S hS hfront)
  obtain ⟨U, hUS, hzero, hsub⟩ := hS.mem_nhds_iff.mp (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ) < 1 / 2))
  have hU := hS.isOpen hUS
  have hbounded : closure U ⊆ closedBall (0 : ℂ) (1 / 2) :=
    closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall
  have hcomp : IsCompact (frontier U) := (isCompact_closedBall (0 : ℂ) (1 / 2)).of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans hbounded)
  letI : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hcomp
  have hzK : (0 : ℂ) ∉ frontier U := by rw [hU.frontier_eq]; exact fun h => h.2 hzero
  obtain ⟨logK, hlogK⟩ := compact_log (hfront U hUS) ((↑) : frontier U → ℂ)
    continuous_subtype_val (fun z he => hzK (he ▸ z.property))
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_frontier logK
  let F (z : ℂ) := if z ∈ U then exp (G z) else z
  have hF : Continuous F := by
    apply Continuous.if _ (continuous_exp.comp G.2) continuous_id
    intro z hz
    have hval : G z = logK ⟨z,hz⟩ := DFunLike.congr_fun hG ⟨z,hz⟩
    exact (congrArg exp hval).trans (hlogK ⟨z,hz⟩)
  apply no_extension_of_circle F hF
  · intro z
    dsimp [F]
    split_ifs with hz
    · exact exp_ne_zero _
    · exact fun he => hz (he ▸ hzero)
  · intro z hzn
    have hn : z ∉ U := by
      intro hz
      have h := hsub hz
      change dist z 0 < 1 / 2 at h
      rw [dist_zero_right, hzn] at h
      norm_num at h
    simp [F, hn]

/-- A complete plane embeds in the interior of the unit square. -/
theorem embeds_plane_in_square :
    ∃ e : ℂ → unitInterval × unitInterval, IsEmbedding e := by
  let s := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let a := (Homeomorph.addRight (1 : ℝ)).trans (Homeomorph.mulRight₀ (1/2:ℝ) (by norm_num))
  let f (x : ℝ) : unitInterval := ⟨a (s x : ℝ), by
    change (0 : ℝ) ≤ ((s x : ℝ) + 1) * (1/2) ∧ ((s x : ℝ) + 1) * (1/2) ≤ 1
    have h := (s x).property
    exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have h : IsEmbedding f :=
    (a.isEmbedding.comp (IsEmbedding.subtypeVal.comp s.isEmbedding)).codRestrict _ (fun x => (f x).property)
  exact ⟨_, (h.prodMap h).comp Complex.equivRealProdCLM.toHomeomorph.isEmbedding⟩

theorem ind_hereditary {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) (hd : HasSmallInductiveDimensionLT Y n) :
    HasSmallInductiveDimensionLT X n := by
  induction n generalizing X Y with
  | zero =>
    let : IsEmpty Y := hasSmallInductiveDimensionLT_zero_iff.mp hd
    exact hasSmallInductiveDimensionLT_zero_iff.mpr (Function.isEmpty f)
  | succ n ih =>
    obtain ⟨S, hS, hdim⟩ : ∃ S : Set (Set Y), IsTopologicalBasis S ∧
        ∀ U ∈ S, HasSmallInductiveDimensionLT (frontier U) n := by
      cases hd with | succ _ S hS hdim => exact ⟨S, hS, hdim⟩
    apply HasSmallInductiveDimensionLT.succ n _ (hS.isInducing hf.isInducing)
    rintro _ ⟨U, hU, rfl⟩
    let e : frontier (f ⁻¹' U) → frontier U := fun x =>
      ⟨f x, hf.continuous.frontier_preimage_subset U x.property⟩
    have he : IsEmbedding e :=
      (hf.comp IsEmbedding.subtypeVal).codRestrict _ (fun x => (e x).property)
    exact ih he (hdim U hU)

theorem square_dimension : ¬ HasSmallInductiveDimensionLE (unitInterval × unitInterval) 1 := by
  obtain ⟨e, he⟩ := embeds_plane_in_square
  exact fun hd => plane_dimension (ind_hereditary he hd)

end Erdos910SquareDimension


/-! Transport the Jones graph into Euclidean three-space and bound its connected subsets. -/

namespace Erdos910Jones

open Set Cardinal TopologicalSpace Topology
open scoped Cardinal

noncomputable def euclideanThree : Space ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by
    change Module.finrank ℝ (ℝ × (ℝ × ℝ)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_prod]
    simp) : Space ≃L[ℝ] EuclideanSpace ℝ (Fin 3)).toHomeomorph

theorem euclidean_count (f : ℝ → Plane) :
    #{s : Set (EuclideanSpace ℝ (Fin 3)) |
        s ⊆ euclideanThree '' graphOf f ∧ IsConnected s ∧ s.Nontrivial} ≤ 𝔠 := by
  let e := euclideanThree
  let F (s : {s : Set (EuclideanSpace ℝ (Fin 3)) |
        s ⊆ e '' graphOf f ∧ IsConnected s ∧ s.Nontrivial}) :
      {s : Set Space | s ⊆ graphOf f ∧ IsConnected s ∧ s.Nontrivial} :=
    ⟨e.symm '' s.val, by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := s.property.1 hy
      simpa using hx, s.property.2.1.image _ e.symm.continuous.continuousOn,
      s.property.2.2.image e.symm.injective⟩
  apply (mk_le_of_injective (f := F) ?_).trans (count_graph f)
  intro p q h
  apply Subtype.ext
  have h' : e.symm '' p.val = e.symm '' q.val := congrArg Subtype.val h
  exact e.symm.injective.image_injective h'

theorem disproof_of_plane_and_hull
    (exists_plane : ∀ {f : ℝ → Plane}, Hits f → ∀ {G : Set Space}, IsGδ G → graphOf f ⊆ G →
      ∃ x : ℝ, ∀ y : Plane, (x, y) ∈ G)
    (hlow : ∀ (Y : Type) [TopologicalSpace Y] (g : Y → Space), IsEmbedding g →
      HasSmallInductiveDimensionLE Y 1 →
      ∃ G : Set Space, IsGδ G ∧ range g ⊆ G ∧
        ∀ (Z : Type) [TopologicalSpace Z] (z : Z → Space), IsEmbedding z →
          range z ⊆ G → HasSmallInductiveDimensionLE Z 1)
    (hcomplex : ¬ HasSmallInductiveDimensionLE ℂ 1) :
    ¬ (type_of% @Erdos910.erdos_910.parts.ii) := by
  obtain ⟨f, hf⟩ := exists_graph
  let e := euclideanThree
  let X := e '' graphOf f
  have hc : IsConnected X := (graph_connected hf).image _ e.continuous.continuousOn
  intro claim
  apply (not_lt_of_ge (euclidean_count f)) (claim 3 X hc ?_)
  apply lt_of_not_ge
  intro h
  let g (p : X) : Space := e.symm p.val
  have hg : IsEmbedding g := e.symm.isEmbedding.comp IsEmbedding.subtypeVal
  obtain ⟨G, hG, hgr, hbound⟩ := hlow X g hg (smallInductiveDimension_le_iff.mp h)
  have hxG : graphOf f ⊆ G := by
    intro x hx
    apply hgr
    exact ⟨⟨e x, ⟨x,hx,rfl⟩⟩, e.symm_apply_apply x⟩
  obtain ⟨x, hx⟩ := exists_plane hf hG hxG
  let v : ℂ → Space := fun z => (x, Complex.equivRealProdCLM z)
  have hv : IsEmbedding v :=
    (isEmbedding_prodMkRight x).comp Complex.equivRealProdCLM.toHomeomorph.isEmbedding
  exact hcomplex (hbound ℂ v hv (by rintro _ ⟨z,rfl⟩; exact hx _))

end Erdos910Jones

theorem OMA.disproof : ¬ (type_of% @Erdos910.erdos_910.parts.ii) :=
  Erdos910Jones.disproof_of_plane_and_hull Erdos910Jones.plane_in_G
    (fun Y _ g hg hd => Erdos910JonesHull.enlargement 2 g hg hd)
    Erdos910SquareDimension.plane_dimension

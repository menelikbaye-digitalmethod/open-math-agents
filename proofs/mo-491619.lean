import OMAStatements.S_mo_491619
import Mathlib

namespace OMA.P_mo_491619

open Set Topology Function Filter

/-- `A` is the image of an injective lower semicontinuous map on a second countable,
locally compact Hausdorff space. -/
def Good (A : Set ℝ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), SecondCountableTopology Y ∧ LocallyCompactSpace Y ∧
    T2Space Y ∧ ∃ g : Y → ℝ, Function.Injective g ∧ range g = A ∧ LowerSemicontinuous g

theorem transport (A : Set ℝ) (hA : Good A) :
    ∃ t : TopologicalSpace A, t ≤ OMA.S_mo_491619.rightOrderTop A ∧
      @SecondCountableTopology A t ∧ @LocallyCompactSpace A t ∧ @T2Space A t := by
  obtain ⟨Y, τ, h1, h2, h3, g, hinj, hrange, hlsc⟩ := hA
  let e : Y → A := fun y => ⟨g y, hrange ▸ ⟨y, rfl⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun y y' h => hinj (congrArg Subtype.val h), fun a => ?_⟩
    obtain ⟨y, hy⟩ : a.1 ∈ range g := hrange ▸ a.2
    exact ⟨y, Subtype.ext hy⟩
  let E := Equiv.ofBijective e he
  let t : TopologicalSpace A := TopologicalSpace.induced E.symm τ
  let H : @Homeomorph A Y t τ :=
    @Equiv.toHomeomorphOfIsInducing A Y t τ E.symm (IsInducing.induced _)
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · apply le_generateFrom
    rintro s ⟨a, rfl⟩
    refine ⟨g ⁻¹' Ioi a.1, hlsc.isOpen_preimage a.1, ?_⟩
    ext x
    have : g (E.symm x) = x.1 := congrArg Subtype.val (E.apply_symm_apply x)
    simp [this]
  · exact @Homeomorph.secondCountableTopology A Y t τ h1 H
  · exact @IsOpenEmbedding.locallyCompactSpace A Y t τ h2 _ (@Homeomorph.isOpenEmbedding A Y t τ H)
  · exact @IsEmbedding.t2Space A Y t τ h3 _ (@Homeomorph.isEmbedding A Y t τ H)

theorem good_of_countable (A : Set ℝ) (hA : A.Countable) : Good A := by
  have : Countable A := hA.to_subtype
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, Subtype.val,
    Subtype.val_injective, Subtype.range_coe, continuous_of_discreteTopology.lowerSemicontinuous⟩

theorem lc_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
    [LocallyCompactSpace Y] : LocallyCompactSpace (X ⊕ Y) := by
  refine ⟨?_⟩
  rintro (x | y) n hn
  · rw [nhds_inl] at hn
    obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds hn
    exact ⟨Sum.inl '' s, IsOpenEmbedding.inl.image_mem_nhds.2 hs,
      by rintro _ ⟨z, hz, rfl⟩; exact hsn hz, hsc.image continuous_inl⟩
  · rw [nhds_inr] at hn
    obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds hn
    exact ⟨Sum.inr '' s, IsOpenEmbedding.inr.image_mem_nhds.2 hs,
      by rintro _ ⟨z, hz, rfl⟩; exact hsn hz, hsc.image continuous_inr⟩

theorem good_union (A B : Set ℝ) (hAB : Disjoint A B) (hA : Good A) (hB : Good B) :
    Good (A ∪ B) := by
  obtain ⟨Y, τ, h1, h2, h3, g, hinj, hrange, hlsc⟩ := hA
  obtain ⟨Y', τ', h1', h2', h3', g', hinj', hrange', hlsc'⟩ := hB
  refine ⟨Y ⊕ Y', inferInstance, inferInstance, lc_sum, inferInstance, Sum.elim g g',
    ?_, ?_, ?_⟩
  · refine hinj.sumElim hinj' fun a b h => ?_
    have ha : g a ∈ A := hrange ▸ ⟨a, rfl⟩
    have hb : g' b ∈ B := hrange' ▸ ⟨b, rfl⟩
    exact Set.disjoint_left.1 hAB ha (h ▸ hb)
  · rw [Set.Sum.elim_range, hrange, hrange']
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    rw [isOpen_sum_iff]
    exact ⟨hlsc.isOpen_preimage y, hlsc'.isOpen_preimage y⟩

/-- Points of `A` that are not condensation points of `A` from the left. -/
def leftBad (A : Set ℝ) : Set ℝ := {a ∈ A | ∃ ε > 0, (A ∩ Ioo (a - ε) a).Countable}

theorem leftBad_countable (A : Set ℝ) : (leftBad A).Countable := by
  have hsub : leftBad A ⊆ ⋃ q : ℚ, {a ∈ A | (q : ℝ) < a ∧ (A ∩ Ioo (q : ℝ) a).Countable} := by
    rintro a ⟨ha, ε, hε, hc⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - ε < a by linarith)
    refine mem_iUnion.2 ⟨q, ha, hq2, hc.mono ?_⟩
    exact inter_subset_inter_right _ (Ioo_subset_Ioo_left hq1.le)
  refine Countable.mono hsub (countable_iUnion fun q => ?_)
  set S := {a ∈ A | (q : ℝ) < a ∧ (A ∩ Ioo (q : ℝ) a).Countable}
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : S => Ioo (q : ℝ) a.1) (fun _ => isOpen_Ioo)
  have h1 : S ⊆ (⋃ a ∈ T, A ∩ Ioo (q : ℝ) (a : S).1) ∪ {a ∈ S | ∀ b ∈ S, b ≤ a} := by
    intro a ha
    by_cases hmax : ∀ b ∈ S, b ≤ a
    · exact Or.inr ⟨ha, hmax⟩
    · push Not at hmax
      obtain ⟨b, hb, hab⟩ := hmax
      left
      have : a ∈ ⋃ i : S, Ioo (q : ℝ) i.1 := mem_iUnion.2 ⟨⟨b, hb⟩, ha.2.1, hab⟩
      rw [← hT] at this
      obtain ⟨i, hi, hai⟩ := mem_iUnion₂.1 this
      exact mem_iUnion₂.2 ⟨i, hi, ha.1, hai⟩
  refine Countable.mono h1 (Countable.union ?_ ?_)
  · exact hTc.biUnion fun i _ => i.2.2.2
  · refine Subsingleton.countable fun a ha b hb => le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

theorem rational_window (A : Set ℝ) {u v : ℝ} (h : ¬ (A ∩ Ioo u v).Countable) :
    ∃ p q : ℚ, u < (p : ℝ) ∧ (q : ℝ) < v ∧ ¬ (A ∩ Ioo (p : ℝ) q).Countable := by
  classical
  have hn : (A ∩ Ioo u v) \ leftBad A ≠ ∅ := by
    intro he
    apply h
    apply (leftBad_countable A).mono
    exact fun x hx => by by_contra hb; have hx' : x ∈ (A ∩ Ioo u v) \ leftBad A := ⟨hx,hb⟩; simpa [he] using hx'
  obtain ⟨x, ⟨hxA, hux, hxv⟩, hxb⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨p, hup, hpx⟩ := exists_rat_btwn hux
  obtain ⟨q, hxq, hqv⟩ := exists_rat_btwn hxv
  refine ⟨p, q, hup, hqv, fun hc => hxb ⟨hxA, x - p, sub_pos.mpr hpx, ?_⟩⟩
  rw [sub_sub_cancel]
  exact hc.mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right hxq.le))

theorem polish_add_compl {X : Type} [t : TopologicalSpace X] [PolishSpace X]
    {U : Set X} (hU : IsOpen U) :
    @PolishSpace X (t ⊓ TopologicalSpace.generateFrom {Uᶜ}) := by
  classical
  haveI : PolishSpace U := hU.polishSpace
  haveI : PolishSpace (Uᶜ : Set X) := hU.isClosed_compl.polishSpace
  let e : U ⊕ (Uᶜ : Set X) ≃ X := Equiv.Set.sumCompl U
  let r := TopologicalSpace.coinduced e inferInstance
  letI : TopologicalSpace X := t
  have hr : r ≤ t := by
    simp only [r, instTopologicalSpaceSum, coinduced_sup, coinduced_compose, sup_le_iff,
      ← continuous_iff_coinduced_le]
    exact ⟨continuous_subtype_val, continuous_subtype_val⟩
  have hr' : r ≤ TopologicalSpace.generateFrom {Uᶜ} := by
    apply le_generateFrom
    rintro V (rfl : V = Uᶜ)
    rw [isOpen_coinduced, isOpen_sum_iff]
    simp [e, preimage_preimage]
  have hrev : t ⊓ TopologicalSpace.generateFrom {Uᶜ} ≤ r := by
    intro W hW
    change IsOpen[TopologicalSpace.coinduced e _] W at hW
    rw [isOpen_coinduced, isOpen_sum_iff] at hW
    change IsOpen ((Subtype.val : U → X) ⁻¹' W) ∧
      IsOpen ((Subtype.val : (Uᶜ : Set X) → X) ⁻¹' W) at hW
    obtain ⟨P, hP, hPW⟩ := isOpen_induced_iff.mp hW.1
    obtain ⟨Q, hQ, hQW⟩ := isOpen_induced_iff.mp hW.2
    have hW' : W = (U ∩ P) ∪ (Uᶜ ∩ Q) := by
      ext x
      by_cases hx : x ∈ U
      · have he := Set.ext_iff.mp hPW (⟨x,hx⟩ : U)
        simpa [hx] using he.symm
      · have he := Set.ext_iff.mp hQW (⟨x,hx⟩ : (Uᶜ : Set X))
        simpa [hx] using he.symm
    rw [hW']
    letI t' : TopologicalSpace X := t ⊓ TopologicalSpace.generateFrom {Uᶜ}
    have hl : t' ≤ t := inf_le_left
    have hr : t' ≤ TopologicalSpace.generateFrom {Uᶜ} := inf_le_right
    have hU' : IsOpen[t'] U := hl _ hU
    have hC' : IsOpen[t'] Uᶜ := hr _ (TopologicalSpace.GenerateOpen.basic _ (by simp))
    exact (hU'.inter (hl _ hP)).union (hC'.inter (hl _ hQ))
  rw [le_antisymm (le_inf hr hr') hrev |>.symm]
  change @PolishSpace X (TopologicalSpace.coinduced e _)
  rw [← e.induced_symm]
  exact e.symm.polishSpace_induced

theorem polish_clopen_basis {X : Type} [t : TopologicalSpace X] [PolishSpace X] :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧
      ∀ (V : Set X), IsOpen[r] V → ∀ x ∈ V,
        ∃ W : Set X, @IsClopen X r W ∧ x ∈ W ∧ W ⊆ V := by
  classical
  let b := TopologicalSpace.countableBasis X
  haveI : Countable b := (TopologicalSpace.countable_countableBasis X).to_subtype
  have hb : TopologicalSpace.IsTopologicalBasis b := TopologicalSpace.isBasis_countableBasis X
  let k : b → TopologicalSpace X := fun U => t ⊓ TopologicalSpace.generateFrom {U.1ᶜ}
  let l : Option b → TopologicalSpace X := fun i => i.elim t k
  let r : TopologicalSpace X := ⨅ i, l i
  letI : TopologicalSpace X := t
  have hrt : r ≤ t := iInf_le l none
  have hpol : @PolishSpace X r :=
    PolishSpace.iInf ⟨none, fun i => by cases i; exacts [le_rfl, inf_le_left]⟩
      (fun i => by
        cases i with
        | none => exact ‹PolishSpace X›
        | some U => exact polish_add_compl (hb.isOpen U.2))
  let S : Set (Set X) := b ∪ range (fun U : b => U.1ᶜ)
  have heq : r = TopologicalSpace.generateFrom S := by
    rw [show S = b ∪ ⋃ U : b, {U.1ᶜ} by ext V; simp [S, eq_comm],
      generateFrom_union, generateFrom_iUnion, ← hb.eq_generateFrom]
    apply le_antisymm
    · refine le_inf hrt (le_iInf fun U => ?_)
      exact (iInf_le l (some U)).trans inf_le_right
    · refine le_iInf fun i => ?_
      cases i with
      | none => exact inf_le_left
      | some U => exact le_inf inf_le_left (inf_le_right.trans (iInf_le _ U))
  have hc : ∀ V ∈ S, @IsClopen X r V := by
    have hc' (U : b) : @IsClopen X r U := by
      have hopen : IsOpen[r] U := hrt _ (hb.isOpen U.2)
      have hopen' : IsOpen[r] U.1ᶜ :=
        (iInf_le l (some U)).trans inf_le_right _ (TopologicalSpace.GenerateOpen.basic _ (by simp))
      exact ⟨@isOpen_compl_iff X _ r |>.mp hopen', hopen⟩
    rintro V (hV | ⟨U, rfl⟩)
    · exact hc' ⟨V,hV⟩
    · exact @IsClopen.compl X r _ (hc' U)
  refine ⟨r, hrt, hpol, ?_⟩
  letI : TopologicalSpace X := r
  intro V hV x hx
  obtain ⟨W, ⟨G, ⟨hG, hGS⟩, rfl⟩, hxW, hWV⟩ :=
    (TopologicalSpace.isTopologicalBasis_of_subbasis heq).isOpen_iff.mp hV x hx
  exact ⟨⋂₀ G, ⟨isClosed_sInter fun g hg => (hc g (hGS hg)).1,
    hG.isOpen_sInter fun g hg => (hc g (hGS hg)).2⟩,hxW,hWV⟩

theorem reservoir (A : Set ℝ) : ∃ D : Set ℝ, D ⊆ A ∧ D.Countable ∧
    ∀ u v : ℝ, ¬ (A ∩ Ioo u v).Countable → ∃ q < v, (D ∩ Ioo u q).Infinite := by
  classical
  let I := {pq : ℚ × ℚ // ¬ (A ∩ Ioo (pq.1 : ℝ) pq.2).Countable}
  have hh (i : I) := (fun hf : (A ∩ Ioo (i.1.1 : ℝ) i.1.2).Finite => i.2 hf.countable)
  choose E hEA hEc hEi using fun i : I => Set.Infinite.exists_subset_countable_infinite (hh i)
  let D := ⋃ i, E i
  refine ⟨D, iUnion_subset fun i => (hEA i).trans inter_subset_left,
    countable_iUnion hEc, ?_⟩
  intro u v huv
  obtain ⟨p, q, hp, hq, hpq⟩ := rational_window A huv
  let i : I := ⟨(p,q), hpq⟩
  refine ⟨(q : ℝ), hq, (hEi i).mono fun x hx => ⟨mem_iUnion.2 ⟨i, hx⟩, ?_⟩⟩
  have hx' := (hEA i) hx
  exact ⟨hp.trans hx'.2.1, hx'.2.2⟩

structure Cell (X : Type) where
  region : Set X
  lo : ℝ
  hi : ℝ

def Cell.Valid {X : Type} [MetricSpace X] (f : X → ℝ) (D : Set ℝ)
    (ε : ℝ) (c : Cell X) : Prop :=
  IsClopen c.region ∧
  (∀ x ∈ c.region, c.hi < f x ∧ f x < c.lo + ε) ∧
  (c.region.Nonempty → (D ∩ Ioo c.lo c.hi).Infinite) ∧
  ∀ x ∈ c.region, ∀ y ∈ c.region, dist x y ≤ ε

theorem split_cell {X : Type} [MetricSpace X] [SecondCountableTopology X]
    (hcl : ∀ (V : Set X), IsOpen V → ∀ x ∈ V,
      ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ V)
    {f : X → ℝ} (hf : Continuous f) {D : Set ℝ}
    (hd : ∀ x u, u < f x → ∃ q < f x, (D ∩ Ioo u q).Infinite)
    {C : Set X} (hC : IsClopen C) (prev : Option ℝ)
    (hp : ∀ x ∈ C, ∀ u, prev = some u → u < f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → Cell X, (∀ i, (c i).Valid f D ε) ∧
      (⋃ i, (c i).region) = C ∧ Pairwise (Disjoint on fun i => (c i).region) ∧
      ∀ i, (c i).region.Nonempty → ∀ u, prev = some u → u < (c i).lo := by
  classical
  by_cases hne : C.Nonempty
  · have hlocal (x : C) : ∃ c : Cell X, c.Valid f D ε ∧
        x.1 ∈ c.region ∧ c.region ⊆ C ∧ ∀ u, prev = some u → u < c.lo := by
      have hp' : ∃ p, f x - ε < p ∧ p < f x ∧ ∀ u, prev = some u → u < p := by
        cases prev with
        | none =>
          obtain ⟨p, hp₁, hp₂⟩ := exists_between (sub_lt_self (f x) hε)
          exact ⟨p,hp₁,hp₂,by simp⟩
        | some u =>
          obtain ⟨p, hp₁, hp₂⟩ :=
            exists_between (max_lt (sub_lt_self (f x) hε) (hp x x.2 u rfl))
          exact ⟨p,(le_max_left _ _).trans_lt hp₁,hp₂,fun v hv => by
            cases hv
            exact (le_max_right _ _).trans_lt hp₁⟩
      obtain ⟨p,hp₁,hp₂,hp₃⟩ := hp'
      obtain ⟨q,hq,hD⟩ := hd x p hp₂
      let U := (C ∩ Metric.ball x.1 (ε/2)) ∩ f ⁻¹' Ioo q (p+ε)
      have hopen : IsOpen U := (hC.2.inter Metric.isOpen_ball).inter (hf.isOpen_preimage _ isOpen_Ioo)
      have hx : x.1 ∈ U := ⟨⟨x.2, Metric.mem_ball_self (by positivity)⟩,hq,by linarith⟩
      obtain ⟨W,hW,hxW,hWU⟩ := hcl U hopen x hx
      refine ⟨⟨W,p,q⟩,⟨hW,fun y hy => (hWU hy).2,fun _ => hD,?_⟩,hxW,
        fun y hy => (hWU hy).1.1,hp₃⟩
      intro y hy z hz
      have hy' := Metric.mem_ball.mp (hWU hy).1.2
      have hz' := Metric.mem_ball.mp (hWU hz).1.2
      calc
        dist y z ≤ dist y x.1 + dist x.1 z := dist_triangle _ _ _
        _ ≤ ε := by rw [dist_comm x.1 z]; linarith
    choose c hc hx hsub hcut using hlocal
    obtain ⟨T,hTc,hT⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : C => (c x).region) (fun x => (hc x).1.2)
    let e := enumerateCountable hTc (⟨hne.some,hne.some_mem⟩ : C)
    let V : ℕ → Set X := fun i => (c (e i)).region
    have hV : (⋃ i, V i) = C := by
      apply Subset.antisymm (iUnion_subset fun i => hsub (e i))
      intro y hy
      have hy' : y ∈ ⋃ x : C, (c x).region := mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
      rw [← hT] at hy'
      obtain ⟨x,hxT,hxy⟩ := mem_iUnion₂.mp hy'
      obtain ⟨i,hi⟩ := Set.subset_range_enumerate hTc (⟨hne.some,hne.some_mem⟩ : C) hxT
      exact mem_iUnion.mpr ⟨i, by simpa [V, e, show e i = x from hi] using hxy⟩
    refine ⟨fun i => { c (e i) with region := disjointed V i }, ?_,
      iUnion_disjointed.trans hV, disjoint_disjointed V, fun i _ => hcut (e i)⟩
    intro i
    have hi : disjointed V i ⊆ (c (e i)).region := disjointed_subset _ _
    refine ⟨?_,fun y hy => (hc (e i)).2.1 y (hi hy),
      fun hn => (hc (e i)).2.2.1 (hn.mono hi),
      fun y hy z hz => (hc (e i)).2.2.2 y (hi hy) z (hi hz)⟩
    change IsClopen (disjointed V i)
    rw [disjointed_eq_inter_compl]
    exact (hc (e i)).1.inter ((finite_Iio i).isClopen_biInter
      (fun j _ => (hc (e j)).1.compl))
  · have he : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨fun _ => ⟨∅,0,0⟩, ?_, ?_, ?_, ?_⟩
    · simp [Cell.Valid, isClopen_empty]
    · simp [he]
    · intro _ _ _
      simp
    · simp

noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

theorem scale_zero : Filter.Tendsto scale Filter.atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

structure Layer (X : Type) [MetricSpace X] (f : X → ℝ) (D : Set ℝ) (n : ℕ) where
  cells : ℕ → Cell X
  valid : ∀ i, (cells i).Valid f D (scale n)
  cover : (⋃ i, (cells i).region) = univ
  disjoint : Pairwise (Disjoint on fun i => (cells i).region)

theorem layers {X : Type} [MetricSpace X] [SecondCountableTopology X]
    (hcl : ∀ (V : Set X), IsOpen V → ∀ x ∈ V,
      ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ V)
    {f : X → ℝ} (hf : Continuous f) {D : Set ℝ}
    (hd : ∀ x u, u < f x → ∃ q < f x, (D ∩ Ioo u q).Infinite) :
    ∃ L : ∀ n, Layer X f D n, ∀ n i,
      ((L (n+1)).cells i).region ⊆ ((L n).cells i.unpair.1).region ∧
      (((L (n+1)).cells i).region.Nonempty →
        ((L n).cells i.unpair.1).hi < ((L (n+1)).cells i).lo) := by
  classical
  obtain ⟨c,hc,hcover,hdisj,-⟩ := split_cell hcl hf hd isClopen_univ none
    (by simp) (scale_pos 0)
  have step (n : ℕ) (P : Layer X f D n) : ∃ Q : Layer X f D (n+1), ∀ i,
      (Q.cells i).region ⊆ (P.cells i.unpair.1).region ∧
      ((Q.cells i).region.Nonempty → (P.cells i.unpair.1).hi < (Q.cells i).lo) := by
    choose d hv hcov hdis hcut using fun j => split_cell hcl hf hd (P.valid j).1
      (some (P.cells j).hi) (by
        intro x hx u hu
        cases hu
        exact (P.valid j).2.1 x hx |>.1) (scale_pos (n+1))
    have hsub (j k : ℕ) : (d j k).region ⊆ (P.cells j).region := by
      rw [← hcov j]
      exact subset_iUnion (fun k => (d j k).region) k
    refine ⟨⟨fun i => d i.unpair.1 i.unpair.2, fun i => hv _ _, ?_, ?_⟩,
      fun i => ⟨hsub _ _,fun h => hcut _ _ h _ rfl⟩⟩
    · rw [eq_univ_iff_forall]
      intro x
      obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (P.cells i).region by rw [P.cover]; trivial)
      rw [← hcov j] at hj
      obtain ⟨k,hk⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j.pair k,by simpa only [Nat.unpair_pair] using hk⟩
    · intro i j hij
      by_cases h : i.unpair.1 = j.unpair.1
      · have hk : i.unpair.2 ≠ j.unpair.2 := by
          intro he
          exact hij (Nat.pairEquiv.symm.injective (Prod.ext h he))
        change Disjoint (d i.unpair.1 i.unpair.2).region (d j.unpair.1 j.unpair.2).region
        rw [h]
        exact hdis j.unpair.1 hk
      · exact (P.disjoint h).mono (hsub _ _) (hsub _ _)
  let L : ∀ n, Layer X f D n := Nat.rec ⟨c,hc,hcover,hdisj⟩ (fun n P => (step n P).choose)
  exact ⟨L, fun n => (step n (L n)).choose_spec⟩

theorem fresh_labels {I : Type} [Countable I] (S : I → Set ℝ)
    (hS : ∀ i, (S i).Infinite) :
    ∃ a : I → ℝ, Injective a ∧ ∀ i, a i ∈ S i := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let e : I → ℕ := Encodable.encode
  have he : Injective e := Encodable.encode_injective
  let T (n : ℕ) := if h : ∃ i, e i = n then S h.choose else univ
  have hT (n : ℕ) : (T n).Infinite := by
    unfold T
    split
    · exact hS _
    · exact infinite_univ
  have fresh (n : ℕ) (s : Finset ℝ) : ∃ a, a ∈ T n ∧ a ∉ s :=
    ((hT n).sdiff s.finite_toSet).nonempty
  let used : ℕ → Finset ℝ := Nat.rec ∅ (fun n s => insert (fresh n s).choose s)
  let b (n : ℕ) := (fresh n (used n)).choose
  have hused (n : ℕ) : used (n+1) = insert (b n) (used n) := rfl
  have hmono : Monotone used := monotone_nat_of_le_succ (fun n => by
    rw [hused]; exact Finset.subset_insert _ _)
  have hlt : ∀ m n : ℕ, m < n → b m ≠ b n := by
    intro m n hmn heq
    have hm : b m ∈ used (m+1) := by rw [hused]; exact Finset.mem_insert_self _ _
    have hnot : b n ∉ used n := (fresh n (used n)).choose_spec.2
    exact hnot (heq ▸ hmono hmn hm)
  refine ⟨b ∘ e, ?_, ?_⟩
  · intro i j h
    apply he
    rcases lt_trichotomy (e i) (e j) with hh | hh | hh
    · exact (hlt _ _ hh h).elim
    · exact hh
    · exact (hlt _ _ hh h.symm).elim
  · intro i
    have hb := (fresh (e i) (used (e i))).choose_spec.1
    have h : ∃ j, e j = e i := ⟨i,rfl⟩
    change b (e i) ∈ T (e i) at hb
    simpa [T, dif_pos h, he h.choose_spec] using hb

def PathSpace {X : Type} (V : ℕ → ℕ → Set X) (r : ℕ) :
    Set (ℕ × ℕ → Bool) :=
  {p | p (0,r) = true ∧
    (∀ n i j, p (n,i) = true → p (n,j) = true → i = j) ∧
    (∀ n i, p (n,i) = true → (V n i).Nonempty) ∧
    ∀ n i, p (n+1,i) = true → p (n,i.unpair.1) = true}

theorem bit_closed (i : ℕ × ℕ) (b : Bool) :
    IsClosed {p : ℕ × ℕ → Bool | p i = b} :=
  isClosed_singleton.preimage (continuous_apply i)

theorem bit_open (i : ℕ × ℕ) (b : Bool) :
    IsOpen {p : ℕ × ℕ → Bool | p i = b} := by
  change IsOpen ((fun p : ℕ × ℕ → Bool => p i) ⁻¹' ({b} : Set Bool))
  exact (isOpen_discrete {b}).preimage (continuous_apply i)

theorem bit_imp_closed (i : ℕ × ℕ) (P : (ℕ × ℕ → Bool) → Prop)
    (hP : IsClosed {p | P p}) :
    IsClosed {p | p i = true → P p} := by
  have h : {p | p i = true → P p} = {p | p i = false} ∪ {p | P p} := by
    ext p
    cases hp : p i <;> simp [hp]
  rw [h]
  exact (bit_closed i false).union hP

theorem path_closed {X : Type} (V : ℕ → ℕ → Set X) (r : ℕ) :
    IsClosed (PathSpace V r) := by
  classical
  unfold PathSpace
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (bit_closed (0,r) true).inter ((isClosed_iInter fun n =>
    isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
    ((isClosed_iInter fun n => isClosed_iInter fun i => ?_).inter
    (isClosed_iInter fun n => isClosed_iInter fun i => ?_)))
  · apply bit_imp_closed
    apply bit_imp_closed
    by_cases h : i = j <;> simp [h]
  · apply bit_imp_closed
    by_cases h : (V n i).Nonempty <;> simp [h]
  · exact bit_imp_closed _ _ (bit_closed _ _)

theorem common_ancestor {p q : ℕ × ℕ → Bool}
    (hp : ∀ n i, p (n+1,i) = true → p (n,i.unpair.1) = true)
    (hq : ∀ n i, q (n+1,i) = true → q (n,i.unpair.1) = true)
    {m n : ℕ} (hmn : m ≤ n) :
    ∀ i, p (n,i) = true → q (n,i) = true → ∃ j, p (m,j) = true ∧ q (m,j) = true := by
  induction hmn with
  | refl => exact fun i hi hi' => ⟨i,hi,hi'⟩
  | @step n _ ih =>
    exact fun i hi hi' => ih i.unpair.1 (hp n i hi) (hq n i hi')

theorem compact_sigma {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)]
    [∀ i, LocallyCompactSpace (Y i)] : LocallyCompactSpace (Σ i, Y i) := by
  refine ⟨?_⟩
  rintro ⟨i,x⟩ N hN
  rw [Sigma.nhds_mk] at hN
  obtain ⟨s, hs, hsub, hc⟩ := local_compact_nhds (Filter.mem_map.mp hN)
  exact ⟨Sigma.mk i '' s, IsOpenEmbedding.sigmaMk.image_mem_nhds.mpr hs,
    image_subset_iff.mpr hsub, hc.image continuous_sigmaMk⟩

theorem nested_point {X : Type} [MetricSpace X] [CompleteSpace X]
    (S : ℕ → Set X) (hs : Antitone S) (hne : ∀ n, (S n).Nonempty)
    (hclosed : ∀ n, IsClosed (S n))
    (hsmall : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, dist x y ≤ scale n) :
    ∃ x, ∀ n, x ∈ S n := by
  have hb (n : ℕ) : Bornology.IsBounded (S n) := by
    obtain ⟨x,hx⟩ := hne n
    exact (Metric.isBounded_iff_subset_closedBall x).mpr
      ⟨scale n, fun y hy => Metric.mem_closedBall.mpr (hsmall n y hy x hx)⟩
  have hlim : Tendsto (fun n => Metric.diam (S n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Metric.diam_nonneg)
      (fun n => Metric.diam_le_of_forall_dist_le (scale_pos n).le (hsmall n)) scale_zero
  have hfin (N : ℕ) : (⋂ n ≤ N, S n).Nonempty :=
    (hne N).mono (subset_iInter₂ fun n hn => hs hn)
  obtain ⟨x,hx⟩ := Metric.nonempty_iInter_of_nonempty_biInter hclosed hb hfin hlim
  exact ⟨x, mem_iInter.mp hx⟩

theorem compact_coding {X : Type} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    (hcl : ∀ (V : Set X), IsOpen V → ∀ x ∈ V,
      ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ V)
    {f : X → ℝ} (hf : Continuous f) (hfi : Injective f) {D : Set ℝ}
    (hdisj : Disjoint (range f) D) (hDc : D.Countable)
    (hd : ∀ x u, u < f x → ∃ q < f x, (D ∩ Ioo u q).Infinite) :
    Good (range f ∪ D) := by
  classical
  obtain ⟨L,hL⟩ := layers hcl hf hd
  let V (n i : ℕ) := ((L n).cells i).region
  let I := {v : ℕ × ℕ // (V v.1 v.2).Nonempty}
  obtain ⟨a',hai',ha'⟩ := fresh_labels
    (fun v : I => D ∩ Ioo ((L v.1.1).cells v.1.2).lo ((L v.1.1).cells v.1.2).hi)
    (fun v => ((L v.1.1).valid v.1.2).2.2.1 v.2)
  let a (n i : ℕ) : ℝ := if h : (V n i).Nonempty then a' ⟨(n,i),h⟩ else 0
  have ha (n i : ℕ) (h : (V n i).Nonempty) :
      a n i ∈ D ∩ Ioo ((L n).cells i).lo ((L n).cells i).hi := by
    simpa [a,h] using ha' ⟨(n,i),h⟩
  have hai (n i m j : ℕ) (h : (V n i).Nonempty) (h' : (V m j).Nonempty)
      (he : a n i = a m j) : (n,i) = (m,j) := by
    have hh : a' ⟨(n,i),h⟩ = a' ⟨(m,j),h'⟩ := by simpa [a,h,h'] using he
    exact congrArg Subtype.val (hai' hh)
  have hstep (n i : ℕ) (h : (V (n+1) i).Nonempty) :
      a n i.unpair.1 ≤ a (n+1) i :=
    ((ha n i.unpair.1 (h.mono (hL n i).1)).2.2.trans
      (((hL n i).2 h).trans (ha (n+1) i h).2.1)).le
  let K (r : ℕ) := ↥(PathSpace V r)
  haveI hloc (r : ℕ) : LocallyCompactSpace (K r) := (path_closed V r).locallyCompactSpace
  let Y := Σ r, K r
  let p (y : Y) : ℕ × ℕ → Bool := y.2.1
  have root (y : Y) : p y (0,y.1) = true := y.2.2.1
  have unique (y : Y) (n i j : ℕ) :
      p y (n,i) = true → p y (n,j) = true → i = j := y.2.2.2.1 n i j
  have active (y : Y) (n i : ℕ) :
      p y (n,i) = true → (V n i).Nonempty := y.2.2.2.2.1 n i
  have parent (y : Y) (n i : ℕ) :
      p y (n+1,i) = true → p y (n,i.unpair.1) = true := y.2.2.2.2.2 n i
  have ancestor_bound (y : Y) {m n : ℕ} (hmn : m ≤ n) : ∀ i j,
      p y (m,i) = true → p y (n,j) = true → a m i ≤ a n j := by
    induction hmn with
    | refl =>
      intro i j hi hj
      rw [unique y _ _ _ hi hj]
    | @step n _ ih =>
      intro i j hi hj
      exact (ih i j.unpair.1 hi (parent y n j hj)).trans (hstep n j (active y _ _ hj))
  let FiniteLabel (y : Y) (z : ℝ) : Prop :=
    ∃ n i, p y (n,i) = true ∧ (∀ m > n, ∀ j, p y (m,j) ≠ true) ∧ z = a n i
  let InfiniteLabel (y : Y) (z : ℝ) : Prop :=
    ∃ x, z = f x ∧ (∀ n, ∃ i, p y (n,i) = true) ∧
      ∀ n i, p y (n,i) = true → x ∈ V n i
  have labels (y : Y) : ∃ z, FiniteLabel y z ∨ InfiniteLabel y z := by
    by_cases h : ∀ n, ∃ i, p y (n,i) = true
    · choose j hj using h
      have hpar (n : ℕ) : (j (n+1)).unpair.1 = j n :=
        unique y n _ _ (parent y n _ (hj (n+1))) (hj n)
      have hnest : Antitone (fun n => V n (j n)) := antitone_nat_of_succ_le fun n => by
        simpa only [V, hpar] using (hL n (j (n+1))).1
      obtain ⟨x,hx⟩ := nested_point (fun n => V n (j n)) hnest
        (fun n => active y n _ (hj n))
        (fun n => ((L n).valid (j n)).1.1)
        (fun n => ((L n).valid (j n)).2.2.2)
      refine ⟨f x, Or.inr ⟨x,rfl,fun n => ⟨j n,hj n⟩,fun n i hi => ?_⟩⟩
      rw [unique y n i (j n) hi (hj n)]
      exact hx n
    · have hmiss : ∃ n, ¬ ∃ i, p y (n,i) = true := not_forall.mp h
      let k := Nat.find hmiss
      have hk : ¬ ∃ i, p y (k,i) = true := Nat.find_spec hmiss
      have hk0 : k ≠ 0 := fun he => hk ⟨y.1, he.symm ▸ root y⟩
      let n := k - 1
      have hn : n < k := by omega
      obtain ⟨i,hi⟩ : ∃ i, p y (n,i) = true := by
        by_contra hh
        exact (Nat.find_min hmiss hn) hh
      refine ⟨a n i, Or.inl ⟨n,i,hi,?_,rfl⟩⟩
      intro m hm j hj
      have hkm : k ≤ m := by omega
      obtain ⟨l,hl,-⟩ := common_ancestor (parent y) (parent y) hkm j hj hj
      exact hk ⟨l,hl⟩
  let g (y : Y) : ℝ := (labels y).choose
  have hg (y : Y) : FiniteLabel y (g y) ∨ InfiniteLabel y (g y) := (labels y).choose_spec
  have htarget : range g ⊆ range f ∪ D := by
    rintro z ⟨y,rfl⟩
    rcases hg y with ⟨n,i,hi,-,he⟩ | ⟨x,he,-,-⟩
    · exact Or.inr (he.symm ▸ (ha n i (active y n i hi)).1)
    · exact Or.inl ⟨x,he.symm⟩
  have hbitext (y w : Y) (h : ∀ n i, p y (n,i) = true ↔ p w (n,i) = true) : y = w := by
    obtain ⟨r,y⟩ := y
    obtain ⟨s,w⟩ := w
    have hrs : r = s :=
      unique ⟨s,w⟩ 0 r s ((h 0 r).mp (root ⟨r,y⟩)) (root ⟨s,w⟩)
    subst s
    congr 1
    apply Subtype.ext
    funext t
    obtain ⟨n,i⟩ := t
    have ht := h n i
    change y.1 (n,i) = true ↔ w.1 (n,i) = true at ht
    cases hy : y.1 (n,i) <;> cases hw : w.1 (n,i) <;> simp_all
  have hginj : Injective g := by
    intro y w he
    rcases hg y with ⟨n,i,hi,hend,hy⟩ | ⟨x,hy,hx,hmem⟩ <;>
      rcases hg w with ⟨m,j,hj,hend',hw⟩ | ⟨z,hw,hz,hmem'⟩
    · have hij := hai n i m j (active y _ _ hi) (active w _ _ hj)
        (hy.symm.trans (he.trans hw))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
      apply hbitext
      intro k l
      by_cases hkn : k ≤ n
      · obtain ⟨v,hvy,hvw⟩ := common_ancestor (parent y) (parent w) hkn i hi hj
        constructor
        · intro hl
          rwa [unique y k l v hl hvy]
        · intro hl
          rwa [unique w k l v hl hvw]
      · exact iff_of_false (hend k (by omega) l) (hend' k (by omega) l)
    · exact (Set.disjoint_left.mp hdisj) (show g y ∈ range f from ⟨z,(he.trans hw).symm⟩)
        (hy.symm ▸ (ha n i (active y _ _ hi)).1) |>.elim
    · exact (Set.disjoint_left.mp hdisj) (show g w ∈ range f from ⟨x,(he.symm.trans hy).symm⟩)
        (hw.symm ▸ (ha m j (active w _ _ hj)).1) |>.elim
    · have he' : x = z := hfi (hy.symm.trans (he.trans hw))
      subst z
      apply hbitext
      intro n i
      constructor
      · intro hi
        obtain ⟨j,hj⟩ := hz n
        have hij : i = j := by
          by_contra hh
          exact (Set.disjoint_left.mp ((L n).disjoint hh)) (hmem n i hi) (hmem' n j hj)
        rwa [hij]
      · intro hi
        obtain ⟨j,hj⟩ := hx n
        have hij : i = j := by
          by_contra hh
          exact (Set.disjoint_left.mp ((L n).disjoint hh)) (hmem' n i hi) (hmem n j hj)
        rwa [hij]
  have hcover : range f ⊆ range g := by
    rintro z ⟨x,rfl⟩
    have hn (n : ℕ) : ∃ i, x ∈ V n i :=
      mem_iUnion.mp (show x ∈ ⋃ i, V n i by rw [show (⋃ i, V n i) = univ from (L n).cover]; trivial)
    choose j hj using hn
    let bits (v : ℕ × ℕ) : Bool := decide (x ∈ V v.1 v.2)
    have hbits (n i : ℕ) : bits (n,i) = true ↔ x ∈ V n i := by simp [bits]
    have hb : bits ∈ PathSpace V (j 0) := by
      refine ⟨(hbits 0 _).mpr (hj 0), ?_, fun n i hi => ⟨x,(hbits n i).mp hi⟩, ?_⟩
      · intro n i k hi hk
        by_contra hne
        exact (Set.disjoint_left.mp ((L n).disjoint hne)) ((hbits n i).mp hi) ((hbits n k).mp hk)
      · intro n i hi
        exact (hbits n _).mpr ((hL n i).1 ((hbits (n+1) i).mp hi))
    let y : Y := ⟨j 0, ⟨bits,hb⟩⟩
    refine ⟨y, ?_⟩
    rcases hg y with ⟨n,i,hi,hend,he⟩ | ⟨w,he,hw,hmem⟩
    · exact (hend (n+1) (by omega) (j (n+1)) ((hbits (n+1) _).mpr (hj (n+1)))).elim
    · have hdist (n : ℕ) : dist x w ≤ scale n :=
        ((L n).valid (j n)).2.2.2 x (hj n) w (hmem n _ ((hbits n _).mpr (hj n)))
      have hz : dist x w ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds scale_zero hdist
      rw [he, dist_eq_zero.mp (le_antisymm hz dist_nonneg)]
  have hbound (y : Y) (n i : ℕ) (hi : p y (n,i) = true) : a n i ≤ g y := by
    rcases hg y with ⟨m,j,hj,hend,he⟩ | ⟨x,he,hx,hm⟩
    · rw [he]
      exact ancestor_bound y (by by_contra! h; exact hend n h i hi) i j hi hj
    · rw [he]
      exact ((ha n i (active y _ _ hi)).2.2.trans (((L n).valid i).2.1 x (hm n i hi)).1).le
  have happrox (y : Y) (z : ℝ) (hz : z < g y) :
      ∃ n i, p y (n,i) = true ∧ z < a n i := by
    rcases hg y with ⟨n,i,hi,hend,he⟩ | ⟨x,he,hx,hm⟩
    · exact ⟨n,i,hi,he ▸ hz⟩
    · have hgap : 0 < f x - z := sub_pos.mpr (he ▸ hz)
      obtain ⟨n,hn⟩ := ((tendsto_order.mp scale_zero).2 _ hgap).exists
      obtain ⟨i,hi⟩ := hx n
      refine ⟨n,i,hi,?_⟩
      have h1 := (((L n).valid i).2.1 x (hm n i hi)).2
      have h2 := (ha n i (active y _ _ hi)).2.1
      linarith
  have hlsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro z
    rw [isOpen_sigma_iff]
    intro r
    let U : {v : ℕ × ℕ // z < a v.1 v.2} → Set (K r) :=
      fun v => Subtype.val ⁻¹' {w | w v.1 = true}
    have he : Sigma.mk r ⁻¹' (g ⁻¹' Ioi z) = ⋃ v, U v := by
      ext w
      constructor
      · intro hw
        obtain ⟨n,i,hi,hzi⟩ := happrox ⟨r,w⟩ z hw
        exact mem_iUnion.mpr ⟨⟨(n,i),hzi⟩,hi⟩
      · intro hw
        obtain ⟨⟨⟨n,i⟩,hzi⟩,hi⟩ := mem_iUnion.mp hw
        exact hzi.trans_le (hbound ⟨r,w⟩ n i hi)
    rw [he]
    exact isOpen_iUnion fun v => (bit_open v.1 true).preimage continuous_subtype_val
  have hgGood : Good (range g) :=
    ⟨Y, inferInstance, inferInstance, compact_sigma, inferInstance, g, hginj, rfl, hlsc⟩
  let R := D \ range g
  have hR : R.Countable := hDc.mono sdiff_subset
  have hsplit : range f ∪ D = range g ∪ R := by
    ext z
    constructor
    · intro hz
      by_cases hh : z ∈ range g
      · exact Or.inl hh
      · exact Or.inr ⟨hz.resolve_left (fun h => hh (hcover h)),hh⟩
    · rintro (h | h)
      · exact htarget h
      · exact Or.inr h.1
  rw [hsplit]
  exact good_union _ _ disjoint_sdiff_right hgGood (good_of_countable _ hR)

theorem coding_core (B D : Set ℝ) (hB : MeasurableSet B)
    (hBD : Disjoint B D) (hD : D.Countable)
    (hbelow : ∀ b ∈ B, ∀ u < b, ∃ q < b, (D ∩ Ioo u q).Infinite) : Good (B ∪ D) := by
  let rt : TopologicalSpace ℝ := inferInstance
  obtain ⟨t, hle, hpol, hclosed, _⟩ := hB.isClopenable
  let tB : TopologicalSpace B := @instTopologicalSpaceSubtype ℝ (fun x => x ∈ B) t
  have hp : @PolishSpace B tB := @IsClosed.polishSpace ℝ t hpol B hclosed
  obtain ⟨r, hr, hpr, hcl⟩ := @polish_clopen_basis B tB hp
  have hcont : @Continuous B ℝ r rt Subtype.val := by
    have h0 : @Continuous B ℝ tB t Subtype.val := @continuous_subtype_val ℝ t _
    apply (@continuous_def B ℝ r rt Subtype.val).mpr
    intro U hU
    exact hr _ ((@continuous_def B ℝ tB t Subtype.val).mp h0 U (hle _ hU))
  obtain ⟨m, hm, hc⟩ := hpr.toIsCompletelyMetrizableSpace.complete
  have hd : ∀ (x : B) (u : ℝ), u < (x : ℝ) → ∃ q < (x : ℝ), (D ∩ Ioo u q).Infinite :=
    fun x => hbelow x x.2
  have hd' : Disjoint (range (Subtype.val : B → ℝ)) D := by
    rwa [Subtype.range_coe]
  have finish (τ : TopologicalSpace B) (he : m.toUniformSpace.toTopologicalSpace = τ)
      (hs : @SecondCountableTopology B τ)
      (hW : ∀ (V : Set B), IsOpen[τ] V → ∀ x ∈ V,
        ∃ W : Set B, @IsClopen B τ W ∧ x ∈ W ∧ W ⊆ V)
      (hf : @Continuous B ℝ τ rt Subtype.val) : Good (B ∪ D) := by
    subst τ
    simpa only [Subtype.range_coe] using
      @compact_coding B m hc hs hW Subtype.val hf Subtype.val_injective D hd' hD hd
  exact finish r hm hpr.toSecondCountableTopology hcl hcont

theorem core (A : Set ℝ) (hA : MeasurableSet A)
    (hcond : ∀ a ∈ A, ∀ ε > 0, ¬ (A ∩ Ioo (a - ε) a).Countable) : Good A := by
  obtain ⟨D, hDA, hDc, hD⟩ := reservoir A
  have h := coding_core (A \ D) D (hA.diff hDc.measurableSet)
    disjoint_sdiff_left hDc (fun b hb u hu => hD u b (by
      have hh := hcond b hb.1 (b-u) (sub_pos.mpr hu)
      rwa [sub_sub_cancel] at hh))
  rwa [sdiff_union_self, union_eq_left.2 hDA] at h

theorem good_of_measurable (A : Set ℝ) (hA : MeasurableSet A) : Good A := by
  have hc := leftBad_countable A
  have hsplit : A = (A \ leftBad A) ∪ leftBad A := by
    rw [sdiff_union_self, union_eq_left.2 (fun x hx => hx.1)]
  rw [hsplit]
  refine good_union _ _ disjoint_sdiff_left ?_ (good_of_countable _ hc)
  refine core _ (hA.diff hc.measurableSet) ?_
  intro a ha ε hε hcount
  apply ha.2
  refine ⟨ha.1, ε, hε, ?_⟩
  refine (hcount.union (hc.mono (inter_subset_left (t := Ioo (a - ε) a)))).mono ?_
  intro x hx
  by_cases hxb : x ∈ leftBad A
  · exact Or.inr ⟨hxb, hx.2⟩
  · exact Or.inl ⟨⟨hx.1, hxb⟩, hx.2⟩

end OMA.P_mo_491619

theorem OMA.solution : type_of% @OMA.S_mo_491619.main := fun A hA =>
  OMA.P_mo_491619.transport A (OMA.P_mo_491619.good_of_measurable A hA)

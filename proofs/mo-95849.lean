import OMAStatements.S_mo_95849

open scoped Classical

namespace MO95849Proof

open OMA.S_mo_95849

/-! ### Part 1: Counting `G(n, m)` and component-consistent vertex colorings -/

private lemma edgeFinset_fromEdgeSet_eq {n : ℕ} (E : Finset (Sym2 (Fin n)))
    {inst : Fintype (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet}
    (hdiag : ∀ e ∈ E, ¬e.IsDiag) :
    @SimpleGraph.edgeFinset (Fin n) (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))) inst = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hdiag e h⟩⟩

private lemma card_gnm (n m : ℕ) : (gnm n m).card = (n.choose 2).choose m := by
  unfold gnm
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [← htop, ← Finset.card_powersetCard m (⊤ : SimpleGraph (Fin n)).edgeFinset]
  refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rw [Finset.mem_powersetCard]
    exact ⟨SimpleGraph.edgeFinset_subset_edgeFinset.mpr le_top, hG⟩
  · intro G₁ _ G₂ _ h
    exact SimpleGraph.edgeFinset_inj.mp h
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    have hdiag : ∀ e ∈ E, ¬e.IsDiag := fun e he =>
      SimpleGraph.not_isDiag_of_mem_edgeFinset (hE.1 he)
    refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))), ?_,
      edgeFinset_fromEdgeSet_eq E hdiag⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [edgeFinset_fromEdgeSet_eq E hdiag]
    exact hE.2

private def sameColorGraph {n k : ℕ} (f : Fin n → Fin k) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ f u = f v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma edgeFinset_sameColorGraph_card {n k : ℕ} (f : Fin n → Fin k) :
    (sameColorGraph f).edgeFinset.card =
      ∑ j : Fin k, (Finset.univ.filter fun v : Fin n => f v = j).card.choose 2 := by
  let part : Fin k → Finset (Sym2 (Fin n)) := fun j =>
    (sameColorGraph f).edgeFinset.filter fun e => ∃ v ∈ e, f v = j
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) part := by
    intro j₁ _ j₂ _ hj
    simp only [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [part, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
    rcases e with ⟨u, v⟩
    have hadj : (sameColorGraph f).Adj u v := he₁.1
    rcases he₁.2 with ⟨a, ha, ha1⟩
    rcases he₂.2 with ⟨b, hb, hb2⟩
    simp only [Sym2.mem_iff] at ha hb
    have hu : f u = f v := hadj.2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hj (ha1.symm.trans hb2)
    · exact hj (ha1.symm.trans (hu.trans hb2))
    · exact hj (ha1.symm.trans (hu.symm.trans hb2))
    · exact hj (ha1.symm.trans hb2)
  have hbi : (sameColorGraph f).edgeFinset = Finset.univ.biUnion part := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    constructor
    · intro he
      rcases e with ⟨u, v⟩
      exact ⟨f u, he, u, Sym2.mem_mk_left u v, rfl⟩
    · rintro ⟨_, he, _⟩
      exact he
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => ?_
  let S := Finset.univ.filter fun v : Fin n => f v = j
  have htop_card : (⊤ : SimpleGraph {v : Fin n // v ∈ S}).edgeFinset.card = S.card.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
  rw [← htop_card]
  symm
  refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have huv : u ≠ v := fun h => he (Subtype.ext h)
    simp only [part, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.map_mk]
    refine ⟨⟨huv, ?_⟩, u, Sym2.mem_mk_left u v, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hu.trans hv.symm
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hu
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    simp only [part, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases e with ⟨u, v⟩
    have hadj : u ≠ v ∧ f u = f v := he.1
    rcases he.2 with ⟨w, hw, hwj⟩
    have huS : u ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hwj
      · exact hadj.2.trans hwj
    have hvS : v ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hadj.2.symm.trans hwj
      · exact hwj
    refine ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact fun h => hadj.1 (congrArg Subtype.val h)

private lemma count_graphs_consistent_with_coloring {n m k : ℕ} (f : Fin n → Fin k) :
    ((gnm n m).filter fun G => ∀ u v, G.Adj u v → f u = f v).card =
      (∑ j : Fin k, (Finset.univ.filter fun v : Fin n => f v = j).card.choose 2).choose m := by
  rw [← edgeFinset_sameColorGraph_card f, ← Finset.card_powersetCard m (sameColorGraph f).edgeFinset]
  refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, gnm, Finset.mem_univ, true_and] at hG
    rw [Finset.mem_powersetCard]
    refine ⟨SimpleGraph.edgeFinset_subset_edgeFinset.mpr ?_, hG.1⟩
    intro u v huv
    dsimp [sameColorGraph]
    exact ⟨G.ne_of_adj huv, hG.2 u v huv⟩
  · intro G₁ _ G₂ _ h
    exact SimpleGraph.edgeFinset_inj.mp h
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
    have hdiag : ∀ e ∈ E, ¬e.IsDiag := fun e he =>
      SimpleGraph.not_isDiag_of_mem_edgeFinset (hE.1 he)
    refine ⟨G, ?_, edgeFinset_fromEdgeSet_eq E hdiag⟩
    simp only [Finset.mem_filter, gnm, Finset.mem_univ, true_and]
    refine ⟨by rw [edgeFinset_fromEdgeSet_eq E hdiag]; exact hE.2, fun u v huv => ?_⟩
    have he : s(u, v) ∈ (sameColorGraph f).edgeFinset := by
      have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      rw [edgeFinset_fromEdgeSet_eq E hdiag] at hmem
      exact hE.1 hmem
    rw [SimpleGraph.mem_edgeFinset] at he
    dsimp [sameColorGraph] at he
    exact he.2

private lemma double_count_colorings (n m k : ℕ) :
    ∑ G ∈ gnm n m, k ^ (Fintype.card G.ConnectedComponent) =
      ∑ f : Fin n → Fin k,
        (∑ j : Fin k, (Finset.univ.filter fun v : Fin n => f v = j).card.choose 2).choose m := by
  have hpow : ∀ G : SimpleGraph (Fin n),
      k ^ (Fintype.card G.ConnectedComponent) =
        (Finset.univ.filter fun f : Fin n → Fin k => ∀ u v, G.Adj u v → f u = f v).card := by
    intro G
    have hcard : (Fintype.card (G.ConnectedComponent → Fin k)) = k ^ Fintype.card G.ConnectedComponent := by
      simp
    rw [← hcard, ← Finset.card_univ]
    refine Finset.card_bij (fun φ _ v => φ (G.connectedComponentMk v)) ?_ ?_ ?_
    · intro φ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv
      exact congrArg φ (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable)
    · intro φ₁ _ φ₂ _ h
      funext c
      refine c.ind fun v => ?_
      exact congrFun h v
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hreach : ∀ {u v}, G.Reachable u v → f u = f v := by
        intro u v huv
        obtain ⟨p⟩ := huv
        induction p with
        | nil => rfl
        | cons hadj _ ih => exact (hf _ _ hadj).trans ih
      refine ⟨Quot.lift f (fun _ _ h => hreach h), Finset.mem_univ _, rfl⟩
  conv_lhs =>
    arg 2
    ext G
    rw [hpow, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.card_filter]
  exact count_graphs_consistent_with_coloring f

/-! ### Part 2: Grouping colorings by image and multinomial fiber counts -/

private lemma sum_colorings_by_surjective (n m k : ℕ) :
    ∑ f : Fin n → Fin k,
        (∑ j : Fin k, (Finset.univ.filter fun v : Fin n => f v = j).card.choose 2).choose m =
      ∑ r ∈ Finset.range (n + 1), k.choose r *
        ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin r => Function.Surjective g),
          (∑ i : Fin r, (Finset.univ.filter fun v : Fin n => g v = i).card.choose 2).choose m := by
  let imgs : Finset (Finset (Fin k)) := Finset.univ
  have hpart : (Finset.univ : Finset (Fin n → Fin k)) =
      imgs.biUnion (fun I => Finset.univ.filter fun f : Fin n → Fin k => Finset.image f Finset.univ = I) := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, imgs]
    exact ⟨Finset.image f Finset.univ, rfl⟩
  have hdisj : Set.PairwiseDisjoint imgs
      (fun I => Finset.univ.filter fun f : Fin n → Fin k => Finset.image f Finset.univ = I) := by
    intro I₁ _ I₂ _ hI
    simp only [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [Finset.mem_filter] at hf₁ hf₂
    exact hI (hf₁.2.symm.trans hf₂.2)
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  let partByCard : ℕ → Finset (Finset (Fin k)) := fun r =>
    (Finset.univ : Finset (Fin k)).powersetCard r
  have himgs : imgs = (Finset.range (n + 1)).biUnion partByCard ∪
      (imgs.filter fun I => n < I.card) := by
    ext I
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, partByCard,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter, imgs, Finset.mem_univ]
    constructor
    · intro _
      by_cases hle : I.card ≤ n
      · left; exact ⟨I.card, Nat.lt_succ_of_le hle, rfl⟩
      · right; exact Nat.lt_of_not_ge hle
    · intro _; trivial
  have hzero_tail : ∀ I ∈ imgs.filter (fun I => n < I.card),
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Finset.image f Finset.univ = I),
        (∑ j : Fin k, (Finset.univ.filter fun v : Fin n => f v = j).card.choose 2).choose m) = 0 := by
    intro I hI
    simp only [Finset.mem_filter, imgs, Finset.mem_univ, true_and] at hI
    have hempty : Finset.univ.filter (fun f : Fin n → Fin k => Finset.image f Finset.univ = I) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _ heq
      have hcard := congrArg Finset.card heq
      have hle : (Finset.image f Finset.univ).card ≤ n := by
        calc (Finset.image f Finset.univ).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Fintype.card_fin n
      omega
    rw [hempty, Finset.sum_empty]
  have hdisj_union : Disjoint ((Finset.range (n + 1)).biUnion partByCard) (imgs.filter fun I => n < I.card) := by
    rw [Finset.disjoint_left]
    intro I hI₁ hI₂
    simp only [Finset.mem_biUnion, Finset.mem_range, partByCard, Finset.mem_powersetCard] at hI₁
    simp only [Finset.mem_filter] at hI₂
    rcases hI₁ with ⟨r, hr, _, rfl⟩
    omega
  have hdisj_range : Set.PairwiseDisjoint (Finset.range (n + 1)) partByCard := by
    intro r₁ _ r₂ _ hr
    simp only [Function.onFun, Finset.disjoint_left]
    intro I hI₁ hI₂
    simp only [partByCard, Finset.mem_powersetCard] at hI₁ hI₂
    exact hr (hI₁.2.symm.trans hI₂.2)
  rw [himgs, Finset.sum_union hdisj_union, Finset.sum_eq_zero hzero_tail, add_zero,
    Finset.sum_biUnion hdisj_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have heach : ∀ I ∈ partByCard r,
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => Finset.image f Finset.univ = I),
        (∑ j : Fin k, (Finset.univ.filter fun v : Fin n => f v = j).card.choose 2).choose m) =
      ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin r => Function.Surjective g),
        (∑ i : Fin r, (Finset.univ.filter fun v : Fin n => g v = i).card.choose 2).choose m := by
    intro I hI
    simp only [partByCard, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI
    let eI : Fin r ≃ I := (Fintype.equivFinOfCardEq (by simp [hI])).symm
    symm
    refine Finset.sum_bij (fun g _ v => (eI (g v)).1) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, rfl⟩; exact (eI (g v)).2
      · intro hj
        obtain ⟨v, hv⟩ := hg (eI.symm ⟨j, hj⟩)
        refine ⟨v, ?_⟩
        rw [hv, eI.apply_symm_apply]
    · intro g₁ _ g₂ _ h
      funext v
      have h1 : eI (g₁ v) = eI (g₂ v) := Subtype.ext (congrFun h v)
      exact eI.injective h1
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      let g : Fin n → Fin r := fun v =>
        eI.symm ⟨f v, hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
      refine ⟨g, ?_, ?_⟩
      · intro i
        have hi : (eI i).1 ∈ Finset.image f Finset.univ := by rw [hf]; exact (eI i).2
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
        refine ⟨v, ?_⟩
        dsimp [g]
        have : (⟨f v, hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ v)⟩ : I) = eI i :=
          Subtype.ext hv
        rw [this, eI.symm_apply_apply]
      · funext v
        dsimp [g]
        rw [eI.apply_symm_apply]
    · intro g _
      congr 1
      have hsub : ∑ j : Fin k, (Finset.univ.filter fun v : Fin n => (eI (g v)).1 = j).card.choose 2 =
          ∑ j ∈ I, (Finset.univ.filter fun v : Fin n => (eI (g v)).1 = j).card.choose 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        intro j _ hj
        have hemp : (Finset.univ.filter fun v : Fin n => (eI (g v)).1 = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _ hv
          exact hj (hv ▸ (eI (g v)).2)
        simp [hemp]
      conv_rhs => rw [hsub]
      refine Finset.sum_bij (fun i _ => (eI i).1) (fun i _ => (eI i).2)
        (fun i₁ _ i₂ _ h => eI.injective (Subtype.ext h)) ?_ ?_
      · intro j hj
        exact ⟨eI.symm ⟨j, hj⟩, Finset.mem_univ _, congrArg Subtype.val (eI.apply_symm_apply ⟨j, hj⟩)⟩
      · intro i _
        congr 2
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [h], fun h => eI.injective (Subtype.ext h)⟩
  rw [Finset.sum_congr rfl heach, Finset.sum_const]
  have hcard_part : (partByCard r).card = k.choose r := by
    simp [partByCard, Finset.card_powersetCard]
  rw [hcard_part, smul_eq_mul]

private lemma card_fiberSizes_eq_multinomial :
    ∀ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (a : Fin r → ℕ),
      (∑ i : Fin r, a i) = Fintype.card V →
      (Finset.univ.filter fun g : V → Fin r =>
        ∀ i : Fin r, (Finset.univ.filter fun v : V => g v = i).card = a i).card =
      Nat.multinomial Finset.univ a := by
  intro r
  induction r with
  | zero =>
    intro V _ _ a ha
    have hV0 : Fintype.card V = 0 := by simpa using ha.symm
    have hfilt : Finset.univ.filter (fun g : V → Fin 0 =>
        ∀ i : Fin 0, (Finset.univ.filter fun v : V => g v = i).card = a i) = Finset.univ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i; exact Fin.elim0 i
    rw [hfilt, Finset.card_univ, Fintype.card_fun, hV0, Fintype.card_fin, pow_zero]
    simp [Nat.multinomial]
  | succ r ih =>
    intro V _ _ a ha
    let S₀Finset : Finset (Finset V) := (Finset.univ : Finset V).powersetCard (a 0)
    let fibers : Finset V → Finset (V → Fin (r + 1)) := fun S =>
      Finset.univ.filter fun g : V → Fin (r + 1) =>
        (Finset.univ.filter fun v : V => g v = 0) = S ∧
        (∀ i : Fin r, (Finset.univ.filter fun v : V => g v = i.succ).card = a i.succ)
    have hbi : (Finset.univ.filter fun g : V → Fin (r + 1) =>
        ∀ i : Fin (r + 1), (Finset.univ.filter fun v : V => g v = i).card = a i) =
        S₀Finset.biUnion fibers := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        S₀Finset, Finset.mem_powersetCard, Finset.subset_univ, fibers]
      constructor
      · intro hg
        refine ⟨Finset.univ.filter fun v : V => g v = 0, hg 0, rfl, fun i => hg i.succ⟩
      · rintro ⟨S, hScard, hS, hi⟩ i
        refine Fin.cases ?_ ?_ i
        · rw [hS]; exact hScard
        · exact hi
    have hdisj : Set.PairwiseDisjoint S₀Finset fibers := by
      intro S₁ _ S₂ _ hS
      simp only [Function.onFun, Finset.disjoint_left]
      intro g hg₁ hg₂
      simp only [fibers, Finset.mem_filter] at hg₁ hg₂
      exact hS (hg₁.2.1.symm.trans hg₂.2.1)
    rw [hbi, Finset.card_biUnion hdisj]
    have hsum_eq : ∑ S ∈ S₀Finset, (fibers S).card =
        ∑ _ ∈ S₀Finset, Nat.multinomial Finset.univ (fun i : Fin r => a i.succ) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [S₀Finset, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let V' := {v : V // v ∉ S}
      have hcardV' : ∑ i : Fin r, a i.succ = Fintype.card V' := by
        have hsum_split : ∑ i : Fin (r + 1), a i = a 0 + ∑ i : Fin r, a i.succ := Fin.sum_univ_succ a
        have hV'c : Fintype.card V' = Fintype.card V - S.card := by
          simp [V', Fintype.card_subtype_compl]
        omega
      rw [← ih (fun i : Fin r => a i.succ) hcardV']
      have hg0 : ∀ g ∈ fibers S, ∀ v : V', g v.1 ≠ 0 := by
        intro g hg v h0
        simp only [fibers, Finset.mem_filter] at hg
        have hvS : v.1 ∈ Finset.univ.filter (fun u : V => g u = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hg.2.1] at hvS
        exact v.2 hvS
      refine Finset.card_bij
        (fun g hg v => (g v.1).pred (hg0 g hg v)) ?_ ?_ ?_
      · intro g hg
        simp only [fibers, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        intro i
        rw [← hg.2 i]
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have := congrArg Fin.succ hv
          simpa using this
        · intro v₁ _ v₂ _ h
          exact Subtype.ext h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have huS : u ∉ S := by
            intro hin
            rw [← hg.1] at hin
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hin
            rw [hin] at hu
            exact Fin.succ_ne_zero i hu.symm
          refine ⟨⟨u, huS⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Fin.succ_inj.mp
          rw [Fin.succ_pred]
          exact hu
      · intro g₁ hg₁ g₂ hg₂ h
        funext v
        by_cases hv : v ∈ S
        · have h1 : v ∈ Finset.univ.filter (fun u : V => g₁ u = 0) := by
            rw [(Finset.mem_filter.mp hg₁).2.1]; exact hv
          have h2 : v ∈ Finset.univ.filter (fun u : V => g₂ u = 0) := by
            rw [(Finset.mem_filter.mp hg₂).2.1]; exact hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h1.trans h2.symm
        · have hval := congrFun h ⟨v, hv⟩
          have hs := congrArg Fin.succ hval
          rw [Fin.succ_pred, Fin.succ_pred] at hs
          exact hs
      · intro g' hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
        let g : V → Fin (r + 1) := fun v => if hv : v ∈ S then 0 else (g' ⟨v, hv⟩).succ
        have hg_mem : g ∈ fibers S := by
          simp only [fibers, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
            by_cases hv : v ∈ S <;> simp [hv]
          · intro i
            rw [← hg' i]
            refine Finset.card_bij (fun v hv => ⟨v, by
              intro hvin
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, hvin, ↓reduceDIte] at hv
              exact Fin.succ_ne_zero i hv.symm⟩) ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              have hvS : v ∉ S := fun hvin => by
                simp only [g, hvin, ↓reduceDIte] at hv
                exact Fin.succ_ne_zero i hv.symm
              simp only [g, hvS, ↓reduceDIte] at hv
              exact Fin.succ_inj.mp hv
            · intro v₁ _ v₂ _ h
              exact congrArg Subtype.val h
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              refine ⟨v.1, ?_, Subtype.ext rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, dif_neg v.2,
                Subtype.coe_eta]
              exact congrArg Fin.succ hv
        refine ⟨g, hg_mem, ?_⟩
        funext v
        simp only [g, dif_neg v.2, Fin.pred_succ, Subtype.coe_eta]
    rw [hsum_eq, Finset.sum_const]
    have hcard_S₀ : S₀Finset.card = (Fintype.card V).choose (a 0) := by
      simp [S₀Finset, Finset.card_powersetCard]
    rw [hcard_S₀, smul_eq_mul, ← ha]
    have hprod_pos : 0 < ∏ i : Fin (r + 1), (a i).factorial :=
      Finset.prod_pos fun i _ => Nat.factorial_pos (a i)
    apply Nat.mul_left_cancel hprod_pos
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (r + 1))) a
    have hspec' := Nat.multinomial_spec (Finset.univ : Finset (Fin r)) (fun i : Fin r => a i.succ)
    rw [hspec]
    have hle : a 0 ≤ ∑ i : Fin (r + 1), a i := by
      rw [Fin.sum_univ_succ]; exact Nat.le_add_right _ _
    have hsub : ∑ i : Fin (r + 1), a i - a 0 = ∑ i : Fin r, a i.succ := by
      rw [Fin.sum_univ_succ]; omega
    calc (∏ i : Fin (r + 1), (a i).factorial) *
          ((∑ i : Fin (r + 1), a i).choose (a 0) * Nat.multinomial Finset.univ (fun i : Fin r => a i.succ))
        = ((∑ i : Fin (r + 1), a i).choose (a 0) * (a 0).factorial) *
            ((∏ i : Fin r, (a i.succ).factorial) * Nat.multinomial Finset.univ (fun i : Fin r => a i.succ)) := by
          rw [Fin.prod_univ_succ]; ring
      _ = ((∑ i : Fin (r + 1), a i).choose (a 0) * (a 0).factorial) * (∑ i : Fin r, a i.succ).factorial := by
          rw [hspec']
      _ = (∑ i : Fin (r + 1), a i).choose (a 0) * (a 0).factorial * (∑ i : Fin (r + 1), a i - a 0).factorial := by
          rw [hsub]
      _ = (∑ i : Fin (r + 1), a i).factorial := Nat.choose_mul_factorial_mul_factorial hle

private lemma sum_surjective_eq_posCompositions (n m r : ℕ) :
    (∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin r => Function.Surjective g),
        (((∑ i : Fin r, (Finset.univ.filter fun v : Fin n => g v = i).card.choose 2).choose m : ℕ) : ℚ)) =
      ∑ a ∈ posCompositions n r,
        ((n.factorial : ℚ) / ∏ j : Fin r, ((a j).factorial : ℚ)) *
          (((∑ j : Fin r, (a j).choose 2).choose m : ℕ) : ℚ) := by
  let fiberSizes : (Fin n → Fin r) → Fin r → ℕ := fun g j =>
    (Finset.univ.filter fun v : Fin n => g v = j).card
  let surjSet := Finset.univ.filter (fun g : Fin n → Fin r => Function.Surjective g)
  have hpart : surjSet = (posCompositions n r).biUnion
      (fun a => surjSet.filter fun g => fiberSizes g = a) := by
    ext g
    simp only [surjSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      posCompositions, Finset.mem_image]
    constructor
    · intro hg
      refine ⟨fiberSizes g, ⟨⟨?_, ?_, ?_⟩, hg, rfl⟩⟩
      · let aFin : Fin r → Fin (n + 1) := fun j =>
          ⟨fiberSizes g j, Nat.lt_succ_of_le (by
            simpa [fiberSizes] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun v => g v = j)))⟩
        exact ⟨aFin, rfl⟩
      · intro j
        obtain ⟨v, hv⟩ := hg j
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      · have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
          (t := (Finset.univ : Finset (Fin r))) (f := g) (fun v _ => Finset.mem_univ _)
        simpa [fiberSizes] using this.symm
    · rintro ⟨a, ⟨_, hpos, _⟩, _, ha⟩ j
      have hcard : 0 < (Finset.univ.filter fun v : Fin n => g v = j).card := by
        have := congrFun ha j
        simpa [fiberSizes, this] using hpos j
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
      exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  have hdisj : Set.PairwiseDisjoint (posCompositions n r)
      (fun a => surjSet.filter fun g => fiberSizes g = a) := by
    intro a₁ _ a₂ _ ha
    simp only [Function.onFun, Finset.disjoint_left]
    intro g hg₁ hg₂
    simp only [Finset.mem_filter] at hg₁ hg₂
    exact ha (hg₁.2.symm.trans hg₂.2)
  change (∑ g ∈ surjSet,
      (((∑ i : Fin r, (Finset.univ.filter fun v : Fin n => g v = i).card.choose 2).choose m : ℕ) : ℚ)) = _
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_spec := (Finset.mem_filter.mp ha).2
  have hconst : ∀ g ∈ surjSet.filter (fun g => fiberSizes g = a),
      (((∑ i : Fin r, (Finset.univ.filter fun v : Fin n => g v = i).card.choose 2).choose m : ℕ) : ℚ) =
      (((∑ j : Fin r, (a j).choose 2).choose m : ℕ) : ℚ) := by
    intro g hg
    have heq : ∀ i : Fin r, (Finset.univ.filter fun v : Fin n => g v = i).card = a i :=
      congrFun (Finset.mem_filter.mp hg).2
    simp_rw [heq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt_eq : surjSet.filter (fun g => fiberSizes g = a) =
      Finset.univ.filter (fun g : Fin n → Fin r =>
        ∀ i : Fin r, (Finset.univ.filter fun v : Fin n => g v = i).card = a i) := by
    ext g
    simp only [surjSet, Finset.mem_filter, Finset.mem_univ, true_and, fiberSizes]
    constructor
    · rintro ⟨_, hg⟩; exact fun i => congrFun hg i
    · intro hg
      refine ⟨fun j => ?_, funext hg⟩
      have hpos : 0 < (Finset.univ.filter fun v : Fin n => g v = j).card := by
        rw [hg j]; exact ha_spec.1 j
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  rw [hfilt_eq, card_fiberSizes_eq_multinomial r a (by simpa using ha_spec.2)]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin r)) a
  rw [ha_spec.2] at hspec
  have hspecQ : (∏ j : Fin r, ((a j).factorial : ℚ)) * ((Nat.multinomial Finset.univ a : ℕ) : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast hspec
  have hprod_ne : (∏ j : Fin r, ((a j).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact eq_div_of_mul_eq hprod_ne (by linarith)

/-! ### Part 3: Polynomial inversion with unsigned Stirling numbers of the first kind -/

private noncomputable def fallingPoly (r : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))

private lemma fallingPoly_coeff (r c : ℕ) :
    (fallingPoly r).coeff c =
      if c ≤ r then (-1 : ℚ) ^ (r - c) * ((Nat.stirlingFirst r c : ℕ) : ℚ) else 0 := by
  induction r generalizing c with
  | zero =>
    unfold fallingPoly
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    rcases c with _ | c
    · simp
    · simp
  | succ r ih =>
    have hmul : fallingPoly (r + 1) = fallingPoly r * (Polynomial.X - Polynomial.C (r : ℚ)) := by
      unfold fallingPoly
      rw [Finset.prod_range_succ]
    rw [hmul, mul_sub, Polynomial.coeff_sub]
    rcases c with _ | c
    · simp only [Nat.zero_le, ↓reduceIte, tsub_zero, Nat.stirlingFirst_succ_zero, Nat.cast_zero,
        mul_zero, Polynomial.coeff_mul_C]
      have hx0 : (fallingPoly r * Polynomial.X).coeff 0 = 0 := by simp
      rw [hx0, zero_sub, ih 0]
      simp only [Nat.zero_le, ↓reduceIte, tsub_zero]
      rcases r with _ | r
      · simp
      · simp [Nat.stirlingFirst_succ_zero]
    · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      by_cases hcr : c ≤ r
      · simp only [Nat.succ_le_succ hcr, ↓reduceIte]
        have heq1 : (fallingPoly r).coeff c = (-1 : ℚ) ^ (r - c) * (Nat.stirlingFirst r c : ℚ) := by
          rw [ih c]; simp [hcr]
        have heq2 : (fallingPoly r).coeff (c + 1) =
            (-1 : ℚ) ^ (r - (c + 1)) * (Nat.stirlingFirst r (c + 1) : ℚ) := by
          rw [ih (c + 1)]
          by_cases hcr1 : c + 1 ≤ r
          · simp [hcr1]
          · have hlt : r < c + 1 := Nat.lt_of_not_ge hcr1
            simp [hcr1, Nat.stirlingFirst_eq_zero_of_lt hlt]
        have hstep : r + 1 - (c + 1) = r - c := by omega
        rw [heq1, heq2, hstep, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
        by_cases hcr1 : c + 1 ≤ r
        · have hpow : (-1 : ℚ) ^ (r - c) = -((-1 : ℚ) ^ (r - (c + 1))) := by
            have : r - c = (r - (c + 1)) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [hpow]; ring
        · have hlt : r < c + 1 := Nat.lt_of_not_ge hcr1
          rw [Nat.stirlingFirst_eq_zero_of_lt hlt]
          simp [mul_zero]
      · have hgt : ¬ c + 1 ≤ r + 1 := by omega
        have hgt1 : ¬ c + 1 ≤ r := by omega
        simp only [hgt, ↓reduceIte]
        rw [ih c, ih (c + 1)]
        simp [hcr, hgt1]

private lemma fallingPoly_eval_nat (k r : ℕ) :
    (fallingPoly r).eval (k : ℚ) = ((k.choose r : ℕ) : ℚ) * (r.factorial : ℚ) := by
  have hdesc : ∀ r : ℕ, ∏ i ∈ Finset.range r, ((k : ℚ) - (i : ℚ)) = ((k.descFactorial r : ℕ) : ℚ) := by
    intro r'
    induction r' with
    | zero => simp
    | succ r' ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hrk : r' ≤ k
      · have hsub : ((k - r' : ℕ) : ℚ) = (k : ℚ) - (r' : ℚ) := by
          rw [Nat.cast_sub hrk]
        rw [Nat.cast_mul, hsub]; ring
      · have hlt : k < r' := Nat.lt_of_not_ge hrk
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        simp
  unfold fallingPoly
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hdesc r, Nat.descFactorial_eq_factorial_mul_choose k r]
  push_cast
  ring

private lemma poly_eq_of_nat_eval_eq (P Q : Polynomial ℚ)
    (h : ∀ k : ℕ, P.eval (k : ℚ) = Q.eval (k : ℚ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let d := (P - Q).natDegree
  let S := (Finset.range (d + 1)).image (fun k : ℕ => (k : ℚ))
  have hsub_roots : S ⊆ (P - Q).roots.toFinset := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub]
    simp [h k]
  have hcardS : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle : S.card ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub_roots
  have hroots_le : (P - Q).roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q))
  omega

private lemma card_gnm_components_eq (n m c : ℕ) :
    (((gnm n m).filter fun G => Fintype.card G.ConnectedComponent = c).card : ℚ) =
      ∑ r ∈ Finset.Icc c n,
        ((((-1 : ℚ) ^ (r - c)) * ((Nat.stirlingFirst r c : ℕ) : ℚ)) / (r.factorial : ℚ)) *
          ∑ a ∈ posCompositions n r,
            ((n.factorial : ℚ) / ∏ j : Fin r, ((a j).factorial : ℚ)) *
              (((∑ j : Fin r, (a j).choose 2).choose m : ℕ) : ℚ) := by
  let C : ℕ → ℕ := fun c' => ((gnm n m).filter fun G => Fintype.card G.ConnectedComponent = c').card
  let M : ℕ → ℚ := fun r => ∑ a ∈ posCompositions n r,
    ((n.factorial : ℚ) / ∏ j : Fin r, ((a j).factorial : ℚ)) *
      (((∑ j : Fin r, (a j).choose 2).choose m : ℕ) : ℚ)
  have hcomp_le : ∀ G : SimpleGraph (Fin n), Fintype.card G.ConnectedComponent ≤ n := by
    intro G
    calc Fintype.card G.ConnectedComponent ≤ Fintype.card (Fin n) :=
          Fintype.card_le_of_surjective G.connectedComponentMk Quot.mk_surjective
      _ = n := Fintype.card_fin n
  have heval : ∀ k : ℕ,
      (∑ c' ∈ Finset.range (n + 1), (C c' : ℚ) * (k : ℚ) ^ c') =
      ∑ r ∈ Finset.range (n + 1), ((k.choose r : ℕ) : ℚ) * M r := by
    intro k
    have hL : (∑ c' ∈ Finset.range (n + 1), C c' * k ^ c') =
        ∑ G ∈ gnm n m, k ^ Fintype.card G.ConnectedComponent := by
      have hbi : gnm n m = (Finset.range (n + 1)).biUnion
          (fun c' => (gnm n m).filter fun G => Fintype.card G.ConnectedComponent = c') := by
        ext G
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hG
          exact ⟨Fintype.card G.ConnectedComponent, Nat.lt_succ_of_le (hcomp_le G), hG, rfl⟩
        · rintro ⟨_, _, hG, _⟩; exact hG
      have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1))
          (fun c' => (gnm n m).filter fun G => Fintype.card G.ConnectedComponent = c') := by
        intro c₁ _ c₂ _ hc
        simp only [Function.onFun, Finset.disjoint_left]
        intro G h₁ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        exact hc (h₁.2.symm.trans h₂.2)
      conv_rhs => rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hconst : ∀ G ∈ (gnm n m).filter (fun G => Fintype.card G.ConnectedComponent = c'),
          k ^ Fintype.card G.ConnectedComponent = k ^ c' := fun G hG => by
        rw [(Finset.mem_filter.mp hG).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hLQ : (∑ c' ∈ Finset.range (n + 1), (C c' : ℚ) * (k : ℚ) ^ c') =
        ((∑ G ∈ gnm n m, k ^ Fintype.card G.ConnectedComponent : ℕ) : ℚ) := by
      rw [← hL]
      push_cast
      rfl
    rw [hLQ, double_count_colorings n m k, sum_colorings_by_surjective n m k]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    exact sum_surjective_eq_posCompositions n m r
  let P : Polynomial ℚ := ∑ c' ∈ Finset.range (n + 1), Polynomial.C (C c' : ℚ) * Polynomial.X ^ c'
  let Q : Polynomial ℚ := ∑ r ∈ Finset.range (n + 1),
    Polynomial.C (M r / (r.factorial : ℚ)) * fallingPoly r
  have hPQ : P = Q := by
    apply poly_eq_of_nat_eval_eq
    intro k
    simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, fallingPoly_eval_nat]
    rw [heval k]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    field_simp [hrf]
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff c) hPQ
  simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  have hLHS : (∑ x ∈ Finset.range (n + 1), (C x : ℚ) * if c = x then 1 else 0) = (C c : ℚ) := by
    by_cases hcn : c ≤ n
    · rw [Finset.sum_eq_single c]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hcn)) hnot
    · have hlt : n < c := Nat.lt_of_not_ge hcn
      have hzero : C c = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro G _ hc
        linarith [hcomp_le G]
      rw [hzero, Nat.cast_zero, Finset.sum_eq_zero]
      intro x hx
      have hx_ne : c ≠ x := by
        have := Finset.mem_range.mp hx
        omega
      simp [hx_ne]
  rw [hLHS] at hcoeff
  rw [hcoeff]
  by_cases hcn : c ≤ n
  · have hsplit : Finset.range (n + 1) = Finset.range c ∪ Finset.Icc c n := by
      ext r
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range c) (Finset.Icc c n) := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_range, Finset.mem_Icc] at hr₁ hr₂
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero1 : ∑ r ∈ Finset.range c, M r / (r.factorial : ℚ) * (fallingPoly r).coeff c = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hlt : ¬ c ≤ r := by
        have := Finset.mem_range.mp hr
        omega
      rw [fallingPoly_coeff r c]
      simp [hlt]
    rw [hzero1, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hcr : c ≤ r := (Finset.mem_Icc.mp hr).1
    rw [fallingPoly_coeff r c]
    simp only [hcr, ↓reduceIte]
    ring
  · have hIcc : Finset.Icc c n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hlt : ¬ c ≤ r := by
      have := Finset.mem_range.mp hr
      omega
    rw [fallingPoly_coeff r c]
    simp [hlt]

/-! ### Part 4: Spanning forests and minimum edge deletion to acyclicity -/

private lemma exists_spanning_forest {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.IsAcyclic ∧ (∀ u v, H.Reachable u v ↔ G.Reachable u v) := by
  obtain ⟨H, _, hmax⟩ :=
    SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic (bot_le : (⊥ : SimpleGraph (Fin n)) ≤ G)
      SimpleGraph.isAcyclic_bot
  refine ⟨H, hmax.prop.1, hmax.prop.2, fun u v => ⟨fun h => h.mono hmax.prop.1, fun h => ?_⟩⟩
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have habH : H.Reachable a b := by
      by_contra hnreach
      have hsup_le : H ⊔ SimpleGraph.edge a b ≤ G := by
        refine sup_le hmax.prop.1 ?_
        intro x y hxy
        rw [SimpleGraph.edge_adj a b x y] at hxy
        rcases hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hab
        · exact hab.symm
      have hsup_acyc : (H ⊔ SimpleGraph.edge a b).IsAcyclic :=
        hmax.prop.2.sup_edge_of_not_reachable hnreach
      have hle_sup := hmax.le_of_ge ⟨hsup_le, hsup_acyc⟩ le_sup_left
      have hadjH : H.Adj a b :=
        hle_sup ((le_sup_right : SimpleGraph.edge a b ≤ H ⊔ SimpleGraph.edge a b)
          ((SimpleGraph.edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, G.ne_of_adj hab⟩))
      exact hnreach hadjH.reachable
    exact habH.trans ih

private lemma card_edgeFinset_add_comp_eq_of_isAcyclic {n : ℕ}
    (H : SimpleGraph (Fin n)) [Fintype H.edgeSet] (hH : H.IsAcyclic) :
    H.edgeFinset.card + Nat.card H.ConnectedComponent = n := by
  rw [Nat.card_eq_fintype_card]
  have htree : ∀ c : H.ConnectedComponent,
      c.toSimpleGraph.edgeFinset.card + 1 = Fintype.card c.supp := fun c => by
    have heq := (hH.isTree_connectedComponent c).card_edgeFinset
    exact heq.trans (Fintype.card_congr (Equiv.refl _))
  have hsum_tree : (∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) +
      Fintype.card H.ConnectedComponent = ∑ c : H.ConnectedComponent, Fintype.card c.supp := by
    calc (∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) +
          Fintype.card H.ConnectedComponent
        = ∑ c : H.ConnectedComponent, (c.toSimpleGraph.edgeFinset.card + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ c : H.ConnectedComponent, Fintype.card c.supp := Finset.sum_congr rfl fun c _ => htree c
  have hsum_V : (∑ c : H.ConnectedComponent, Fintype.card c.supp) = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset H.ConnectedComponent)) (f := H.connectedComponentMk)
      (fun v _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hfib
    refine Eq.trans ?_ hfib.symm
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hsum_E : (∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) = H.edgeFinset.card := by
    let compEdges : H.ConnectedComponent → Finset (Sym2 (Fin n)) := fun c =>
      H.edgeFinset.filter fun e => ∃ v ∈ e, H.connectedComponentMk v = c
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset H.ConnectedComponent) compEdges := by
      intro c₁ _ c₂ _ hc
      simp only [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      simp only [compEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
      rcases e with ⟨u, v⟩
      have hadj : H.Adj u v := he₁.1
      have huv : H.connectedComponentMk u = H.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      rcases he₁.2 with ⟨a, ha, ha1⟩
      rcases he₂.2 with ⟨b, hb, hb2⟩
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hc (ha1.symm.trans hb2)
      · exact hc (ha1.symm.trans (huv.trans hb2))
      · exact hc (ha1.symm.trans (huv.symm.trans hb2))
      · exact hc (ha1.symm.trans hb2)
    have hbi : H.edgeFinset = Finset.univ.biUnion compEdges := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compEdges, Finset.mem_filter]
      constructor
      · intro he
        rcases e with ⟨u, v⟩
        exact ⟨H.connectedComponentMk u, he, u, Sym2.mem_mk_left u v, rfl⟩
      · rintro ⟨_, he, _⟩; exact he
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      simp only [compEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.map_mk]
      refine ⟨he, u, Sym2.mem_mk_left u v, ?_⟩
      exact hu
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      simp only [compEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨u, v⟩
      have hadj : H.Adj u v := he.1
      have huv : H.connectedComponentMk u = H.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      rcases he.2 with ⟨w, hw, hwc⟩
      have hu : u ∈ c.supp := by
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hwc
        · exact huv.trans hwc
      have hv : v ∈ c.supp := huv.symm.trans hu
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact hadj
  linarith

private lemma min_cycle_deletion_iff {n m c k : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ gnm n m) (hmc : m + c = n + k) :
    Fintype.card G.ConnectedComponent = c ↔ IsMinCycleDeletion G k := by
  have hm_eq : G.edgeFinset.card = m := (Finset.mem_filter.mp hG).2
  have hdir : ∀ c' k', Fintype.card G.ConnectedComponent = c' → m + c' = n + k' →
      IsMinCycleDeletion G k' := by
    intro c' k' hc' hmk'
    obtain ⟨H, hHG, hH_acyc, hH_reach⟩ := exists_spanning_forest G
    have hcomp_eq : Fintype.card H.ConnectedComponent = Fintype.card G.ConnectedComponent := by
      refine Fintype.card_congr ?_
      exact
        { toFun := Quot.lift (fun v => G.connectedComponentMk v) (fun _ _ h =>
            SimpleGraph.ConnectedComponent.eq.mpr ((hH_reach _ _).mp h))
          invFun := Quot.lift (fun v => H.connectedComponentMk v) (fun _ _ h =>
            SimpleGraph.ConnectedComponent.eq.mpr ((hH_reach _ _).mpr h))
          left_inv := fun x => x.ind fun _ => rfl
          right_inv := fun x => x.ind fun _ => rfl }
    have hH_euler := card_edgeFinset_add_comp_eq_of_isAcyclic H hH_acyc
    rw [Nat.card_eq_fintype_card, hcomp_eq, hc'] at hH_euler
    have hsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_subset_edgeFinset.mpr hHG
    let E : Finset (Sym2 (Fin n)) := G.edgeFinset \ H.edgeFinset
    have hdel : G.deleteEdges (E : Set (Sym2 (Fin n))) = H := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, E, Finset.mem_sdiff,
        SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨hguv, hnot⟩
        by_contra hnuv
        exact hnot ⟨hguv, hnuv⟩
      · intro hhuv
        exact ⟨hHG hhuv, fun ⟨_, hnuv⟩ => hnuv hhuv⟩
    have hE_card : E.card = k' := by
      have hsdiff : E.card = G.edgeFinset.card - H.edgeFinset.card := by
        dsimp [E]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      rw [hm_eq] at hsdiff
      omega
    refine ⟨⟨E, Finset.sdiff_subset, hdel ▸ hH_acyc, hE_card⟩, ?_⟩
    intro E' hE' hdel_acyc
    let H' := G.deleteEdges (E' : Set (Sym2 (Fin n)))
    have hH'_euler := card_edgeFinset_add_comp_eq_of_isAcyclic H' hdel_acyc
    have hH'_comp : c' ≤ Fintype.card H'.ConnectedComponent := by
      rw [← hc']
      have hle : H' ≤ G := SimpleGraph.deleteEdges_le _
      have hcard := SimpleGraph.ConnectedComponent.card_le_card_of_le hle
      simpa [Nat.card_eq_fintype_card] using hcard
    have hH'_edges : H'.edgeFinset = G.edgeFinset \ E' := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Finset.mem_sdiff,
        SimpleGraph.mem_edgeFinset]
      rfl
    have hH'_card : H'.edgeFinset.card = m - E'.card := by
      rw [hH'_edges, Finset.card_sdiff, Finset.inter_eq_left.mpr hE', hm_eq]
    have hE'_le : E'.card ≤ m := hm_eq ▸ Finset.card_le_card hE'
    have hH'_sum : (m - E'.card) + Fintype.card H'.ConnectedComponent = n := by
      rw [← hH'_card, ← Nat.card_eq_fintype_card]
      exact hH'_euler
    omega
  constructor
  · intro hc
    exact hdir c k hc hmc
  · intro hmin
    let c' := Fintype.card G.ConnectedComponent
    obtain ⟨H, hHG, hH_acyc, hH_reach⟩ := exists_spanning_forest G
    have hcomp_eq : Fintype.card H.ConnectedComponent = c' := by
      refine Fintype.card_congr ?_
      exact
        { toFun := Quot.lift (fun v => G.connectedComponentMk v) (fun _ _ h =>
            SimpleGraph.ConnectedComponent.eq.mpr ((hH_reach _ _).mp h))
          invFun := Quot.lift (fun v => H.connectedComponentMk v) (fun _ _ h =>
            SimpleGraph.ConnectedComponent.eq.mpr ((hH_reach _ _).mpr h))
          left_inv := fun x => x.ind fun _ => rfl
          right_inv := fun x => x.ind fun _ => rfl }
    have hH_euler := card_edgeFinset_add_comp_eq_of_isAcyclic H hH_acyc
    rw [Nat.card_eq_fintype_card, hcomp_eq] at hH_euler
    have hle_m : H.edgeFinset.card ≤ m :=
      hm_eq ▸ Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hHG)
    have hnk : n ≤ m + c' := by omega
    let k' := m + c' - n
    have hmk' : m + c' = n + k' := by omega
    have hmin' := hdir c' k' rfl hmk'
    obtain ⟨⟨E, hEG, hE_acyc, hE_card⟩, hk_min⟩ := hmin
    obtain ⟨⟨E', hE'G, hE'_acyc, hE'_card⟩, hk'_min⟩ := hmin'
    have hle1 : k ≤ k' := hE'_card ▸ hk_min E' hE'G hE'_acyc
    have hle2 : k' ≤ k := hE_card ▸ hk'_min E hEG hE_acyc
    have hk_eq : k = k' := Nat.le_antisymm hle1 hle2
    omega

end MO95849Proof

theorem OMA.solution : type_of% @OMA.S_mo_95849.main := by
  refine ⟨?_, ?_⟩
  · intro n m c _
    unfold OMA.S_mo_95849.componentCountProb OMA.S_mo_95849.exactComponentFormula
    rw [MO95849Proof.card_gnm, MO95849Proof.card_gnm_components_eq, div_eq_mul_inv, mul_comm]
    simp [one_div]
  · intro n m c k G hG hmc
    exact MO95849Proof.min_cycle_deletion_iff G hG hmc

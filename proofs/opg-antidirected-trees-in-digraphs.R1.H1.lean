import OMAReductions.R_opg_antidirected_trees_in_digraphs_R1
open Finset

-- Step H1 of reduction opg-antidirected-trees-in-digraphs.R1 (reductions/opg-antidirected-trees-in-digraphs.R1.lean)
-- Credit: @julianibarz

open OMA.S_opg_antidirected_trees_in_digraphs

theorem OMA.solution : OMA.R_opg_antidirected_trees_in_digraphs_R1.H1 := by
  classical
  intro V _ _ D _ d hdense
  let arcs (S : Finset V) := univ.filter (fun p : V × V =>
    p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2)
  let dense : Finset (Finset V) := univ.filter (fun S => d * S.card < (arcs S).card)
  have hfull : (univ : Finset V) ∈ dense := by
    simpa [dense, arcs] using hdense
  obtain ⟨S, hS, hmin⟩ := exists_min_image dense card ⟨_, hfull⟩
  have hSdense : d * S.card < (arcs S).card := (mem_filter.mp hS).2
  have sparse (B : Finset V) (hB : B ⊂ S) : (arcs B).card ≤ d * B.card := by
    by_contra! h
    have hm := hmin B (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hlt := card_lt_card hB
    omega
  let W := ↥S
  let allArcs := univ.filter (fun p : W × W => D.Adj p.1.val p.2.val)
  have hcount : allArcs.card = (arcs S).card := by
    apply card_bij (fun p _ => (p.1.val, p.2.val))
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, p.1.property, p.2.property,
        (mem_filter.mp hp).2⟩
    · intro p hp q hq heq
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst heq)
      · exact Subtype.ext (congrArg Prod.snd heq)
    · intro p hp
      obtain ⟨_, hp1, hp2, hpD⟩ := mem_filter.mp hp
      refine ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hpD⟩
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq
    (show d * S.card + 1 ≤ allArcs.card by omega)
  let G : Digraph W := ⟨fun a b => (a, b) ∈ A⟩
  have hmap (a b : W) (hab : G.Adj a b) : D.Adj a.val b.val :=
    (mem_filter.mp (hA hab)).2
  refine ⟨W, inferInstance, inferInstance, G, inferInstance,
    ⟨Subtype.val, Subtype.val_injective⟩, hmap, ?_, ?_⟩
  · change (univ.filter (fun p : W × W => p ∈ A)).card = _
    simpa only [filter_univ_mem, W, Fintype.card_coe] using hcard
  · intro R hR
    let B := R.image (fun x : W => x.val)
    have hBsub : B ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact y.property
    have hBne : B ≠ S := by
      intro heq
      apply hR
      apply eq_univ_of_forall
      intro x
      have hx : x.val ∈ B := heq.symm ▸ x.property
      obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
      have : y = x := Subtype.ext hyx
      exact this ▸ hy
    have hsparse := sparse B (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hBne⟩)
    have hBcard : B.card = R.card :=
      card_image_of_injective R Subtype.val_injective
    have hle : (univ.filter (fun p : W × W =>
        p.1 ∈ R ∧ p.2 ∈ R ∧ G.Adj p.1 p.2)).card ≤ (arcs B).card := by
      apply card_le_card_of_injOn (fun p : W × W => (p.1.val, p.2.val))
      · intro p hp
        obtain ⟨_, hp1, hp2, hpG⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_univ _,
          mem_image_of_mem _ hp1, mem_image_of_mem _ hp2, hmap _ _ hpG⟩
      · intro p hp q hq heq
        apply Prod.ext
        · exact Subtype.ext (congrArg Prod.fst heq)
        · exact Subtype.ext (congrArg Prod.snd heq)
    exact hle.trans (hBcard ▸ hsparse)

